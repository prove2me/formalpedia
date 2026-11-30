-- Prove2me | solution 1 for PINNNeuralTangent.wide_network_gaussian_process
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:41:16.226146+00:00
-- url     : https://prove2.me/submissions/cd1839b6-1429-4eaf-8036-c465c9ba5c61

import Mathlib
import Definitions.hex_80.hex_08.Def_PINNNeuralTangent_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff

namespace PINNNeuralTangent

theorem _root_.solution (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hσ2 : ∃ C, ∀ z, |iteratedDeriv 2 σ z| ≤ C) {n : ℕ} (x : Fin n → ℝ) :
    (∃ γ : Measure (Fin n → ℝ), IsCenteredGaussian γ (Matrix.of fun i j => sigma1 σ (x i) (x j)) ∧
      ∀ F : BoundedContinuousFunction (Fin n → ℝ) ℝ,
        Tendsto (fun N : ℕ => ∫ θ, F (fun i => netU σ θ (x i)) ∂(initMeasure N)) atTop
          (𝓝 (∫ y, F y ∂γ))) ∧
    (∃ γ : Measure (Fin n → ℝ), IsCenteredGaussian γ (Matrix.of fun i j => sigmaXX σ (x i) (x j)) ∧
      ∀ F : BoundedContinuousFunction (Fin n → ℝ) ℝ,
        Tendsto (fun N : ℕ => ∫ θ, F (fun i => netUxx σ θ (x i)) ∂(initMeasure N)) atTop
          (𝓝 (∫ y, F y ∂γ))) := by
  classical
  have hs := hσ
  have ds (k : ℕ) (z : ℝ) : HasDerivAt (iteratedDeriv k σ) (iteratedDeriv (k+1) σ z) z := by
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv k (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) z).hasDerivAt
  have chain (k : ℕ) (w b y : ℝ) : HasDerivAt
      (fun z => iteratedDeriv k σ (w*z+b)) (iteratedDeriv (k+1) σ (w*y+b)*w) y := by
    simpa [Function.comp_def] using (ds k (w*y+b)).comp y
      (((hasDerivAt_id y).const_mul w).add_const b)
  have xx {N : ℕ} (q : PIdx N → ℝ) (x : ℝ) : netUxx σ q x =
      (1/Real.sqrt N) * ∑ j, q (idxW1 j) * (iteratedDeriv 2 σ (q (idxW0 j)*x+q (idxB0 j))*q (idxW0 j))*q (idxW0 j) := by
    have d1 : deriv (fun y => netU σ q y) = fun y =>
        (1/Real.sqrt N) * ∑ j, q (idxW1 j) * (iteratedDeriv 1 σ (q (idxW0 j)*y+q (idxB0 j))*q (idxW0 j)) := by
      funext y
      simpa [netU] using (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        (chain 0 (q (idxW0 j)) (q (idxB0 j)) y).const_mul (q (idxW1 j)))).const_mul
          (1/Real.sqrt N)).add_const (q idxB1)).deriv
    rw [netUxx, d1]
    convert ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (((chain 1 (q (idxW0 j)) (q (idxB0 j)) x).mul_const (q (idxW0 j))).const_mul
        (q (idxW1 j))))).const_mul (1/Real.sqrt N)).deriv using 1 <;>
      simp only [mul_assoc]
  have marginal {N : ℕ} (p : PIdx N) :
      Measure.map (fun q : PIdx N → ℝ => q p) (initMeasure N) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : PIdx N => gaussianReal 0 1) p).map_eq
  obtain ⟨B, hb⟩ := hσ2
  have term_bound (w v z : ℝ) :
      |v * (iteratedDeriv 2 σ z * w) * w| ≤ |v| * (B * |w|) * |w| := by
    simp only [abs_mul]
    gcongr
    exact hb z
  have gaussian_of_psd (C : Matrix (Fin n) (Fin n) ℝ) (hc : C.PosSemidef) :
      ∃ γ, IsCenteredGaussian γ C := by
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) C
    let π : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := WithLp.ofLp
    have hm : Measurable π := WithLp.measurable_ofLp _ _
    refine ⟨μ.map π, Measure.isProbabilityMeasure_map hm.aemeasurable, ?_⟩
    intro t
    have cfun : Continuous (fun y : Fin n → ℝ => Complex.exp (Complex.I * ((∑ i, t i*y i : ℝ) : ℂ))) := by fun_prop
    rw [integral_map hm.aemeasurable cfun.aestronglyMeasurable]
    have ch := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n))) hc (WithLp.toLp 2 t)
    rw [charFun_apply] at ch
    calc
      _ = ∫ y, Complex.exp ((@inner ℝ (EuclideanSpace ℝ (Fin n)) _ y (WithLp.toLp 2 t) : ℝ) * Complex.I) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, π, mul_comm]
      _ = _ := by
        rw [ch]
        have quad : t ⬝ᵥ C.mulVec t =
            ∑ i, ∑ j, t i * t j * C i j := by
          simp only [WithLp.ofLp_toLp, dotProduct, Matrix.mulVec, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, WithLp.ofLp_toLp, quad]
        congr 1
        ring
  have gram_psd (μ : Measure (ℝ × ℝ)) (φ : Fin n → ℝ × ℝ → ℝ)
      (hφ : ∀ i, MemLp (φ i) 2 μ) :
      (Matrix.of fun i j => ∫ z, φ i z * φ j z ∂μ).PosSemidef := by
    let v := fun i => (hφ i).toLp (φ i)
    have eq : (Matrix.of fun i j => ∫ z, φ i z * φ j z ∂μ) = Matrix.gram ℝ v := by
      ext i j
      simp only [Matrix.of_apply, Matrix.gram_apply, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hφ i).coeFn_toLp, (hφ j).coeFn_toLp] with z hi hj
      simpa [v,hi,hj,Real.inner_apply,mul_comm]
    rw [eq]
    exact Matrix.posSemidef_gram _ _
  have quadratic (z : ℝ) : |σ z| ≤ |σ 0| + (|deriv σ 0| + B*|z|)*|z| := by
    have hb0 := (abs_nonneg _).trans (hb 0)
    have dLip (y : ℝ) : |deriv σ y - deriv σ 0| ≤ B * |y| := by
      have hd : Differentiable ℝ (deriv σ) := by
        simpa using hs.differentiable_iteratedDeriv 1 (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 1)
      simpa [Real.norm_eq_abs] using
        (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
          (fun u _ => hd u)
          (fun u _ => show ‖deriv (deriv σ) u‖ ≤ B by
            simpa [iteratedDeriv_succ,Real.norm_eq_abs] using hb u)
          (Set.mem_univ 0) (Set.mem_univ y)
    let I := Set.Icc (-|z|) |z|
    have dB (y) (hy : y ∈ I) : ‖deriv σ y‖ ≤ |deriv σ 0| + B*|z| := by
      rw [Real.norm_eq_abs]
      have h := abs_sub_abs_le_abs_sub (deriv σ y) (deriv σ 0)
      have l := (dLip y).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hy) hb0)
      linarith
    have h := (convex_Icc (-|z|) |z|).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hs.differentiable (by simp) u) dB
      (show (0:ℝ) ∈ I from ⟨neg_nonpos.mpr (abs_nonneg z),abs_nonneg z⟩)
      (show z ∈ I from ⟨neg_abs_le _,le_abs_self _⟩)
    simp only [Real.norm_eq_abs,sub_zero] at h
    linarith [abs_sub_abs_le_abs_sub (σ z) (σ 0)]
  let G := gaussianReal 0 1
  let μ := G.prod G
  let W (z : ℝ × ℝ) := z.1
  let bias (z : ℝ × ℝ) := z.2
  have wLp (p : ENNReal) (hp : p ≠ ⊤) : MemLp W p μ :=
    (memLp_id_gaussianReal' p hp).comp_measurePreserving measurePreserving_fst
  have bLp (p : ENNReal) (hp : p ≠ ⊤) : MemLp bias p μ :=
    (memLp_id_gaussianReal' p hp).comp_measurePreserving measurePreserving_snd
  let Z (a : ℝ) (z : ℝ × ℝ) := W z * a + bias z
  have zLp (a : ℝ) (p : ENNReal) (hp : p ≠ ⊤) : MemLp (Z a) p μ :=
    ((wLp p hp).mul_const a).add (bLp p hp)
  have square {f : ℝ × ℝ → ℝ} (hf : MemLp f 4 μ) :
      MemLp (fun z => |f z|^2) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hf.1.norm.pow 2)).2
    simpa only [Real.norm_eq_abs,Pi.pow_apply,← pow_mul] using (hf.integrable_norm_pow (p := 4) (by decide))
  let U (i : Fin n) (z : ℝ × ℝ) := σ (Z (x i) z)
  let R (i : Fin n) (z : ℝ × ℝ) := W z^2 * iteratedDeriv 2 σ (Z (x i) z)
  have ux (i : Fin n) : MemLp (U i) 2 μ := by
    have c : Continuous (U i) := by dsimp [U,Z,W,bias]; fun_prop
    have h0 : MemLp (fun _ : ℝ × ℝ => |σ 0|) 2 μ := memLp_const _
    have h1 := ((zLp (x i) 2 (by simp)).norm).const_mul |deriv σ 0|
    have h2 := (square (zLp (x i) 4 (by simp))).const_mul B
    apply ((h0.add h1).add h2).mono' c.aestronglyMeasurable
    filter_upwards with z
    change |σ (Z (x i) z)| ≤ |σ 0| + |deriv σ 0| * |Z (x i) z| + B * |Z (x i) z|^2
    exact (quadratic _).trans_eq (by ring)
  have rx (i : Fin n) : MemLp (R i) 2 μ := by
    have hd := hs.continuous_iteratedDeriv 2 (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le
    have c : Continuous (R i) := by dsimp [R,W,Z,bias]; fun_prop
    apply ((square (wLp 4 (by simp))).mul_const B).mono' c.aestronglyMeasurable
    filter_upwards with z
    change |W z^2 * iteratedDeriv 2 σ (Z (x i) z)| ≤ |W z|^2 * B
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)
  have psdU : (Matrix.of fun i j => sigma1 σ (x i) (x j)).PosSemidef := by
    have h := gram_psd μ U ux
    have o := Matrix.posSemidef_gram ℝ (fun _ : Fin n => (1:ℝ))
    convert h.add o using 1
    ext i j
    simp [Matrix.gram_apply, sigma1, gaussE, μ, G, U, Z, W, bias,Real.inner_apply]
  have psdR : (Matrix.of fun i j => sigmaXX σ (x i) (x j)).PosSemidef := by
    convert gram_psd μ R rx using 1
    ext i j
    apply integral_congr_ae
    filter_upwards with z
    dsimp [R, W, Z, bias]
    ring
  obtain ⟨γU,hγU⟩ := gaussian_of_psd _ psdU
  obtain ⟨γR,hγR⟩ := gaussian_of_psd _ psdR
  let E := EuclideanSpace ℝ (Fin n)
  have weak (Y : (N : ℕ) → (PIdx N → ℝ) → (Fin n → ℝ)) (hy : ∀ N, Continuous (Y N))
      (C : Matrix (Fin n) (Fin n) ℝ) (γ : Measure (Fin n → ℝ)) (hγ : IsCenteredGaussian γ C)
      (ch : ∀ t : Fin n → ℝ, Tendsto (fun N => ∫ q, Complex.exp (Complex.I *
          ((∑ i, t i * Y N q i : ℝ) : ℂ)) ∂(initMeasure N)) atTop
        (𝓝 (Complex.exp (-(1/2 : ℂ)*((∑ i, ∑ j, t i*t j*C i j : ℝ) : ℂ))))) :
      ∀ F : BoundedContinuousFunction (Fin n → ℝ) ℝ,
        Tendsto (fun N => ∫ q, F (Y N q) ∂initMeasure N) atTop (𝓝 (∫ z, F z ∂γ)) := by
    letI : ∀ N, IsProbabilityMeasure (initMeasure N) := fun N => by unfold initMeasure; infer_instance
    letI := hγ.1
    let Z (N) := fun q => WithLp.toLp 2 (Y N q)
    have cz (N) : Continuous (Z N) := (PiLp.continuous_toLp _ _).comp (hy N)
    let laws (N) : ProbabilityMeasure E := ⟨(initMeasure N).map (Z N), Measure.isProbabilityMeasure_map (cz N).aemeasurable⟩
    have ht : Continuous (@WithLp.toLp 2 (Fin n → ℝ)) := PiLp.continuous_toLp _ _
    let limit : ProbabilityMeasure E := ⟨γ.map (WithLp.toLp 2), Measure.isProbabilityMeasure_map ht.aemeasurable⟩
    have H : Tendsto laws atTop (𝓝 limit) := by
      apply ProbabilityMeasure.tendsto_of_tendsto_charFun
      intro t
      have integrand : Continuous (fun v : E => Complex.exp (((@inner ℝ E _ v t : ℝ) : ℂ)*Complex.I)) := by fun_prop
      have inn (u : Fin n → ℝ) : @inner ℝ E _ (WithLp.toLp 2 u) t = ∑ i, t i * u i := by
        change @inner ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ = _
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct]
      have lift (N) : charFun (laws N : Measure E) t =
          ∫ q, Complex.exp (Complex.I * ((∑ i, t i * Y N q i : ℝ) : ℂ)) ∂initMeasure N := by
        rw [charFun_apply]
        change (∫ v, _ ∂((initMeasure N).map (Z N))) = _
        rw [integral_map (cz N).aemeasurable integrand.aestronglyMeasurable]
        simp [Z,inn,mul_comm]
      have endpt : charFun (limit : Measure E) t =
          ∫ v, Complex.exp (Complex.I * ((∑ i, t i*v i : ℝ) : ℂ)) ∂γ := by
        rw [charFun_apply]
        change (∫ v, _ ∂(γ.map (WithLp.toLp 2))) = _
        rw [integral_map ht.aemeasurable integrand.aestronglyMeasurable]
        simp [inn,mul_comm]
      simp_rw [lift,endpt,hγ.2]
      exact ch (WithLp.ofLp t)
    intro F
    let Hf : BoundedContinuousFunction E ℝ := F.compContinuous ⟨WithLp.ofLp, PiLp.continuous_ofLp _ _⟩
    have eq (N) : (∫ v, Hf v ∂(laws N : Measure E)) = ∫ q, F (Y N q) ∂initMeasure N := by
      exact integral_map (cz N).aemeasurable Hf.continuous.aestronglyMeasurable
    have eq' : (∫ v, Hf v ∂(limit : Measure E)) = ∫ z, F z ∂γ :=
      integral_map ht.aemeasurable Hf.continuous.aestronglyMeasurable
    simpa only [eq,eq'] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp H Hf
  let V := Fin 3 → ℝ
  let Ω := ℕ → V
  let ν : Measure V := Measure.pi fun _ => G
  let P : Measure Ω := Measure.infinitePi fun _ => ν
  let Q := P.prod (Measure.pi fun _ : Unit => G)
  let rows (N : ℕ) (sample : Ω) (p : Fin 3 × Fin N) := sample p.2.val p.1
  have rowLaw (N : ℕ) :
      MeasurePreserving (rows N) P (Measure.pi (fun _ : Fin 3 × Fin N => G)) := by
    have ind : iIndepFun (fun (p : ℕ × Fin 3) (sample : Ω) => sample p.1 p.2) P := by
      simpa only [P,ν,Measure.infinitePi_eq_pi,id_eq] using
        iIndepFun_uncurry_infinitePi' (X := fun (_ : ℕ) (_ : Fin 3) => id)
          (fun (_ : ℕ) (_ : Fin 3) => G) (fun _ _ => measurable_id)
    let e (p : Fin 3 × Fin N) : ℕ × Fin 3 := (p.2.val,p.1)
    have inj : Function.Injective e := by
      rintro ⟨i,j⟩ ⟨k,l⟩ h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext h₂ (Fin.ext h₁)
    refine ⟨measurable_pi_lambda _ fun r => (measurable_pi_apply _).comp (measurable_pi_apply _), ?_⟩
    have mr (r : Fin 3 × Fin N) : AEMeasurable (fun sample : Ω => sample (e r).1 (e r).2) P :=
      ((measurable_pi_apply _).comp (measurable_pi_apply _)).aemeasurable
    have law := (ind.precomp inj).map_fun_eq_pi_map mr
    apply law.trans
    apply congrArg Measure.pi
    funext r
    exact ((measurePreserving_eval (fun _ : Fin 3 => G) r.1).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) r.2.val)).map_eq
  let encode (N : ℕ) (a : Ω × (Unit → ℝ)) : PIdx N → ℝ := Sum.elim (rows N a.1) a.2
  have encLaw (N) : MeasurePreserving (encode N) Q (initMeasure N) :=
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : PIdx N => G)).comp
      ((rowLaw N).prod (MeasurePreserving.id _))
  let pair (v : V) := (v 0,v 2)
  have pass : MeasurePreserving (fun v : V => (pair v,v 1)) ν (μ.prod G) := by
    have ind : iIndepFun (fun r : Fin 3 => fun z : V => z r) ν :=
      iIndepFun_pi (μ := fun _ : Fin 3 => G) (X := fun _ => id) (fun _ => aemeasurable_id)
    have marg (r : Fin 3) : ν.map (fun z => z r) = G :=
      (measurePreserving_eval (fun _ : Fin 3 => G) r).map_eq
    have hp : ν.map pair = μ :=
      ((ind.indepFun (show (0 : Fin 3) ≠ 2 by decide)).map_prod_eq_prod_map_map
        (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable).trans
        (congrArg₂ Measure.prod (marg 0) (marg 2))
    have pm : Measurable pair := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hi := ind.indepFun_prodMk (fun _ => measurable_pi_apply _) 0 2 1 (by decide) (by decide)
    exact ⟨pm.prodMk (measurable_pi_apply 1), (hi.map_prod_eq_prod_map_map
      pm.aemeasurable (measurable_pi_apply _).aemeasurable).trans (congrArg₂ Measure.prod hp (marg 1))⟩
  have gaussian_second : (∫ z : ℝ, z^2 ∂G) = 1 := by
    have hh := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hh
    simpa [G,integral_id_gaussianReal] using hh
  have scalar_clt (φ : ℝ × ℝ → ℝ) (hc : Continuous φ) (hφ : MemLp φ 2 μ) :
      Tendsto (fun N : ℕ => charFun (P.map (fun sample => (Real.sqrt N)⁻¹ *
        ∑ k ∈ Finset.range N, φ (pair (sample k)) * sample k 1)) 1) atTop
        (𝓝 (Complex.exp (-((∫ z, φ z^2 ∂μ : ℝ) : ℂ)/2))) := by
    let single (z : V) := φ (pair z)*z 1
    let X (k : ℕ) (sample : Ω) := single (sample k)
    have cm : Continuous single := by dsimp [single,pair]; fun_prop
    have cX (k) : Measurable (X k) := cm.measurable.comp (measurable_pi_apply _)
    have law (k) := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k
    have map (k) : P.map (X k) = ν.map single := by
      rw [← (law k).map_eq, Measure.map_map cm.measurable (measurable_pi_apply _)]
      rfl
    have mom (k : ℕ) :
        ∫ sample, X 0 sample ^ k ∂P = (∫ z, φ z ^ k ∂μ)*(∫ z : ℝ, z^k ∂G) := by
      have h (sample : Ω) : X 0 sample ^ k = (fun v : V => single v ^ k) (sample 0) := rfl
      simp_rw [h]
      have aux := integral_map (μ := P) (φ := Function.eval 0) (f := fun a : V => single a ^ k)
        (law 0).measurable.aemeasurable (cm.pow k).aestronglyMeasurable
      rw [(law 0).map_eq] at aux
      apply aux.symm.trans
      have iden (v : V) : single v ^ k = (fun a : (ℝ × ℝ) × ℝ => φ a.1^k * a.2^k) (pair v, v 1) :=
        mul_pow _ _ _
      simp_rw [iden]
      rw [← integral_map pass.measurable.aemeasurable
        (show Continuous (fun a : (ℝ × ℝ) × ℝ => φ a.1^k*a.2^k) by fun_prop).aestronglyMeasurable,
        pass.map_eq, integral_prod_mul (fun z : ℝ × ℝ => φ z^k) (fun v : ℝ => v^k)]
    have mean : ∫ sample, X 0 sample ∂P = 0 := by simpa [G,integral_id_gaussianReal] using mom 1
    have l2 : MemLp (X 0) 2 P := by
      suffices hl : MemLp (fun a : (ℝ × ℝ) × ℝ => φ a.1*a.2) 2 (μ.prod G) from
        (hl.comp_measurePreserving pass).comp_measurePreserving (law 0)
      apply (memLp_two_iff_integrable_sq (by apply Continuous.aestronglyMeasurable; fun_prop)).mpr
      simp only [mul_pow]
      exact ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mp hφ).mul_prod
        ((memLp_two_iff_integrable_sq (f := id) measurable_id.aestronglyMeasurable).mp
          (memLp_id_gaussianReal' 2 (by simp)))
    have var : variance (X 0) P = ∫ z, φ z^2 ∂μ := by
      rw [variance_eq_integral (cX 0).aemeasurable,mean]
      simpa [gaussian_second] using mom 2
    let target := gaussianReal 0 (variance (X 0) P).toNNReal
    have goalLaw : HasLaw id target target := ⟨measurable_id.aemeasurable,Measure.map_id⟩
    have ind : iIndepFun X P := iIndepFun_infinitePi (X := fun _ => single) (fun _ => cm.measurable)
    have idist (k) : IdentDistrib (X k) (X 0) P P :=
      ⟨(cX k).aemeasurable,(cX 0).aemeasurable,(map k).trans (map 0).symm⟩
    have H := tendstoInDistribution_inv_sqrt_mul_sum_sub goalLaw l2 ind idist
    have L := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp H.tendsto 1
    have nonneg : 0 ≤ ∫ z, φ z^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    simpa [X,single,mean,target,Measure.map_id,charFun_gaussianReal,var,max_eq_left nonneg,neg_div] using L
  have projected (Y : (N : ℕ) → (PIdx N → ℝ) → (Fin n → ℝ)) (hy : ∀ N, Continuous (Y N))
      (f : Fin n → ℝ × ℝ → ℝ) (cf : ∀ i, Continuous (f i)) (hf : ∀ i, MemLp (f i) 2 μ)
      (β : ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
      (he : ∀ i j, C i j = (∫ z, f i z * f j z ∂μ) + β^2)
      (rep : ∀ N a i, Y N (encode N a) i =
        (Real.sqrt N)⁻¹ * ∑ k : Fin N, f i (pair (a.1 k)) * a.1 k 1 + β*a.2 ())
      (t : Fin n → ℝ) : Tendsto (fun N => ∫ q, Complex.exp (Complex.I *
          ((∑ i, t i * Y N q i : ℝ) : ℂ)) ∂(initMeasure N)) atTop
        (𝓝 (Complex.exp (-(1/2 : ℂ)*((∑ i, ∑ j, t i*t j*C i j : ℝ) : ℂ)))) := by
    let φ := fun z => ∑ i, t i*f i z
    let c := β * ∑ i, t i
    let S (N : ℕ) (a : Ω) := (Real.sqrt N)⁻¹*∑ k ∈ Finset.range N, φ (pair (a k))*a k 1
    have cφ : Continuous φ := continuous_finset_sum _ fun i _ => continuous_const.mul (cf i)
    have hφ : MemLp φ 2 μ := memLp_finsetSum _ fun i _ => (hf i).const_mul _
    have cS (N) : Continuous (S N) := by dsimp [S,pair]; fun_prop
    have alg (N a) : ∑ i, t i * Y N (encode N a) i = S N a.1 + c*a.2 () := by
      simp_rw [rep, mul_add, Finset.sum_add_distrib]
      dsimp [S, c]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        simp only [φ, Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    have biasInt : (∫ v : Unit → ℝ, Complex.exp (Complex.I*((c*v () : ℝ) : ℂ))
        ∂(Measure.pi fun _ : Unit => G)) = Complex.exp (-((c : ℂ)^2)/2) := by
      have cm : Continuous (fun v : ℝ => Complex.exp (Complex.I * ((c*v : ℝ) : ℂ))) := by fun_prop
      rw [← integral_map (μ := Measure.pi fun _ : Unit => G) (φ := fun v : Unit → ℝ => v ()) (f := fun v : ℝ => Complex.exp (Complex.I * ((c*v : ℝ) : ℂ))) (measurable_pi_apply ()).aemeasurable cm.aestronglyMeasurable,
        (measurePreserving_eval (fun _ : Unit => G) ()).map_eq]
      simpa [charFun_apply_real,G,mul_comm,neg_div] using (charFun_gaussianReal (μ := 0) (v := 1) c)
    have fac (N) : (∫ q, Complex.exp (Complex.I * ((∑ i, t i*Y N q i : ℝ) : ℂ)) ∂initMeasure N) =
        charFun (P.map (S N)) 1 * Complex.exp (-((c : ℂ)^2)/2) := by
      have cY : Continuous (fun q => Complex.exp (Complex.I*((∑ i, t i*Y N q i : ℝ) : ℂ))) := by fun_prop
      rw [← (encLaw N).map_eq, integral_map (encLaw N).measurable.aemeasurable cY.aestronglyMeasurable]
      simp_rw [alg, Complex.ofReal_add, mul_add, Complex.exp_add]
      change (∫ a : Ω × (Unit → ℝ), _ ∂(P.prod (Measure.pi fun _ : Unit => G))) = _
      rw [integral_prod_mul (fun u : Ω => Complex.exp (Complex.I * (S N u : ℂ)))
        (fun v : Unit → ℝ => Complex.exp (Complex.I * ((c*v () : ℝ) : ℂ))), biasInt, charFun_apply_real,integral_map (cS N).aemeasurable
        (show Continuous (fun x : ℝ => Complex.exp (((1:ℝ) : ℂ)* x * Complex.I)) by fun_prop).aestronglyMeasurable]
      simp [mul_comm]
    have prodInt (i j : Fin n) : Integrable (fun z => t i*t j*(f i z*f j z)) μ :=
      ((memLp_one_iff_integrable.mp ((hf j).mul' (hf i) : MemLp (fun z => f i z * f j z) 1 μ)).const_mul _)
    have qf : (∫ z, φ z^2 ∂μ) + c^2 = ∑ i, ∑ j, t i*t j*C i j := by
      have sq (z) : φ z ^ 2 = ∑ i, ∑ j, t i*t j*(f i z * f j z) := by
        simp only [φ,pow_two, Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [sq]
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => prodInt i j)]
      simp_rw [integral_finsetSum Finset.univ (fun j _ => prodInt _ j),integral_const_mul,he,mul_add,
        Finset.sum_add_distrib]
      congr 1
      simp only [c,pow_two, Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [fac]
    have L := (scalar_clt φ cφ hφ).mul_const (Complex.exp (-((c:ℂ)^2)/2))
    convert L using 2
    rw [← Complex.exp_add,← qf,Complex.ofReal_add,Complex.ofReal_pow]
    congr 1
    ring
  refine ⟨⟨γU,hγU,?_⟩,⟨γR,hγR,?_⟩⟩
  · let Y (N : ℕ) (q : PIdx N → ℝ) (i : Fin n) := netU σ q (x i)
    have cy (N) : Continuous (Y N) := by apply continuous_pi; intro i; dsimp [Y,netU]; fun_prop
    apply weak Y cy _ γU hγU
    refine projected Y cy U ?_ ux 1 _ ?_ ?_
    · intro i; dsimp [U,Z,W,bias]; fun_prop
    · intro i j; simp [sigma1,gaussE,μ,G,U,Z,W,bias]
    · intro N a i
      simp [Y,netU,encode,rows,idxW0,idxW1,idxB0,idxB1,U,pair,Z,W,bias,mul_comm]
  · let Y (N : ℕ) (q : PIdx N → ℝ) (i : Fin n) := netUxx σ q (x i)
    have hd := hs.continuous_iteratedDeriv 2 (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le
    have cy (N) : Continuous (Y N) := by apply continuous_pi; intro i; dsimp [Y]; simp_rw [xx]; fun_prop
    apply weak Y cy _ γR hγR
    refine projected Y cy R ?_ rx 0 _ ?_ ?_
    · intro i; dsimp [R,Z,W,bias]; fun_prop
    · intro i j
      simp only [zero_pow (by decide : 2 ≠ 0),add_zero,sigmaXX,gaussE]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [R,Z,W,bias]; ring
    · intro N a i
      dsimp [Y]
      rw [xx]
      simp [R,Z,W,bias,encode,rows,pair,idxW0,idxW1,idxB0]
      left
      apply Finset.sum_congr rfl
      intro k _
      ring

end PINNNeuralTangent
