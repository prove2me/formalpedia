-- Prove2me | solution 1 for AlignmentUniformity.energy_minimizers_equidistribute
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:55:58.401835+00:00
-- url     : https://prove2.me/submissions/5f9601e6-0e6b-43ba-b5ea-fa28231d42d6

import Mathlib
import Definitions.hex_b6.hex_fb.Def_AlignmentUniformity_Basic

open MeasureTheory Filter Topology

namespace AlignmentUniformity

theorem _root_.solution (d : ℕ) {t : ℝ} (ht : 0 < t)
    (u : (N : ℕ) → Fin N → Vec (d + 1))
    (hu : ∀ N : ℕ, 0 < N →
      (∀ i, u N i ∈ Metric.sphere (0 : Vec (d + 1)) 1) ∧
        ∀ v : Fin N → Vec (d + 1), (∀ i, v i ∈ Metric.sphere (0 : Vec (d + 1)) 1) →
          pairPotential t (u N) ≤ pairPotential t v) :
    WeakStarTendsto (fun N => normCounting (u N)) (sphereUnif (d + 1)) := by
  classical
  have empirical (N : ℕ) (hN : 0 < N) : IsSphereProb (normCounting (u N)) := by
    have h0 : (N : ENNReal) ≠ 0 := by exact_mod_cast hN.ne'
    constructor
    · constructor
      simp [normCounting, Measure.smul_apply, Measure.finsetSum_apply, ENNReal.inv_mul_cancel h0]
    · simp [normCounting, Measure.smul_apply, Measure.finsetSum_apply,
        Measure.dirac_apply' _ Metric.isClosed_sphere.measurableSet.compl, (hu N hN).1]
      simpa using (hu N hN).1
  have average {N : ℕ} (v : Fin N → Vec (d+1)) (g : Vec (d+1) → ℝ) :
      ∫ x, g x ∂(normCounting v) = (N:ℝ)⁻¹ * ∑ i, g (v i) := by
    rw [normCounting,integral_smul_measure,integral_finsetSum_measure (fun i _ => integrable_dirac (enorm_lt_top))]
    simp
  have diagonal {N : ℕ} (v : Fin N → Vec (d+1)) :
      ∑ i, ∑ j, gaussKernel t (v i) (v j) = (N:ℝ) + 2 * pairPotential t v := by
    let K (i j : Fin N) := gaussKernel t (v i) (v j)
    have sym (i j : Fin N) : K i j = K j i := by simp only [K, gaussKernel, norm_sub_rev (v i)]
    have split (i : Fin N) : ∑ j, K i j =
        1 + ∑ j, (if i < j then K i j else 0) + ∑ j, (if j < i then K i j else 0) := by
      have hid (j : Fin N) : K i j = (if j = i then 1 else 0) +
          (if i < j then K i j else 0) + (if j < i then K i j else 0) := by
        rcases lt_trichotomy i j with h|rfl|h
        · simp [h,h.ne',h.asymm]
        · simp [K,gaussKernel]
        · simp [h,h.ne,h.asymm]
      rw [Finset.sum_congr rfl (fun j _ => hid j)]
      simp [Finset.sum_add_distrib]
    have flip : (∑ i, ∑ j, (if j < i then K i j else 0)) =
        ∑ i, ∑ j, (if i < j then K i j else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym j i]
    have half : (∑ i, ∑ j, (if i < j then K i j else 0)) = pairPotential t v := by
      unfold pairPotential
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    change ∑ i, ∑ j, K i j = _
    simp_rw [split,Finset.sum_add_distrib]
    rw [flip,half]
    simp
    <;> ring
  have uniform : IsSphereProb (sphereUnif (d+1)) ∧
      ∀ μ : Measure (Vec (d+1)), IsSphereProb μ →
        energy (gaussKernel t) (sphereUnif (d+1)) (sphereUnif (d+1)) ≤ energy (gaussKernel t) μ μ ∧
        (energy (gaussKernel t) μ μ = energy (gaussKernel t) (sphereUnif (d+1)) (sphereUnif (d+1)) → μ = sphereUnif (d+1)) := by
    have sphereProb : IsSphereProb (sphereUnif (d+1)) := by
      let σ := (volume : Measure (Vec (d+1))).toSphere
      have h0 : σ Set.univ ≠ 0 := by
        exact mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _)
      haveI : IsProbabilityMeasure ((σ Set.univ)⁻¹ • σ) :=
        ⟨by simp [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
      constructor
      · exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
      · unfold sphereUnif
        rw [Measure.map_apply measurable_subtype_coe (Metric.isClosed_sphere.measurableSet.compl)]
        simp
    let E := Vec (d+1)
    let σ := sphereUnif (d+1)
    let cone (S : Set E) := Set.image2 (fun (r : ℝ) (x : E) => r • x)
      (Set.Ioo 0 1) ((Metric.sphere 0 1) ∩ S)
    have form (S : Set E) (hS : MeasurableSet S) :
        σ S = ((volume : Measure E).toSphere Set.univ)⁻¹ *
          ((Module.finrank ℝ E : ENNReal) * volume (cone S)) := by
      unfold σ sphereUnif
      rw [Measure.map_apply measurable_subtype_coe hS, Measure.smul_apply,
          Measure.toSphere_apply' _ (measurable_subtype_coe hS)]
      congr 3
      dsimp [cone]
      congr 1
      ext x
      simp [and_comm]
    have inv (L : E ≃ₗᵢ[ℝ] E) : σ.map L = σ := by
      ext S hS
      rw [Measure.map_apply L.continuous.measurable hS, form _ (L.continuous.measurable hS), form _ hS]
      have he : cone (L ⁻¹' S) = L ⁻¹' cone S := by
        ext x
        constructor
        · rintro ⟨r,hr,y,⟨hy,hs⟩,rfl⟩
          exact ⟨r,hr,L y,⟨by simpa only [Metric.mem_sphere,dist_zero_right,L.norm_map] using hy,hs⟩,(L.map_smul r y).symm⟩
        · rintro ⟨r,hr,y,⟨hy,hs⟩,h⟩
          refine ⟨r,hr,L.symm y,⟨by simpa only [Metric.mem_sphere,dist_zero_right,L.symm.norm_map] using hy,by simpa using hs⟩, L.injective ?_⟩
          simpa using h
      rw [he, L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]
    have pot (x y : E) (h : ‖x‖ = ‖y‖) :
        (∫ v, gaussKernel t x v ∂σ) = ∫ v, gaussKernel t y v ∂σ := by
      let L := (Submodule.span ℝ {x-y})ᗮ.reflection
      have hL : L x = y := Submodule.reflection_sub h
      calc
        _ = ∫ v, gaussKernel t y (L v) ∂σ := by
          apply integral_congr_ae
          filter_upwards with v
          rw [← hL]
          simp only [gaussKernel, ← L.map_sub, L.norm_map]
        _ = ∫ v, gaussKernel t y v ∂(σ.map L) := by
          rw [integral_map L.continuous.measurable.aemeasurable]
          unfold gaussKernel
          fun_prop
        _ = _ := by rw [inv]
    refine ⟨sphereProb, ?_⟩
    intro μ hμ
    letI := sphereProb.1
    letI := hμ.1
    let u : E := EuclideanSpace.single (0 : Fin (d+1)) (1 : ℝ)
    have hu : ‖u‖ = 1 := (EuclideanSpace.norm_single (0 : Fin (d+1)) (1 : ℝ)).trans norm_one
    let c := ∫ v, gaussKernel t u v ∂σ
    have mixed (ν : Measure E) (hν : IsSphereProb ν) : energy (gaussKernel t) ν σ = c := by
      letI := hν.1
      have he : ∀ᵐ x ∂ν, x ∈ Metric.sphere 0 1 := ae_iff.mpr hν.2
      calc
        _ = ∫ _ : E, c ∂ν := by
          apply integral_congr_ae
          filter_upwards [he] with x hx
          exact pot x u (by rw [hu]; exact mem_sphere_zero_iff_norm.mp hx)
        _ = c := by simp
    have rev : energy (gaussKernel t) σ μ = energy (gaussKernel t) μ σ := by
      unfold energy
      have hi : Integrable (Function.uncurry (gaussKernel (k := d+1) t)) (σ.prod μ) := by
        apply Integrable.of_bound (C := 1)
        · unfold Function.uncurry gaussKernel
          fun_prop
        · filter_upwards with p
          simp only [Function.uncurry,gaussKernel,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
      rw [integral_integral_swap hi]
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      unfold gaussKernel
      rw [norm_sub_rev]
    have strict (ν₁ ν₂ : Measure (Vec (d+1))) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
        0 ≤ signedEnergy (gaussKernel t) ν₁ ν₂ ∧
          (signedEnergy (gaussKernel t) ν₁ ν₂ = 0 → ν₁ = ν₂) := by
      let s := Real.sqrt (2*t)
      have hs : s ^ 2 = 2*t := Real.sq_sqrt (by positivity)
      have spectral (u v : Vec (d+1)) :
          (gaussKernel t u v : ℂ) = charFun (ProbabilityTheory.stdGaussian (Vec (d+1))) (s • (u-v)) := by
        rw [ProbabilityTheory.charFun_stdGaussian, gaussKernel, Complex.ofReal_exp]
        congr 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        push_cast
        have hs' : (s : ℂ)^2 = 2*(t : ℂ) := by exact_mod_cast hs
        linear_combination (‖u-v‖ : ℂ)^2 / 2 * hs'
      let γ := ProbabilityTheory.stdGaussian (Vec (d+1))
      let P (z x : Vec (d+1)) := Complex.exp ((inner ℝ x (s • z) : ℝ) * Complex.I)
      let F (z : Vec (d+1)) (p : Vec (d+1) × Vec (d+1)) :=
        P z p.1 * (starRingEnd ℂ) (P z p.2)
      have mass (μ ν : Measure (Vec (d+1))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
          (energy (gaussKernel t) μ ν : ℂ) =
            ∫ z, charFun μ (s • z) * (starRingEnd ℂ) (charFun ν (s • z)) ∂γ := by
        have intF : Integrable (Function.uncurry F) (γ.prod (μ.prod ν)) := by
          apply Integrable.of_bound (C := 1)
          · unfold Function.uncurry F P
            fun_prop
          · filter_upwards with x
            simp [Function.uncurry, F, P, Complex.norm_exp_ofReal_mul_I]
        have eqF (x y : Vec (d+1)) : (gaussKernel t x y : ℂ) = ∫ z, F z (x,y) ∂γ := by
          rw [spectral, charFun_apply]
          apply integral_congr_ae
          filter_upwards with z
          dsimp [F,P]
          rw [← Complex.exp_conj, ← Complex.exp_add]
          congr 1
          simp [real_inner_smul_right, inner_sub_right, real_inner_comm z, mul_sub]
          <;> ring
        have ki : Integrable (fun p : Vec (d+1) × Vec (d+1) => (gaussKernel t p.1 p.2 : ℂ)) (μ.prod ν) := by
          apply Integrable.of_bound (C := 1)
          · unfold gaussKernel
            fun_prop
          · filter_upwards with p
            rw [Complex.norm_real, Real.norm_eq_abs, gaussKernel, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
        unfold energy
        push_cast
        simp_rw [← integral_complex_ofReal]
        rw [← integral_prod _ ki]
        calc
          _ = ∫ p, ∫ z, F z p ∂γ ∂(μ.prod ν) := integral_congr_ae (ae_of_all _ fun p => eqF p.1 p.2)
          _ = _ := by
            rw [← integral_integral_swap intF]
            apply integral_congr_ae
            filter_upwards [intF.prod_right_ae] with z hz
            rw [integral_prod (F z) hz]
            simp [F,P, integral_const_mul, integral_mul_const, integral_conj, charFun_apply]
      let A (μ : Measure (Vec (d+1))) (z : Vec (d+1)) := charFun μ (s • z)
      let B (μ ν : Measure (Vec (d+1))) (z : Vec (d+1)) := A μ z * (starRingEnd ℂ) (A ν z)
      have cont (μ : Measure (Vec (d+1))) [IsFiniteMeasure μ] : Continuous (A μ) :=
        continuous_charFun.comp (show Continuous (fun z : Vec (d+1) => s • z) by fun_prop)
      have intB (μ ν : Measure (Vec (d+1))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Integrable (B μ ν) γ := by
        apply Integrable.of_bound (C := μ.real Set.univ * ν.real Set.univ)
        · exact ((cont μ).mul (Complex.continuous_conj.comp (cont ν))).aestronglyMeasurable
        · filter_upwards with z
          simpa [B,A] using mul_le_mul (norm_charFun_le (μ := μ) (s • z))
            (norm_charFun_le (μ := ν) (s • z)) (norm_nonneg _) (by positivity)
      let D (z : Vec (d+1)) := ‖A ν₁ z - A ν₂ z‖ ^ 2
      have diff (z : Vec (d+1)) : (D z : ℂ) =
          B ν₁ ν₁ z - B ν₁ ν₂ z - B ν₂ ν₁ z + B ν₂ ν₂ z := by
        simp only [D, Complex.ofReal_pow, B]
        rw [← Complex.mul_conj', map_sub]
        ring
      have integr : Integrable D γ := by
        refine Integrable.of_bound (f := D) (C := (ν₁.real Set.univ + ν₂.real Set.univ)^2) ?_ ?_
        · exact (((cont ν₁).sub (cont ν₂)).norm.pow 2).aestronglyMeasurable
        · filter_upwards with z
          change ‖(‖A ν₁ z - A ν₂ z‖ ^ 2 : ℝ)‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          exact (norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))
      have rep : signedEnergy (gaussKernel t) ν₁ ν₂ = ∫ z, D z ∂γ := by
        apply Complex.ofReal_injective
        rw [← integral_complex_ofReal]
        simp_rw [diff]
        rw [integral_add (f := fun x => B ν₁ ν₁ x - B ν₁ ν₂ x - B ν₂ ν₁ x) (((intB _ _).sub (intB _ _)).sub (intB _ _)) (intB _ _),
          integral_sub (f := fun x => B ν₁ ν₁ x - B ν₁ ν₂ x) ((intB _ _).sub (intB _ _)) (intB _ _), integral_sub (intB ν₁ ν₁) (intB ν₁ ν₂)]
        simp [signedEnergy, mass, B,A]
      rw [rep]
      refine ⟨integral_nonneg (fun z => sq_nonneg _), ?_⟩
      intro he
      have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all γ (fun z => (sq_nonneg _ : 0 ≤ D z))) integr).mp he
      have ha : A ν₁ =ᵐ[γ] A ν₂ := by
        filter_upwards [hz] with z hz
        simpa [D,sub_eq_zero] using hz
      haveI : (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure :=
        ⟨fun U ho hn he => ho.measure_ne_zero (μ := volume) hn
          (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero he)⟩
      haveI : γ.IsOpenPosMeasure := by
        dsimp [γ]
        rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
        exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (fun x => ⟨WithLp.ofLp x, rfl⟩)
      have allz := Measure.eq_of_ae_eq ha (cont ν₁) (cont ν₂)
      apply Measure.ext_of_charFun
      funext z
      have h := congrFun allz (s⁻¹ • z)
      simpa [A,smul_smul, mul_inv_cancel₀ (show s ≠ 0 from (Real.sqrt_pos.mpr (by positivity)).ne')] using h
    have H := strict μ σ
    have red : signedEnergy (gaussKernel t) μ σ = energy (gaussKernel t) μ μ - c := by
      rw [signedEnergy, rev, mixed μ hμ, mixed σ sphereProb]
      ring
    rw [red] at H
    change energy (gaussKernel t) σ σ ≤ _ ∧ (_ = energy (gaussKernel t) σ σ → _)
    rw [mixed σ sphereProb]
    exact ⟨sub_nonneg.mp H.1, fun h => H.2 (sub_eq_zero.mpr h)⟩
  let σ := sphereUnif (d+1)
  letI : IsProbabilityMeasure σ := uniform.1.1
  let K := gaussKernel (k := d+1) t
  let c := energy K σ σ
  have kb (x y : Vec (d+1)) : K x y ∈ Set.Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))⟩
  have c0 : 0 ≤ c := integral_nonneg fun x => integral_nonneg fun y => (kb x y).1
  have km : Measurable (Function.uncurry K) := by unfold Function.uncurry K gaussKernel; fun_prop
  have ki (μ ν : Measure (Vec (d+1))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      Integrable (Function.uncurry K) (μ.prod ν) :=
    Integrable.of_bound km.aestronglyMeasurable 1 (ae_of_all _ fun p => by change |K p.1 p.2| ≤ 1; rw [abs_of_nonneg (kb _ _).1]; exact (kb _ _).2)
  let I (N : ℕ) := energy K (normCounting (u N)) (normCounting (u N))
  have bounds (N : ℕ) (hN : 0 < N) : I N ∈ Set.Icc c (c + 1/N) := by
    refine ⟨(uniform.2 _ (empirical N hN)).1,?_⟩
    let Q := Measure.pi (fun _ : Fin N => σ)
    have hp (i : Fin N) := measurePreserving_eval (fun _ : Fin N => σ) i
    have hs : ∀ᵐ z ∂Q, ∀ i, z i ∈ Metric.sphere 0 1 := by
      apply ae_all_iff.mpr
      intro i
      exact (hp i).quasiMeasurePreserving.ae (ae_iff.mpr uniform.1.2)
    let G (i j : Fin N) (z : Fin N → Vec (d+1)) := K (z i) (z j)
    have gi (i j : Fin N) : Integrable (G i j) Q := by
      refine Integrable.of_bound (f := G i j) ?_ 1 ?_
      · dsimp [G,K,gaussKernel]
        fun_prop
      · filter_upwards with z
        change |K (z i) (z j)| ≤ 1
        rw [abs_of_nonneg (kb _ _).1]
        exact (kb _ _).2
    have ex (i j : Fin N) : ∫ z, G i j z ∂Q = if i=j then 1 else c := by
      split_ifs with h
      · subst j
        simp [G,K,gaussKernel]
      · have ind := (ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin N => id) (μ := fun _ => σ) (fun _ => aemeasurable_id)).indepFun h
        have law := ind.map_prod_eq_prod_map_map (hp i).measurable.aemeasurable (hp j).measurable.aemeasurable
        change Q.map (fun z => (z i,z j)) = (Q.map (fun z => z i)).prod (Q.map (fun z => z j)) at law
        rw [(hp i).map_eq,(hp j).map_eq] at law
        change (∫ z, Function.uncurry K (z i,z j) ∂Q) = _
        rw [← integral_map ((hp i).measurable.prodMk (hp j).measurable).aemeasurable km.aestronglyMeasurable, law, integral_prod _ (ki _ _)]
        rfl
    have dom : ∀ᵐ z ∂Q, (∑ i, ∑ j, K (u N i) (u N j)) ≤ ∑ i, ∑ j, G i j z := by
      filter_upwards [hs] with z hz
      change (∑ i, ∑ j, gaussKernel t (u N i) (u N j)) ≤ ∑ i, ∑ j, gaussKernel t (z i) (z j)
      rw [diagonal,diagonal]
      linarith only [(hu N hN).2 z hz]
    have e := integral_mono_ae (integrable_const _)
      (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => gi i j))) dom
    simp only [integral_const,probReal_univ,one_smul,integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => gi i j)),
      integral_finsetSum Finset.univ (fun j _ => gi _ j),ex] at e
    have row (i : Fin N) : (∑ j : Fin N, if i=j then (1:ℝ) else c) ≤ 1 + N*c := by
      calc
        _ ≤ ∑ j : Fin N, ((if j=i then (1:ℝ) else 0)+c) :=
          Finset.sum_le_sum fun j _ => by by_cases h : i=j <;> simp [h,eq_comm,c0]
        _ = _ := by simp [Finset.sum_add_distrib]
    have hsum := e.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have en : I N = (N:ℝ)⁻¹ * ((N:ℝ)⁻¹ * ∑ i, ∑ j, K (u N i) (u N j)) := by
      unfold I energy
      simp_rw [average]
      simp only [Finset.mul_sum]
    rw [en]
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    calc
      _ ≤ (N:ℝ)⁻¹ * ((N:ℝ)⁻¹ * ((N:ℝ)*(1+N*c))) := by gcongr
      _ = _ := by field_simp; ring
  have conv : Tendsto I atTop (𝓝 c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h := fun N : ℕ => c+1/N)
    · simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0)).const_add c
    · exact (eventually_gt_atTop 0).mono fun N hN => (bounds N hN).1
    · exact (eventually_gt_atTop 0).mono fun N hN => (bounds N hN).2
  let S := Metric.sphere (0 : Vec (d+1)) 1
  have smeas : MeasurableSet S := Metric.isClosed_sphere.measurableSet
  let lift (ν : Measure (Vec (d+1))) (hv : IsSphereProb ν) : ProbabilityMeasure S :=
    ⟨ν.comap Subtype.val, by
      apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
      rw [map_comap_subtype_coe smeas, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hv.2)]
      exact hv.1⟩
  let push (p : ProbabilityMeasure S) := (p : Measure S).map Subtype.val
  have lift_id (ν : Measure (Vec (d+1))) (hv : IsSphereProb ν) : push (lift ν hv) = ν := by
    exact (map_comap_subtype_coe smeas ν).trans (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hv.2))
  have push_sp (p : ProbabilityMeasure S) : IsSphereProb (push p) := by
    constructor
    · exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
    · unfold push
      rw [Measure.map_apply measurable_subtype_coe smeas.compl]
      change (p : Measure S) (Subtype.val ⁻¹' Sᶜ) = 0
      simp
  let seq (N : ℕ) := if h : 0 < N then lift _ (empirical N h) else lift σ uniform.1
  let k : C(S × S, ℝ) := ⟨fun z => K z.1.val z.2.val,by dsimp [K,gaussKernel]; fun_prop⟩
  let en (p : ProbabilityMeasure S) := ∫ z, k z ∂((p.prod p : ProbabilityMeasure (S × S)) : Measure (S × S))
  have ec : Continuous en := (ProbabilityMeasure.continuous_integral_continuousMap k).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have ene (p : ProbabilityMeasure S) : en p = energy K (push p) (push p) := by
    haveI := (push_sp p).1
    unfold energy
    rw [← integral_prod (fun p : Vec (d+1) × Vec (d+1) => K p.1 p.2) (ki (push p) (push p))]
    unfold push
    rw [Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe]
    change en p = ∫ z, Function.uncurry K z ∂Measure.map (Prod.map (Subtype.val : S → _) (Subtype.val : S → _)) ((p : Measure S).prod p)
    rw [integral_map (measurable_subtype_coe.prodMap measurable_subtype_coe).aemeasurable km.aestronglyMeasurable]
    rfl
  have hconv : Tendsto (en ∘ seq) atTop (𝓝 c) := by
    apply conv.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    simp only [Function.comp_apply,seq,dif_pos hn,ene,lift_id,I]
  have limits : Tendsto seq atTop (𝓝 (lift σ uniform.1)) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro p hp
    have he : en p = c := eq_of_nhds_neBot (ClusterPt.mono (hp.continuousAt_comp ec.continuousAt) hconv)
    apply ProbabilityMeasure.toMeasure_injective
    apply (MeasurableEmbedding.subtype_coe smeas).map_injective
    change push p = push (lift σ uniform.1)
    rw [lift_id σ uniform.1]
    apply (uniform.2 _ (push_sp p)).2
    rwa [← ene]
  intro f hf
  let g : C(S,ℝ) := ⟨fun x => f x.val,hf.comp continuous_subtype_val⟩
  have eval (p : ProbabilityMeasure S) : ∫ x, f x ∂(push p) = ∫ x, g x ∂(p : Measure S) :=
    integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable
  have hh := (ProbabilityMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp limits
  change Tendsto (fun N => ∫ x, f x ∂(normCounting (u N))) atTop (𝓝 (∫ x, f x ∂σ))
  rw [← lift_id σ uniform.1,eval]
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  change (∫ x, g x ∂(seq N : Measure S)) = _
  rw [← eval]
  simp [seq,hN,lift_id]

end AlignmentUniformity
