-- Prove2me | solution 1 for MultiViewRedundancy.error_direct_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:20:43.758063+00:00
-- url     : https://prove2.me/submissions/0c4f1683-843a-470e-9191-545c9da5f873

import Mathlib
import Definitions.hex_e9.hex_26.Def_MultiViewRedundancy_Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MultiViewRedundancy

theorem _root_.solution {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure (X × Z × ℝ)) [IsProbabilityMeasure ρ] (hY : MemLp (fun t => t.2.2) 2 ρ)
    (hac : lawXZ ρ ≪ (lawXZ ρ).fst.prod (lawXZ ρ).snd)
    {m : ℕ} (η : X → Fin m → ℝ) (ψ : Z → Fin m → ℝ) (hη : Measurable η) (hψ : Measurable ψ)
    (G : ℝ)
    (hGs : ∀ᵐ p ∂(lawXZ ρ).fst.prod (lawXZ ρ).snd, densityRatio (lawXZ ρ) p.1 p.2 ≤ G)
    (hGe : ∀ᵐ p ∂(lawXZ ρ).fst.prod (lawXZ ρ).snd, innerEmb η ψ p.1 p.2 ≤ G)
    (hpos : ∀ᵐ p ∂(lawXZ ρ).fst.prod (lawXZ ρ).snd, 0 < innerEmb η ψ p.1 p.2)
    (hint : Integrable (fun t => Real.log (1 + 1 / innerEmb η ψ t.1 t.2.1 ^ t.2.2))
      (contrastDist (lawXZ ρ))) :
    risk ρ η ≤
      ENNReal.ofReal ((∫ t, t.2.2 ^ 2 ∂ρ) * (1 + G) ^ 4 * epsOptDirect (lawXZ ρ) η ψ) := by
  classical
  let ν := lawXZ ρ
  let s := ∫ t, t.2.2^2 ∂ρ
  have hs : 0 ≤ s := integral_nonneg fun _ => sq_nonneg _
  suffices h : (∃ w : Fin m → ℝ, (∫⁻ x, ENNReal.ofReal
      ((∑ i, w i * η x i - muFn ρ x)^2) ∂ν.fst) ≤ ENNReal.ofReal s * epsDirect ν η ψ) ∧
      epsDirect ν η ψ ≤ ENNReal.ofReal ((1+G)^4 * epsOptDirect ν η ψ) by
    obtain ⟨⟨w,hw⟩,he⟩ := h
    unfold risk
    refine (iInf_le _ w).trans (hw.trans ?_)
    rw [mul_assoc, ENNReal.ofReal_mul hs]
    exact mul_le_mul' le_rfl he
  constructor
  · classical
    by_cases htop : ENNReal.ofReal (∫ t, t.2.2 ^ 2 ∂ρ) * epsDirect (lawXZ ρ) η ψ = ⊤
    · exact ⟨0, htop ▸ le_top⟩
    let ν := lawXZ ρ
    suffices ∃ l : (Fin m → ℝ) →ₗ[ℝ] ℝ,
        ∫⁻ x, ENNReal.ofReal ((l (η x) - muFn ρ x)^2) ∂ν.fst ≤
          ENNReal.ofReal (∫ t, t.2.2^2 ∂ρ) * epsDirect ν η ψ by
      obtain ⟨l, hl⟩ := this
      refine ⟨fun i => l (Pi.single i 1), ?_⟩
      have h (a : Fin m → ℝ) : (∑ i, a i • Pi.single i (1 : ℝ)) = a := by
        ext j
        simp [Pi.single_apply]
      have eval (x : X) : ∑ i, l (Pi.single i 1) * η x i = l (η x) := by
        conv_rhs => rw [← h (η x), map_sum]
        simp [map_smul, smul_eq_mul, mul_comm]
      simpa only [eval] using hl
    let F (a : Fin m → ℝ) (z : Z) := (∑ i, a i * ψ z i) * regZ ρ z
    have hadd (a b : Fin m → ℝ) : F (a+b) = F a + F b := by
      ext z
      simp [F,add_mul,Finset.sum_add_distrib]
    have hsmul (r : ℝ) (a : Fin m → ℝ) : F (r • a) = r • F a := by
      ext z
      simp [F,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    let S : Submodule ℝ (Fin m → ℝ) :=
      { carrier := {a | Integrable (F a) ν.snd}
        zero_mem' := by simp [F]
        add_mem' := fun {a b} ha hb => by
          change Integrable (F (a+b)) ν.snd
          rw [hadd]
          exact Integrable.add ha hb
        smul_mem' := fun r a ha => by
          change Integrable (F (r • a)) ν.snd
          rw [hsmul]
          exact Integrable.smul r ha }
    let J : S →ₗ[ℝ] ℝ :=
      { toFun := fun a => ∫ z, F a z ∂ν.snd
        map_add' := fun a b => by
          change (∫ z, F ((a : Fin m → ℝ) + b) z ∂ν.snd) = _
          rw [hadd]
          exact integral_add a.property b.property
        map_smul' := fun r a => by
          change (∫ z, F (r • (a : Fin m → ℝ)) z ∂ν.snd) = _
          rw [hsmul]
          exact integral_smul r (F a) }
    obtain ⟨l,hl⟩ := J.exists_extend
    refine ⟨l,?_⟩
    have hval (a : Fin m → ℝ) (ha : Integrable (F a) ν.snd) :
        l a = ∫ z, F a z ∂ν.snd :=
      LinearMap.congr_fun hl (⟨a,ha⟩ : S)
    let K := ν.condKernel
    let Q := Kernel.const X ν.snd
    have hprod : Measure.compProd ν.fst Q = ν.fst.prod ν.snd := Measure.compProd_const
    have hdis : Measure.compProd ν.fst K = ν := ν.disintegrate _
    have hca : Measure.compProd ν.fst K ≪ Measure.compProd ν.fst Q := by
      rwa [hdis,hprod]
    have hk : ∀ᵐ x ∂ν.fst, K x ≪ Q x := hca.kernel_of_compProd
    have heq : K =ᵐ[ν.fst] Q.withDensity (K.rnDeriv Q) :=
      hk.mono fun x hx => (Kernel.withDensity_rnDeriv_eq hx).symm
    let P := ν.fst.prod ν.snd
    let d := fun p : X × Z => K.rnDeriv Q p.1 p.2
    have hd : Measurable d := K.measurable_rnDeriv Q
    have hν : P.withDensity d = ν := by
      change (ν.fst.prod ν.snd).withDensity d = ν
      rw [← hprod, ← Measure.compProd_withDensity (K.measurable_rnDeriv Q),
        ← Measure.compProd_congr heq,hdis]
    have hfinite : IsFiniteMeasure (P.withDensity d) := hν ▸ inferInstance
    have hrd : ν.rnDeriv P =ᵐ[P] d := by
      nth_rw 1 [← hν]
      exact Measure.rnDeriv_withDensity P hd
    have hslice : ∀ᵐ x ∂ν.fst, ∀ᵐ z ∂ν.snd,
        ν.rnDeriv P (x,z) = (K x).rnDeriv ν.snd z := by
      filter_upwards [Measure.ae_ae_of_ae_prod hrd] with x hx
      have h1 : (fun z => ν.rnDeriv P (x,z)) =ᵐ[ν.snd] K.rnDeriv Q x := hx
      have h2 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := Q) (a := x)
      simp only [Q,Kernel.const_apply,Filter.EventuallyEq] at h2
      filter_upwards [h1,h2] with z hz hz2
      exact hz.trans hz2
    have unbiased : ∀ᵐ x ∂ν.fst, (∫ z, regZ ρ z * densityRatio ν x z ∂ν.snd) = muFn ρ x := by
      filter_upwards [hslice,hk] with x hx hax
      calc
        _ = ∫ z, ((K x).rnDeriv ν.snd z).toReal * regZ ρ z ∂ν.snd := by
          apply integral_congr_ae
          filter_upwards [hx] with z hz
          change _ * (ν.rnDeriv P (x,z)).toReal = _
          rw [hz,mul_comm]
        _ = _ := integral_toReal_rnDeriv_mul (show K x ≪ ν.snd from hax)
    let z : X × Z × ℝ → Z := fun t => t.2.1
    let y : X × Z × ℝ → ℝ := fun t => t.2.2
    have hz : Measurable z := measurable_fst.comp measurable_snd
    have hzmap : ν.snd = ρ.map z := by
      unfold ν lawXZ Measure.snd
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    have hb : ρ[y | MeasurableSpace.comap z inferInstance] =ᵐ[ρ] (regZ ρ ∘ z) := by
      simpa [regZ,condDistrib,y,z,Function.comp_def] using condExp_ae_eq_integral_condDistrib' hz (hY.integrable h2)
    have hr : StronglyMeasurable (regZ ρ) := stronglyMeasurable_id.integral_kernel
    have B : MemLp (regZ ρ) 2 ν.snd := by
      rw [hzmap,memLp_map_measure_iff hr.aestronglyMeasurable hz.aemeasurable]
      exact (hY.condExp h2).ae_eq hb
    let s := ∫ t, y t ^ 2 ∂ρ
    have hs : 0 ≤ s := integral_nonneg fun _ => sq_nonneg _
    have hmoment : (∫ z, regZ ρ z ^ 2 ∂ν.snd) ≤ s := by
      rw [hzmap,integral_map hz.aemeasurable (hr.measurable.pow_const 2).aestronglyMeasurable]
      have h := integral_norm_condExp_rpow_le (m := MeasurableSpace.comap z inferInstance)
        (f := y) (by norm_num : (1 : ℝ) ≤ 2) (by simpa [Real.norm_eq_abs] using hY.integrable_sq)
      calc
        _ = ∫ t, (ρ[y | MeasurableSpace.comap z inferInstance] t)^2 ∂ρ := by
          apply integral_congr_ae
          filter_upwards [hb] with t ht using congrArg (· ^ 2) ht.symm
        _ ≤ _ := by simpa [Real.norm_eq_abs,s] using h
    by_cases hzero : s = 0
    · have hB0 : (∫ z, regZ ρ z ^ 2 ∂ν.snd) = 0 :=
        le_antisymm (hmoment.trans_eq hzero) (integral_nonneg fun _ => sq_nonneg _)
      have hb0 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (regZ ρ z)) B.integrable_sq).1 hB0
      have h0 (a : Fin m → ℝ) : F a =ᵐ[ν.snd] 0 := by
        filter_upwards [hb0] with z hz
        have : regZ ρ z = 0 := by simpa using hz
        simp [F,this]
      have hl0 (a : Fin m → ℝ) : l a = 0 := by
        rw [hval a (integrable_zero _ _ _ |>.congr (h0 a).symm), integral_congr_ae (h0 a)]
        simp
      have hmu : ∀ᵐ x ∂ν.fst, muFn ρ x = 0 := by
        filter_upwards [unbiased] with x hx
        rw [← hx]
        apply integral_eq_zero_of_ae
        filter_upwards [hb0] with z hz
        have : regZ ρ z = 0 := by simpa using hz
        simp [this]
      refine le_trans (b := 0) (le_of_eq (lintegral_eq_zero_of_ae_eq_zero ?_)) bot_le
      filter_upwards [hmu] with x hx
      simp [hl0,hx]
    have hδ : epsDirect ν η ψ ≠ ⊤ := by
      intro ht
      apply htop
      change ENNReal.ofReal s * epsDirect ν η ψ = ⊤
      simp [ht,ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne hs (Ne.symm hzero))]
    let D := fun p : X × Z => innerEmb η ψ p.1 p.2 - densityRatio ν p.1 p.2
    have hDm : Measurable D := by dsimp [D,innerEmb,densityRatio]; fun_prop
    have hDs : Integrable (fun p => D p ^ 2) P :=
      ⟨(hDm.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).2 hδ.lt_top⟩
    have hI : Integrable (fun p : X × Z => regZ ρ p.2) ν := by
      exact (integrable_map_measure hr.aestronglyMeasurable measurable_snd.aemeasurable).1 (B.integrable h2)
    have hJ := (integrable_toReal_rnDeriv_mul_iff hac).2 hI
    change _ ≤ ENNReal.ofReal s * ∫⁻ p, ENNReal.ofReal (D p ^ 2) ∂ν.fst.prod ν.snd
    rw [lintegral_prod _ (hDm.pow_const 2).ennreal_ofReal.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hDs.prod_right_ae,hJ.prod_right_ae,unbiased] with x hDx hJx hux
    let d' := fun z => D (x,z)
    have hd' : MemLp d' 2 ν.snd :=
      (memLp_two_iff_integrable_sq ((hDm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).2 hDx
    have hi := hd'.integrable_mul B
    have ha : Integrable (F (η x)) ν.snd := by
      apply (hi.add hJx).congr
      filter_upwards with z
      change (innerEmb η ψ x z - densityRatio ν x z) * regZ ρ z +
        densityRatio ν x z * regZ ρ z = innerEmb η ψ x z * regZ ρ z
      ring
    rw [hval _ ha, ← hux]
    have he : (∫ z, F (η x) z ∂ν.snd) - (∫ z, regZ ρ z * densityRatio ν x z ∂ν.snd) =
        ∫ z, d' z * regZ ρ z ∂ν.snd := by
      rw [← integral_sub ha (by simpa [densityRatio,mul_comm] using hJx)]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [F,d',D,innerEmb]
      ring
    rw [he, ← ofReal_integral_eq_lintegral_ofReal hDx (.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul hs]
    apply ENNReal.ofReal_le_ofReal
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hd' : MemLp d' (ENNReal.ofReal 2) ν.snd)
      (by simpa using B : MemLp (regZ ρ) (ENNReal.ofReal 2) ν.snd)
    have hab := norm_integral_le_integral_norm (fun z => d' z * regZ ρ z) (μ := ν.snd)
    simp only [norm_mul] at hab
    have hc := hab.trans hcs
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hc
    norm_num [Real.norm_eq_abs,sq_abs] at hc
    have hh := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hh
    have hnon : 0 ≤ ∫ z, d' z ^ 2 ∂ν.snd := integral_nonneg fun _ => sq_nonneg _
    exact hh.trans (by simpa only [mul_comm s] using mul_le_mul_of_nonneg_left hmoment hnon)
  · have scalar (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (haG : a ≤ G) (hbG : b ≤ G) :
        2*(b-a)^2 ≤ (1+G)^4 * (((1+a)*Real.log (1+b)-a*Real.log b) -
          ((1+a)*Real.log (1+a)-a*Real.log a)) := by
      clear * - ha hb haG hbG
      let C := (1+G)^4
      let F (x : ℝ) := C*((1+a)*Real.log (1+x)-a*Real.log x)-2*(x-a)^2
      let D (x : ℝ) := (x-a)*(C/(x*(1+x))-4)
      have der (x : ℝ) (hx : 0 < x) : HasDerivAt F (D x) x := by
        have h1 : 1+x ≠ 0 := by linarith
        have H := ((((hasDerivAt_id x).const_add 1).log h1).const_mul (1+a)).sub
          ((Real.hasDerivAt_log hx.ne').const_mul a)
        apply HasDerivAt.congr_deriv ((H.const_mul C).sub ((((hasDerivAt_id x).sub_const a).pow 2).const_mul 2))
        dsimp [D]
        field_simp; ring
      have coeff (x : ℝ) (hx : 0 < x) (hxG : x ≤ G) : 0 ≤ C/(x*(1+x))-4 := by
        apply sub_nonneg.mpr
        apply (le_div_iff₀ (by positivity)).2
        have hG : 0 ≤ G := hx.le.trans hxG
        have h1 := mul_le_mul hxG (show 1+x ≤ 1+G by linarith) (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ G)
        dsimp [C]
        nlinarith [sq_nonneg (G-1), show 0 ≤ G^3 by positivity, show 0 ≤ G^4 by positivity]
      have cont (l u : ℝ) (hl : 0 ≤ l) (hal : a = 0 ∨ 0 < l) : ContinuousOn F (Set.Icc l u) := by
        intro x hx
        have hx0 := hx.1
        rcases hal with rfl | hl'
        · simp only [F,zero_mul,sub_zero,add_zero,one_mul]
          apply ContinuousAt.continuousWithinAt
          fun_prop (disch := linarith)
        · exact (der x (by linarith)).continuousAt.continuousWithinAt
      have hmin : F a ≤ F b := by
        rcases lt_trichotomy a b with h | rfl | h
        · obtain ⟨x,hx,H⟩ := exists_hasDerivAt_eq_slope F D h
            (cont a b ha (eq_or_lt_of_le ha |>.imp Eq.symm id)) (fun x hx => der x (ha.trans_lt hx.1))
          have hs : 0 ≤ D x := mul_nonneg (sub_nonneg.mpr hx.1.le) (coeff x (ha.trans_lt hx.1) (hx.2.le.trans hbG))
          rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at H
          linarith [mul_nonneg hs (sub_nonneg.mpr h.le)]
        · exact le_rfl
        · obtain ⟨x,hx,H⟩ := exists_hasDerivAt_eq_slope F D h
            (cont b a hb.le (Or.inr hb)) (fun x hx => der x (hb.trans hx.1))
          have hs : D x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) (coeff x (hb.trans hx.1) (hx.2.le.trans haG))
          rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at H
          linarith [mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr h.le)]
      dsimp [F,C] at hmin
      linarith only [hmin]
    have odds (a b : ℝ) (hb : 0 < b) :
        a*Real.log (1+1/b)+Real.log (1+b) = (1+a)*Real.log (1+b)-a*Real.log b := by
      rw [show 1+1/b = (1+b)/b by field_simp; ring,
        Real.log_div (by linarith) hb.ne']
      ring
    have scalarOdds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (haG : a ≤ G) (hbG : b ≤ G) :
        (b-a)^2 ≤ (1+G)^4 * ((a*Real.log (1+1/b)+Real.log (1+b)) -
          (a*Real.log (1+1/a)+Real.log (1+a))) / 2 := by
      rw [odds a b hb]
      have he : a*Real.log (1+1/a)+Real.log (1+a) = (1+a)*Real.log (1+a)-a*Real.log a := by
        rcases ha.eq_or_lt with h|h
        · simp [← h]
        · exact odds a a h
      rw [he]
      linarith only [scalar a b ha hb haG hbG]
    clear scalar odds
    let P := ν.fst.prod ν.snd
    have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
    let A (p : X × Z) := densityRatio ν p.1 p.2
    let B (p : X × Z) := innerEmb η ψ p.1 p.2
    have hA : Measurable A := (Measure.measurable_rnDeriv ν P).ennreal_toReal
    have hB : Measurable B := by
      dsimp [B, innerEmb]
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((measurable_pi_apply i).comp (hη.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp (hψ.comp measurable_snd))
    have hA0 (p) : 0 ≤ A p := ENNReal.toReal_nonneg
    have baselinePos : Integrable (fun p => A p * Real.log (1+1/A p)) P := by
      refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun p => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hA0 p) (Real.log_nonneg (by
        have := hA0 p
        linarith [one_div_nonneg.mpr (hA0 p)])))]
      rcases (hA0 p).eq_or_lt with h|h
      · simp [← h]
      have H := Real.log_le_sub_one_of_pos (show 0 < 1+1/A p by positivity)
      calc
        _ ≤ A p * (1+1/A p-1) := mul_le_mul_of_nonneg_left H h.le
        _ = 1 := by field_simp; ring
    let pos (p : X × Z) := (p.1,p.2,(1:ℝ))
    let neg (p : X × Z) := (p.1,p.2,(-1:ℝ))
    have mp : Measurable pos := by dsimp [pos]; fun_prop
    have mn : Measurable neg := by dsimp [neg]; fun_prop
    have splitLoss (L : X × Z × ℝ → ℝ) (hL : Measurable L)
        (hp : Integrable (L ∘ pos) ν) (hn : Integrable (L ∘ neg) P) :
        (∫ t, L t ∂contrastDist ν) = (∫ p, A p * L (pos p) + L (neg p) ∂P)/2 := by
      have h1 := (integrable_map_measure hL.aestronglyMeasurable mp.aemeasurable).2 hp
      have h2 := (integrable_map_measure hL.aestronglyMeasurable mn.aemeasurable).2 hn
      have ip : Integrable (fun p => A p * L (pos p)) P := (integrable_toReal_rnDeriv_mul_iff hac).2 hp
      have inn : Integrable (fun p => L (neg p)) P := hn
      have val : (∫ p, A p * L (pos p) ∂P) = ∫ p, L (pos p) ∂ν := integral_toReal_rnDeriv_mul hac
      unfold contrastDist
      rw [integral_add_measure (h1.smul_measure (by simp)) (h2.smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_map mp.aemeasurable hL.aestronglyMeasurable,
        integral_map mn.aemeasurable hL.aestronglyMeasurable, integral_add ip inn,val]
      norm_num [smul_eq_mul]; ring
    let L (t : X × Z × ℝ) := Real.log (1+1/(B (t.1,t.2.1))^t.2.2)
    let J (t : X × Z × ℝ) := Real.log (1+1/(A (t.1,t.2.1))^t.2.2)
    have hlm : Measurable L := by dsimp [L]; fun_prop
    have hjm : Measurable J := by dsimp [J]; fun_prop
    have hi : Integrable L ((2⁻¹ : ℝ≥0∞) • ν.map pos + (2⁻¹ : ℝ≥0∞) • P.map neg) := hint
    have hp := (integrable_map_measure hlm.aestronglyMeasurable mp.aemeasurable).1
      ((integrable_smul_measure (by norm_num) (by norm_num)).1 (integrable_add_measure.1 hi).1)
    have hn := (integrable_map_measure hlm.aestronglyMeasurable mn.aemeasurable).1
      ((integrable_smul_measure (by norm_num) (by norm_num)).1 (integrable_add_measure.1 hi).2)
    have jp : Integrable (J ∘ pos) ν := by
      apply (integrable_toReal_rnDeriv_mul_iff hac).1
      change Integrable (fun p => A p * J (pos p)) P
      simpa [J,pos] using baselinePos
    have jn : Integrable (J ∘ neg) P := by
      refine Integrable.of_bound (hjm.comp mn).aestronglyMeasurable G ?_
      filter_upwards [hGs] with p h
      change ‖Real.log (1+1/(A p)^(-1:ℝ))‖ ≤ G
      simp only [Real.rpow_neg_one,one_div,inv_inv,Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.log_nonneg (by linarith [hA0 p]))]
      exact (Real.log_le_sub_one_of_pos (by linarith [hA0 p] : 0 < 1+A p)).trans (by
        change A p ≤ G at h
        linarith)
    let gap (p : X × Z) := (A p * L (pos p) + L (neg p)) - (A p * J (pos p) + J (neg p))
    have ig : Integrable gap P := (((integrable_toReal_rnDeriv_mul_iff hac).2 hp).add hn).sub
      (((integrable_toReal_rnDeriv_mul_iff hac).2 jp).add jn)
    have eg : epsOptDirect ν η ψ = (∫ p, gap p ∂P)/2 := by
      change (∫ t, L t ∂contrastDist ν) - (∫ t, J t ∂contrastDist ν) = _
      rw [splitLoss L hlm hp hn,splitLoss J hjm jp jn]
      unfold gap
      have i1 : Integrable (fun p => A p * L (pos p) + L (neg p)) P := ((integrable_toReal_rnDeriv_mul_iff hac).2 hp).add hn
      have i2 : Integrable (fun p => A p * J (pos p) + J (neg p)) P := ((integrable_toReal_rnDeriv_mul_iff hac).2 jp).add jn
      rw [integral_sub i1 i2]
      ring
    have point : ∀ᵐ p ∂P, (B p-A p)^2 ≤ (1+G)^4 * gap p / 2 := by
      filter_upwards [hGs,hGe,hpos] with p ha hb hp
      simpa [B,gap,L,J,pos,neg,Real.rpow_neg_one,one_div] using
        scalarOdds (A p) (B p) (hA0 p) hp ha hb
    have iErr : Integrable (fun p => (B p-A p)^2) P := by
      apply ((ig.const_mul ((1+G)^4)).div_const 2).mono' ((hB.sub hA).pow_const 2).aestronglyMeasurable
      filter_upwards [point] with p h
      simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (B p-A p))] using h
    have calibration : (∫ p, (B p-A p)^2 ∂P) ≤ (1+G)^4 * epsOptDirect ν η ψ := by
      rw [eg, ← mul_div_assoc, ← integral_const_mul, ← integral_div]
      exact integral_mono_ae iErr ((ig.const_mul _).div_const _) point
    change (∫⁻ p, ENNReal.ofReal ((B p - A p)^2) ∂P) ≤ ENNReal.ofReal ((1+G)^4 * epsOptDirect ν η ψ)
    rw [← ofReal_integral_eq_lintegral_ofReal iErr (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal calibration

end MultiViewRedundancy
