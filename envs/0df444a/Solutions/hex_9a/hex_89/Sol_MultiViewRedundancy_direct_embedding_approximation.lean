-- Prove2me | solution 1 for MultiViewRedundancy.direct_embedding_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:31:56.212141+00:00
-- url     : https://prove2.me/submissions/d50effcf-27ae-4fe4-95fa-a11cacf69fc7

import Mathlib
import Definitions.hex_e9.hex_26.Def_MultiViewRedundancy_Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MultiViewRedundancy

theorem _root_.solution {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure (X × Z × ℝ)) [IsProbabilityMeasure ρ] (hY : MemLp (fun t => t.2.2) 2 ρ)
    (hac : lawXZ ρ ≪ (lawXZ ρ).fst.prod (lawXZ ρ).snd)
    {m : ℕ} (η : X → Fin m → ℝ) (ψ : Z → Fin m → ℝ) (hη : Measurable η) (hψ : Measurable ψ) :
    ∃ w : Fin m → ℝ,
      ∫⁻ x, ENNReal.ofReal ((∑ i, w i * η x i - muFn ρ x) ^ 2) ∂(lawXZ ρ).fst ≤
        ENNReal.ofReal (∫ t, t.2.2 ^ 2 ∂ρ) * epsDirect (lawXZ ρ) η ψ := by
  classical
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

end MultiViewRedundancy
