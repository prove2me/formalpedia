-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actual_stopped_height_identifies_zero_calendar_exponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:16:23.894711+00:00
-- url     : https://prove2.me/submissions/7e310599-c345-44cb-addc-5cc558beee00

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_89.hex_31.Thm_Kyprianou_Ch05_killedPotential_aliveLaplace_lintegral

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal

/-- Equality of stopped-height laws identifies a genuine killed model's
scalar exponent with the actual inverse clock's zero-calendar exponent. -/
theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (L : ℝ≥0 → Ω → ℝ≥0)
    (G : ℝ≥0 → Γ → ℝ≥0) (E : Γ → WithTop ℝ≥0)
    (η d : ℝ) (Pi : Measure ℝ) (K κ : ℝ → ℝ)
    (hY : IsKilledSubordinator Q (fun t z => (G t z : ℝ)) E η)
    (hK : IsKilledLaplaceTriplet η d Pi K)
    (hLap : ∀ (t : ℝ≥0) (β : ℝ), 0 ≤ β →
      (∫ z, Real.exp (-β * (G t z : ℝ)) ∂Q) = Real.exp (-(t : ℝ) * (K β - η)))
    (hClock : ∀ β : ℝ, 0 ≤ β →
      (∫ z, let t := inverseLocalTime L 1 z
        if t = ⊤ then (0 : ℝ) else Real.exp (-β * runningMaximum X (t.untopD 0) z) ∂P)
        = Real.exp (-κ β))
    (hMax : ∀ᵐ z ∂P, ∀ t, 0 ≤ runningMaximum X t z) :
    let D (z : Ω) := sSup ((fun t : ℝ≥0 => (L t z : WithTop ℝ≥0)) '' univ)
    let A (z : Ω) := (D z, fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < D z then
      ((runningMaximum X ((inverseLocalTime L t z).untopD 0) z).toNNReal : WithTop ℝ≥0)
      else ⊤)
    let B (z : Γ) := (E z, fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < E z then
      (G t z : WithTop ℝ≥0) else ⊤)
    Measurable A → Measurable B → P.map A = Q.map B →
    ∀ β : ℝ, 0 ≤ β → κ β = K β := by
  intro D A B hA hB hEq β hβ
  obtain ⟨U, hU⟩ := canonicalKilledPotentialFamilyV1 Q (fun t z => (G t z : ℝ)) E η hY
  let C := WithTop ℝ≥0 × (ℝ≥0 → WithTop ℝ≥0)
  let f (z : C) := if (↑(1 : ℝ≥0) : WithTop ℝ≥0) < z.1 then
    Real.exp (-β * (((z.2 1).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) else 0
  have hf : Measurable f := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    have ht := (measurable_pi_apply (1 : ℝ≥0)).comp
      (measurable_snd : Measurable (Prod.snd : C → ℝ≥0 → WithTop ℝ≥0))
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul (Measurable.untopD (0 : ℝ≥0) ht).coe_nnreal_real)
  have hM := integral_map (μ := P) hA.aemeasurable (f := f) hf.aestronglyMeasurable
  have hN := integral_map (μ := Q) hB.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [hEq] at hM
  have hTrans := hM.symm.trans hN
  have hCl :
      (∫ z, f (A z) ∂P) = Real.exp (-κ β) := by
    rw [← hClock β hβ]
    apply integral_congr_ae
    filter_upwards [hMax] with z hz
    have hi : inverseLocalTime L 1 z ≠ ⊤ ↔ (↑(1 : ℝ≥0) : WithTop ℝ≥0) < D z := by
      constructor
      · intro hfin
        by_contra! hD
        have hEm : {t : ℝ≥0 | 1 < L t z} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro t ht
          have ht' : (↑(1 : ℝ≥0) : WithTop ℝ≥0) < (L t z : WithTop ℝ≥0) := by
            exact_mod_cast ht
          exact (ht'.trans_le (le_sSup ⟨t, trivial, rfl⟩) : (↑(1 : ℝ≥0) : WithTop ℝ≥0) < D z).not_ge hD
        have heq : inverseLocalTime L 1 z = ⊤ := by
          unfold inverseLocalTime
          rw [hEm, image_empty, sInf_empty]
        exact hfin heq
      · intro hD
        have hu : ∃ t : ℝ≥0, 1 < L t z := by
          by_contra! hn
          exact hD.not_ge (sSup_le (by
            rintro _ ⟨t, _, rfl⟩
            change (L t z : WithTop ℝ≥0) ≤ (↑(1 : ℝ≥0) : WithTop ℝ≥0)
            exact_mod_cast hn t))
        rcases hu with ⟨u, huu⟩
        have hj : (u : WithTop ℝ≥0) ∈ (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
            {t : ℝ≥0 | 1 < L t z} := ⟨u, huu, rfl⟩
        exact ne_of_lt ((sInf_le hj).trans_lt (WithTop.coe_lt_top u))
    by_cases hs : (↑(1 : ℝ≥0) : WithTop ℝ≥0) < D z
    · have hn := hi.mpr hs
      simp only [f, A, hs, if_true, hn, if_false, WithTop.untopD_coe,
        Real.coe_toNNReal _ (hz _)]
    · have hn : inverseLocalTime L 1 z = ⊤ := not_ne_iff.mp (mt hi.mp hs)
      simp only [f, A, hs, if_false, hn, if_true]
  let S : Set Γ := {z | (↑(1 : ℝ≥0) : WithTop ℝ≥0) < E z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hY.2.2.1
  have hQcl : (∫ z, f (B z) ∂Q) = Real.exp (-K β) := by
    have hfB : (fun z => f (B z)) =
        S.indicator (fun z => Real.exp (-β * (G 1 z : ℝ))) := by
      funext z
      by_cases hs : (↑(1 : ℝ≥0) : WithTop ℝ≥0) < E z
      · rw [Set.indicator_of_mem (show z ∈ S from hs)]
        simp only [f, B, hs, if_true, WithTop.untopD_coe]
      · rw [Set.indicator_of_notMem (show z ∉ S from hs)]
        simp only [f, B, hs, if_false]
    have hQm : AEStronglyMeasurable (fun z => Real.exp (-β * (G 1 z : ℝ))) (Q.restrict S) := by
      apply ((hf.comp hB).aestronglyMeasurable (μ := Q.restrict S)).congr
      filter_upwards [self_mem_ae_restrict (μ := Q) hS] with z hz
      exact (congrFun hfB z).trans (Set.indicator_of_mem hz _)
    rw [hfB, integral_indicator hS, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hQm]
    have hr := killedPotential_aliveLaplace_lintegral Q (fun t z => (G t z : ℝ))
      E η d Pi K hY hK hLap U hU 1 zero_le_one β hβ
    simpa [S, Real.toNNReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      congrArg ENNReal.toReal hr
  exact neg_injective (Real.exp_injective (hCl.symm.trans (hTrans.trans hQcl)))
