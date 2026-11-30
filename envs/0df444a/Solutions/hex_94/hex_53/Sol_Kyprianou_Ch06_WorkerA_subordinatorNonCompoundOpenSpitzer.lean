-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.subordinatorNonCompoundOpenSpitzer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:57:18.802279+00:00
-- url     : https://prove2.me/submissions/d4279608-57a0-4392-a71b-54f6641987f8

import Theorems.hex_63.hex_f6.Thm_Kyprianou_Ch06_onlyCompoundPoissonHasClosedNotOpenRegularity
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Arbitrarily early entrance forces the infimum of entrance times to be zero. -/
theorem early_hits_zero {Omega : Type} (X : NNReal → Omega → Real)
    (w : Omega) (B : Set Real)
    (h : ∀ r : NNReal, 0 < r → ∃ t : NNReal, 0 < t ∧ t < r ∧ X t w ∈ B) :
    firstEntranceTime X 0 B w = 0 := by
  apply le_antisymm
  · by_contra! hb
    obtain ⟨v, hv, hvq⟩ := exists_between hb
    have hvt : v ≠ ⊤ := ne_of_lt (hvq.trans_le le_top)
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hvt
    have hr : 0 < r := WithTop.coe_lt_coe.mp hv
    obtain ⟨t, ht, htr, hB⟩ := h r hr
    have hle : firstEntranceTime X 0 B w ≤ (t : WithTop NNReal) :=
      sInf_le ⟨t, ⟨ht, by simpa only [zero_add] using hB⟩, rfl⟩
    exact (not_le_of_gt (WithTop.coe_lt_coe.mpr htr |>.trans hvq)) hle
  · exact bot_le

/-- The logarithmic integral diverges at zero. -/
theorem reciprocal_lintegral_Ioo_top :
    (∫⁻ t in Set.Ioo (0 : Real) 1, ENNReal.ofReal (1 / t) ∂volume) = ⊤ := by
  by_contra hn
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : Real) 1)] (fun t : Real => t⁻¹) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact inv_nonneg.mpr ht.1.le
  have hfin : HasFiniteIntegral (fun t : Real => t⁻¹)
      (volume.restrict (Set.Ioo 0 1)) :=
    (hasFiniteIntegral_iff_ofReal hnonneg).mpr
      (by simpa only [one_div] using lt_top_iff_ne_top.mpr hn)
  have hi : IntegrableOn (fun t : Real => t⁻¹) (Set.Ioo 0 1) volume :=
    ⟨measurable_inv.aestronglyMeasurable, hfin⟩
  have hp : IntegrableOn (fun t : Real => t ^ (-1 : Real)) (Set.Ioo 0 1) volume := by
    simpa only [Real.rpow_neg_one] using hi
  exact (lt_irrefl (-1 : Real))
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (show (0 : Real) < 1 from zero_lt_one)).mp hp)

/-- A subordinator with nonzero mass at every positive time has divergent positive occupation. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hSubordinator : IsSubordinatorProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X) :
    IsRegularFor P X 0 (Set.Ioi 0) ∧ PositiveOccupationDiverges P X := by
  have hclosedAE : ∀ᵐ w ∂P, firstEntranceTime X 0 (Set.Ici 0) w = 0 := by
    filter_upwards [hSubordinator.2, hX.2.1] with w hm hz
    apply early_hits_zero
    intro r hr
    obtain ⟨t, ht, htr⟩ := exists_between hr
    refine ⟨t, ht, htr, ?_⟩
    exact hz ▸ hm (show (0 : NNReal) ≤ t from bot_le)
  have hclosed : IsRegularFor P X 0 (Set.Ici 0) := by
    unfold IsRegularFor
    have heq : {w | firstEntranceTime X 0 (Set.Ici 0) w = 0} =ᵐ[P] Set.univ := by
      filter_upwards [hclosedAE] with w hw
      apply propext
      change (firstEntranceTime X 0 (Set.Ici 0) w = 0) ↔ True
      simp only [hw, iff_true]
    rw [measure_congr heq, measure_univ]
  have hopen : IsRegularFor P X 0 (Set.Ioi 0) := by
    by_contra hnot
    exact hNonCompound (onlyCompoundPoissonHasClosedNotOpenRegularity P X hX hclosed hnot)
  refine ⟨hopen, ?_⟩
  have hmass (t : NNReal) (ht : 0 < t) : P {w | X t w > 0} = 1 := by
    let E := {w | firstEntranceTime X 0 (Set.Ioi 0) w = 0}
    let G := {w | Monotone (fun u : NNReal => X u w)}
    have heq : (E ∩ G : Set Omega) =ᵐ[P] E := by
      filter_upwards [hSubordinator.2] with w hw
      apply propext
      change w ∈ E ∩ G ↔ w ∈ E
      exact ⟨fun h => h.1, fun h => ⟨h, hw⟩⟩
    have hsub : E ∩ G ⊆ {w | X t w > 0} := by
      intro w hw
      obtain ⟨he, hm⟩ := hw
      by_contra! hnot
      have hle : (t : WithTop NNReal) ≤ firstEntranceTime X 0 (Set.Ioi 0) w := by
        apply le_sInf
        rintro _ ⟨r, ⟨hr, hpos⟩, rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra! hrt
        have h := hm hrt.le
        change 0 < (0 : Real) + X r w at hpos
        change ¬ 0 < X t w at hnot
        exact hnot (lt_of_lt_of_le (by simpa only [zero_add] using hpos) h)
      change firstEntranceTime X 0 (Set.Ioi 0) w = 0 at he
      rw [he] at hle
      exact (not_le_of_gt ht) (WithTop.coe_le_coe.mp hle)
    have hle := measure_mono (μ := P) hsub
    rw [measure_congr heq] at hle
    change P E = 1 at hopen
    rw [hopen] at hle
    exact le_antisymm (by simpa only [measure_univ] using
      (measure_mono (μ := P) (Set.subset_univ {w | X t w > 0}))) hle
  unfold PositiveOccupationDiverges
  rw [← reciprocal_lintegral_Ioo_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  rw [hmass t.toNNReal (Real.toNNReal_pos.mpr ht.1), mul_one]
