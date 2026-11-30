-- Prove2me | solution 1 for ProbabilityTheory.IsBrownianReal.reflection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:40:03.255999+00:00
-- url     : https://prove2.me/submissions/ff8e301e-ef98-45b1-8fde-032a02a43d2e

import Theorems.hex_13.hex_be.Thm_PeskirShiryaev_UltimateMaximum_maximum_identDistrib_abs
import Theorems.hex_c6.hex_56.Thm_ProbabilityTheory_IsBrownianReal_mk_ae_forall_eq
import Theorems.hex_70.hex_71.Thm_ProbabilityTheory_IsPreBrownianReal_isBrownianReal_mk
import Theorems.hex_24.hex_36.Thm_ProbabilityTheory_IsPreBrownianReal_measurable_mk
import Theorems.hex_72.hex_3d.Thm_ProbabilityTheory_IsPreBrownianReal_continuous_mk

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
open PeskirShiryaev.UltimateMaximum

theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) {t : ℝ≥0} {c : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) :
    P.real {ω | c ≤ ⨆ s ≤ t, (X s ω).toEReal} = 2 * P.real {ω | c ≤ X t ω} := by
  let : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  let Y := hX.toIsPreBrownianReal.mk X
  have hY : IsBrownianReal Y P := hX.toIsPreBrownianReal.isBrownianReal_mk
  have hm (s : ℝ≥0) : Measurable (Y s) := hX.toIsPreBrownianReal.measurable_mk s
  have hcont (ω : Ω) : Continuous (Y · ω) :=
    hX.toIsPreBrownianReal.continuous_mk ω
  have hae : ∀ᵐ ω ∂P, ∀ s, Y s ω = X s ω := hX.mk_ae_forall_eq
  have hmax (ω : Ω) : (⨆ s ≤ t, (Y s ω).toEReal) = (maximum Y t ω : EReal) := by
    have hk : IsCompact ((fun s => Y s ω) '' Set.Icc 0 t) :=
      isCompact_Icc.image (hcont ω)
    have hn : ((fun s => Y s ω) '' Set.Icc 0 t).Nonempty :=
      ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    have hb := hk.bddAbove
    have hM : maximum Y t ω = sSup ((fun s => Y s ω) '' Set.Icc 0 t) := by
      unfold maximum
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨s, hs, he⟩
        exact ⟨s, ⟨zero_le, hs⟩, he⟩
      · rintro ⟨s, hs, he⟩
        exact ⟨s, hs.2, he⟩
    rw [hM]
    apply le_antisymm
    · refine iSup₂_le fun s hs => ?_
      exact_mod_cast le_csSup hb ⟨s, ⟨zero_le, hs⟩, rfl⟩
    · obtain ⟨s, hs, he⟩ := hk.sSup_mem hn
      rw [← he]
      exact le_iSup₂ (f := fun s _ => (Y s ω).toEReal) s hs.2
  have hA : {ω | c ≤ ⨆ s ≤ t, (X s ω).toEReal} =ᵐ[P]
      {ω | c ≤ maximum Y t ω} := by
    filter_upwards [hae] with ω hω
    have e : (⨆ s ≤ t, (X s ω).toEReal) = ⨆ s ≤ t, (Y s ω).toEReal := by
      simp_rw [hω]
    change ((c : EReal) ≤ _) = (_ ≤ _)
    rw [e, hmax]
    simp
  have hB : {ω | c ≤ X t ω} =ᵐ[P] {ω | c ≤ Y t ω} := by
    filter_upwards [hae] with ω hω
    change (c ≤ X t ω) = (c ≤ Y t ω)
    rw [hω t]
  have hdist := PeskirShiryaev.UltimateMaximum.maximum_identDistrib_abs P Y hY hm hcont t
  have hdist' : P {ω | c ≤ maximum Y t ω} = P {ω | c ≤ |Y t ω|} :=
    hdist.measure_mem_eq measurableSet_Ici
  have hL := hY.hasLaw_eval t
  have hne (a : ℝ) : ∀ᵐ ω ∂P, Y t ω ≠ a := by
    have hz : gaussianReal 0 t {a} = 0 :=
      gaussianReal_absolutelyContinuous _ ht.ne' (Real.volume_singleton)
    rw [← hL.map_eq, Measure.map_apply (hm t) (measurableSet_singleton a)] at hz
    rw [ae_iff]
    simp only [not_ne_iff] 
    exact hz
  have hsym : P {ω | Y t ω < -c} = P {ω | c < Y t ω} := by
    calc
      _ = gaussianReal 0 t (Set.Iio (-c)) := by
        rw [← hL.map_eq, Measure.map_apply (hm t) measurableSet_Iio]; rfl
      _ = Measure.map (fun x : ℝ => -x) (gaussianReal 0 t) (Set.Ioi c) := by
        rw [Measure.map_apply measurable_neg measurableSet_Ioi]
        congr 1
        ext x
        simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      _ = gaussianReal 0 t (Set.Ioi c) := by rw [gaussianReal_map_neg, neg_zero]
      _ = _ := by rw [← hL.map_eq, Measure.map_apply (hm t) measurableSet_Ioi]; rfl
  have hstrict : P {ω | c ≤ Y t ω} = P {ω | c < Y t ω} := by
    apply measure_congr
    filter_upwards [hne c] with ω hω
    exact propext ⟨fun h => lt_of_le_of_ne h (Ne.symm hω), le_of_lt⟩
  have habs : P {ω | c ≤ |Y t ω|} =
      P ({ω | c < Y t ω} ∪ {ω | Y t ω < -c}) := by
    apply measure_congr
    filter_upwards [hne c, hne (-c)] with ω h1 h2
    change (c ≤ |Y t ω|) = (c < Y t ω ∨ Y t ω < -c)
    apply propext
    rw [le_abs']
    constructor
    · rintro (h | h)
      · right; exact lt_of_le_of_ne h h2
      · left; exact lt_of_le_of_ne h (Ne.symm h1)
    · rintro (h | h)
      · right; exact h.le
      · left; linarith
  have hd : Disjoint {ω | c < Y t ω} {ω | Y t ω < -c} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    change c < Y t ω at h1
    change Y t ω < -c at h2
    linarith
  unfold Measure.real
  rw [measure_congr hA, measure_congr hB, hdist', habs,
    measure_union hd (measurableSet_lt (hm t) measurable_const),
    hsym, ← hstrict, ← two_mul, ENNReal.toReal_mul]
  norm_num
