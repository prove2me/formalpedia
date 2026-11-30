-- Prove2me | solution 1 for GlobalTheory.ThK.RankRed.MeanConst.rightInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:05:55.651174+00:00
-- url     : https://prove2.me/submissions/24c0b86c-d49c-4b56-ad7b-42945c1caab6

import Mathlib
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
import Definitions.hex_97.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanEqMeanConstTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RankRed GlobalTheory.ThK.RankRed.MeanConst
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.ThK.RankRed.MeanConst
theorem _root_.solution (Γ : Subgroup G) [Countable Γ] (ν : Measure G) [ν.IsHaarMeasure] {𝓝 : Set G}
    (h𝓝 : IsFundamentalDomain Γ 𝓝 ν) (hfin : ν 𝓝 ≠ ⊤) : ν.IsMulRightInvariant := ⟨fun n₀ => by
  let φ := Homeomorph.mulRight n₀
  haveI : (ν.map φ).IsHaarMeasure := Measure.isHaarMeasure_map_mul_right ν n₀
  have hc := Measure.isMulLeftInvariant_eq_smul (ν.map φ) ν
  set c := Measure.haarScalarFactor (ν.map φ) ν
  have hq : Measure.QuasiMeasurePreserving φ ν ν :=
    ⟨φ.continuous.measurable, by rw [hc]; exact Measure.smul_absolutelyContinuous⟩
  have h𝓝' : IsFundamentalDomain Γ (φ ⁻¹' 𝓝) ν :=
    h𝓝.preimage_of_equiv hq (e := id) Function.bijective_id fun g x => mul_assoc _ _ _
  have hm : ν (φ ⁻¹' 𝓝) = ν 𝓝 := h𝓝'.measure_eq h𝓝
  have h0 : ν 𝓝 ≠ 0 := h𝓝.measure_ne_zero (NeZero.ne ν)
  have hmap : (ν.map φ) 𝓝 = ν (φ ⁻¹' 𝓝) := MeasurableEquiv.map_apply φ.toMeasurableEquiv 𝓝
  have h1 : (c : ENNReal) * ν 𝓝 = 1 * ν 𝓝 := by
    calc (c : ENNReal) * ν 𝓝 = (c • ν) 𝓝 := by simp [Measure.smul_apply]
      _ = (ν.map φ) 𝓝 := by rw [hc]
      _ = 1 * ν 𝓝 := by rw [one_mul]; exact hmap.trans hm
  have hc1 : c = 1 := by
    have := (ENNReal.mul_left_inj h0 hfin).1 h1
    exact_mod_cast this
  show ν.map φ = ν
  rw [hc, hc1, one_smul]⟩
end GlobalTheory.ThK.RankRed.MeanConst
