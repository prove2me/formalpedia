-- Prove2me | solution 1 for GlobalTheory.RightTranslationL2Continuity.setLIntegral_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:10.655246+00:00
-- url     : https://prove2.me/submissions/1b22326f-ca4a-452d-a69f-2feee477b780

import Mathlib
import Definitions.hex_ef.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainFlowIntegralIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.RightTranslationL2Continuity
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
namespace GlobalTheory.RightTranslationL2Continuity
theorem _root_.solution (μ : Measure H) [μ.IsHaarMeasure] (Γ : Subgroup H) [Countable Γ]
    {𝓕 : Set H} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (F : H → ℝ≥0∞)
    (hF : ∀ g ∈ Γ, ∀ x, F (g * x) = F x) (h : H) :
    ∫⁻ x in 𝓕, F (x * h) ∂μ = (Measure.modularCharacterFun h : ℝ≥0∞) * ∫⁻ x in 𝓕, F x ∂μ := by
  let e : H ≃ᵐ H := MeasurableEquiv.mulRight h
  let T : Set H := (fun y => y * h⁻¹) ⁻¹' 𝓕
  have hq : Measure.QuasiMeasurePreserving (fun y : H => y * h⁻¹) μ μ :=
    ⟨measurable_mul_const _, by
      rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
      exact Measure.smul_absolutelyContinuous⟩
  have hT : IsFundamentalDomain Γ T μ :=
    h𝓕.preimage_of_equiv hq (e := id) Function.bijective_id (fun g x => by
      simp [Subgroup.smul_def, smul_eq_mul, mul_assoc])
  have heT : e ⁻¹' T = 𝓕 := by
    ext x; simp [T, e]
  have hmap : μ.map e = Measure.modularCharacterFun h • μ :=
    Measure.map_right_mul_eq_modularCharacterFun_smul μ h
  calc ∫⁻ x in 𝓕, F (x * h) ∂μ = ∫⁻ y, F y ∂((μ.restrict 𝓕).map e) :=
        (lintegral_map_equiv F e).symm
    _ = ∫⁻ y, F y ∂((μ.map e).restrict T) := by rw [e.restrict_map μ T, heT]
    _ = (Measure.modularCharacterFun h : ℝ≥0∞) * ∫⁻ y in T, F y ∂μ := by
        rw [hmap, Measure.restrict_smul, lintegral_smul_measure]
        rfl
    _ = _ := by rw [hT.setLIntegral_eq h𝓕 F (fun g x => hF g g.2 x)]
end GlobalTheory.RightTranslationL2Continuity
