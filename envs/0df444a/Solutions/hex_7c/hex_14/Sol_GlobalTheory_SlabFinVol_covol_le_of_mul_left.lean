-- Prove2me | solution 1 for GlobalTheory.SlabFinVol.covol_le_of_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:56:30.737862+00:00
-- url     : https://prove2.me/submissions/84278ba7-8a71-4ff7-bb55-1697b962aa02

import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
import Definitions.hex_73.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_LatticeIdealNonzero
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeSiegelStep
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeft
import Definitions.hex_b6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CovolumeUnitDetNormSlabLatticeAutLtTop
import Theorems.hex_d1.hex_dd.Thm_GlobalTheory_HaarLeftInv_measurePreserving_mul_left
import Theorems.hex_dd.hex_6d.Thm_GlobalTheory_MeanDual_measurePreserving_mul_left
import Theorems.hex_a3.hex_06.Thm_GlobalTheory_OrbitTerm_map_haarGL_mul_left_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.SlabFinVol
open GlobalTheory.FlagMeas GlobalTheory.MeanDual
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.SlabFinVol
theorem _root_.solution (Γ Γ' : Set (MatInf E j)) (h : MatInf E j) (hh : 0 < detNorm E j h)
    (A B : Set (MatInf E j)) (hAB : ∀ x ∈ A, h * x ∈ B)
    (hΓ : ∀ δ ∈ Γ', ∃ δ₀ ∈ Γ, ∀ x, h * (δ₀ * x) = δ * (h * x)) :
    covol Γ (haarGL E j) A ≤ covol Γ' (haarGL E j) B := by
  unfold covol
  refine le_iInf fun D' => le_iInf fun hD' => le_iInf fun hc => ?_
  have hmeas : Measurable (fun g : MatInf E j => h * g) :=
    (GlobalTheory.MeanDual.measurePreserving_mul_left E j h hh).measurable
  refine iInf_le_of_le ((fun g => h * g) ⁻¹' D') (iInf_le_of_le (hmeas hD') (iInf_le_of_le ?_ ?_))
  · intro x hx
    obtain ⟨δ, hδ, hx'⟩ := hc (h * x) (hAB x hx)
    obtain ⟨δ₀, hδ₀, H⟩ := hΓ δ hδ
    refine ⟨δ₀, hδ₀, ?_⟩
    show h * (δ₀ * x) ∈ D'
    rw [H]; exact hx'
  · rw [← Measure.map_apply hmeas hD', GlobalTheory.OrbitTerm.map_haarGL_mul_left_eq E j h hh]
end GlobalTheory.SlabFinVol
