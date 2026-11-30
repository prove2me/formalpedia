-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Vol.volumes_in_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:16.652947+00:00
-- url     : https://prove2.me/submissions/c150e8a5-e9f7-4048-96b1-2d275487f419

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f3.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarMeasureProdOfAddGroupsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_85.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsResidueEqZeroIff
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e7.hex_ba.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarProperties
import Theorems.hex_83.hex_69.Thm_GlobalTheory_CompanionTheory_SW_Vol_vol_lt_one
import Theorems.hex_67.hex_92.Thm_GlobalTheory_CompanionTheory_SW_Vol_map_unit
import Theorems.hex_c7.hex_78.Thm_GlobalTheory_CompanionTheory_SW_Vol_map_unif
import Theorems.hex_82.hex_31.Thm_GroundTheory_Global_natCard_residueField_adicCompletionIntegers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Vol
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.CompanionTheory.SW.Vol
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (lam : Measure (Fv F v)), IsStdV v lam → lam {t | Valued.v t < 1} = (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹ ∧ (∀ π : Fv F v, Valued.v π = WithZero.exp (-1 : ℤ) → lam.map (fun t => π * t) = (Ideal.absNorm v.asIdeal : ℝ≥0∞) • lam) ∧ (∀ u : Fv F v, Valued.v u = 1 → lam.map (fun t => u * t) = lam) ∧ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) = Ideal.absNorm v.asIdeal :=
  fun F _ _ v lam h => ⟨vol_lt_one v lam h, map_unif v lam h, map_unit v lam h,
    GroundTheory.Global.natCard_residueField_adicCompletionIntegers v⟩
end GlobalTheory.CompanionTheory.SW.Vol
