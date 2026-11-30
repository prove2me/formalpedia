-- Prove2me | solution 1 for PositivityTheory.ThKCT.Unf.eq_one_of_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:56:12.254244+00:00
-- url     : https://prove2.me/submissions/98c68af5-82aa-41d0-9e51-08fb7d18b9b2

import Definitions.hex_43.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ModulusCharacterUnitActionProductStatement
import Definitions.hex_bf.hex_e2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitsDecompositionFlowCompactStatement
import Definitions.hex_10.hex_cd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsRealFlowAdelicUnitsStatement
import Definitions.hex_e0.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RationalTuplesDiscreteCocompactAdelicStatement
import Definitions.hex_a3.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdeleRingCocompactDiscreteNumberFieldStatement
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d8.hex_ea.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfMod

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
open GlobalTheory.Doubling (absE)
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf
namespace PositivityTheory.ThKCT.Unf
theorem _root_.solution {T : Type} [Group T] (φ : T →* ℝ≥0) {b : ℝ≥0} (h : ∀ t, φ t ≤ b) (t : T) : φ t = 1 := by
  have k : ∀ t, φ t ≤ 1 := fun t => not_lt.1 fun h1 => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b h1
    exact absurd (h (t ^ n)) (by rw [map_pow]; exact not_le.2 hn)
  refine le_antisymm (k t) ?_
  calc 1 = φ t * φ t⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ φ t := mul_le_of_le_one_right' (k _)
end PositivityTheory.ThKCT.Unf
