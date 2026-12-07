-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini.integrable_Ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:16.04564+00:00
-- url     : https://prove2.me/submissions/8af91ad1-bccf-4cbd-847c-37bd0362480a

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_6e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftRightPartialFourierIntegralEq
import Theorems.hex_99.hex_b8.Thm_GlobalTheory_CompanionTheory_GJHaar_gjm1
import Theorems.hex_6e.hex_67.Thm_GlobalTheory_CompanionTheory_GJTwo_Ff_eq
import Theorems.hex_a0.hex_08.Thm_GlobalTheory_CompanionTheory_GJTwo_hG_eq_map
import Theorems.hex_68.hex_a9.Thm_GlobalTheory_CompanionTheory_GJTwo_isOpen_cellU
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_CompanionTheory_GJTwo_measurable_cellD
import Theorems.hex_d4.hex_ba.Thm_GlobalTheory_CompanionTheory_GJTwo_measurable_cellPsi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini
theorem _root_.solution {ψ : AddChar F Circle} (hψ : IsStd ψ) {f : GL (Fin 2) F → ℂ}
    (hf : Integrable f (LFS.hG ψ)) :
    Integrable (GJTwo.Ff f) (GJTwo.cM ψ) ∧
      ∫ g, f g ∂LFS.hG ψ = ∫ p, GJTwo.Ff f p ∂GJTwo.cM ψ := by
  have hU : MeasurableSet (GJTwo.cellU F) := GJTwo.isOpen_cellU.measurableSet
  have hmap := GJTwo.hG_eq_map GJHaar.gjm1 hψ
  rw [hmap] at hf
  have hs := hf.aestronglyMeasurable
  constructor
  · rw [integrable_map_measure hs GJTwo.measurable_cellPsi.aemeasurable, GJTwo.cellNu,
      integrable_withDensity_iff_integrable_smul GJTwo.measurable_cellD] at hf
    rw [GJTwo.Ff_eq, integrable_indicator_iff hU]
    exact hf
  · rw [hmap, integral_map GJTwo.measurable_cellPsi.aemeasurable hs, GJTwo.cellNu,
      integral_withDensity_eq_integral_smul GJTwo.measurable_cellD, GJTwo.Ff_eq,
      integral_indicator hU]
    rfl
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini
