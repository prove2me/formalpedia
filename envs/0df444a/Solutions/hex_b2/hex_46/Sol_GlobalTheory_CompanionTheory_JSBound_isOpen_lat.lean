-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.isOpen_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:54:59.025396+00:00
-- url     : https://prove2.me/submissions/37b9fba8-77b0-4943-a902-561e7f12a721

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_62.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfTrivialInteger
import Theorems.hex_67.hex_b1.Thm_GlobalTheory_CompanionTheory_JSBound_lat_eq_preimage
import Theorems.hex_92.hex_9e.Thm_GroundTheory_Automorphic_Measures_isOpen_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel NNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution (m M : ℕ) : IsOpen (lat F m M) := by
  rw [lat_eq_preimage]
  exact Measures.isOpen_box.preimage (Homeomorph.continuous _)
end GlobalTheory.CompanionTheory.JSBound
