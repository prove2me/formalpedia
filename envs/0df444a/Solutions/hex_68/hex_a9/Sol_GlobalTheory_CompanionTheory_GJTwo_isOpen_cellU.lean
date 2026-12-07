-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJTwo.isOpen_cellU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:54.491555+00:00
-- url     : https://prove2.me/submissions/b8e048dd-ab8c-4361-9c48-50d978e06b58

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_88.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFixedFunction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJTwo
theorem _root_.solution : IsOpen (cellU F) := by
  have h1 : Continuous fun p : (Fin 2 → F) × F × F => p.2.2 := continuous_snd.snd
  have h2 : Continuous fun p : (Fin 2 → F) × F × F => p.1 1 := (continuous_apply 1).comp continuous_fst
  exact (isOpen_compl_singleton.preimage h1).inter (isOpen_compl_singleton.preimage h2)
end GlobalTheory.CompanionTheory.GJTwo
