-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.continuous_block_concatenation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:54:43.12443+00:00
-- url     : https://prove2.me/submissions/16fe8890-4b7b-414c-9836-bd585106c620

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_9b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzBruhatMatrix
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (A B : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F) :
    Continuous fun M : Matrix (Fin 2) (Fin 2) F => cat3 (A * M * B) v := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cat3; first | fun_prop | continuity | measurability | simp_all | aesop)
