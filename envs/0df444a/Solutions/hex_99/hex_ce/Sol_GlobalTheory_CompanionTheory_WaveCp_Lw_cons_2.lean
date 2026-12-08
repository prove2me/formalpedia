-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WaveCp.Lw_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:51:08.730192+00:00
-- url     : https://prove2.me/submissions/65e85d3d-aed8-4c69-8cc1-77276dd13633

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem solution (p : Bool × Fin n × Fin n) (w : List (Bool × Fin n × Fin n)) (f : Mat n → V) :
    Lw (p :: w) f = Ld (bs p) (Lw w f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
