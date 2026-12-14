-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.Glob.DBoundH.gramB_cont
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:30:22.1481+00:00
-- url     : https://prove2.me/submissions/8998a175-ff6d-4b14-8411-0d48657752ae

import Mathlib
import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundH
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ} {T : Type} [TopologicalSpace T]
theorem solution {m : ℕ} (ε : Fin m → Bool) (b : Bool) (i j : Fin n) :
    Continuous fun u : Fin m → Fin n → ℂ => gramB ε b u i j := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold gramB; first | fun_prop | continuity | measurability | simp_all | aesop)
