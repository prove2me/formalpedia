-- Prove2me | solution 3 for GlobalTheory.BrauerNesbittMatrix.colRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:49.279466+00:00
-- url     : https://prove2.me/submissions/9fbcc291-a40e-49bd-9181-1a833545f5a0

import Mathlib
import Definitions.hex_ec.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqBindersStatement
import Definitions.hex_dd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEqStatement
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.BrauerNesbittMatrix
theorem solution {k G : Type} [Field k] [Monoid G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) k) (g : G) :
    colRep ρ g = Matrix.toLin' (ρ g) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold colRep; try unfold Matrix.toLin; first | rfl | simp_all | ring | omega | grind | aesop)
