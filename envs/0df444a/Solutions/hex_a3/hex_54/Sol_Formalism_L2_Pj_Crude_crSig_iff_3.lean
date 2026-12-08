-- Prove2me | solution 3 for Formalism.L2.Pj.Crude.crSig_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:06:21.786277+00:00
-- url     : https://prove2.me/submissions/0f6742c2-de1f-4630-b61f-1dce5409917a

import Definitions.hex_e6.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_RowDeg
import Definitions.hex_cf.hex_c1.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.Crude
open MvPolynomial Formalism.L2.Pj
variable {T : Type} [Fintype T] [DecidableEq T] (r : T → ℕ) (n : ℕ)
variable {r n}
theorem solution {τ : T} {x i : Fin (r τ)} {y : Fin n} :
    (∃ b : Fin n, (⟨τ, x, y⟩ : Letter T r n) = ⟨τ, i, b⟩) ↔ x = i := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold Letter; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
