-- Prove2me | solution 3 for Formalism.IndefR.Fin.Four.mem_smulSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:17.132544+00:00
-- url     : https://prove2.me/submissions/bf1cebdf-0473-49dd-8bb1-7bc2c1ffdd10

import Mathlib
import Definitions.hex_3c.hex_2d.Def_Lemmata_MiscLemmasC_Imports
import Definitions.hex_af.hex_0b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SmulSubMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Four
variable {W : Type*} [AddCommGroup W]
theorem solution {k : ℕ} {H : AddSubgroup W} {x : W} : x ∈ smulSub k H ↔ ∃ u ∈ H, k • u = x := by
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
  | (try unfold smulSub; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
