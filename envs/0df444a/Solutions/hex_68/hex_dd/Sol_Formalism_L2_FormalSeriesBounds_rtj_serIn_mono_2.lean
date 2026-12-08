-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.rtj_serIn_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:15:33.149106+00:00
-- url     : https://prove2.me/submissions/431d7097-b8b5-4f70-be57-07d91b542871

import Definitions.hex_84.hex_91.Def_Formalism_LocalToGlobal_CharacterGerms_MemVarsProdAll
import Definitions.hex_0e.hex_ec.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
variable {K : Type} [Field K] {σ : Type}
theorem solution {A B : Set σ} (h : A ⊆ B) {F : MvPowerSeries σ K} (hF : rtjSerIn A F) :
    rtjSerIn B F := by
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
  | (try unfold rtjSerIn; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
