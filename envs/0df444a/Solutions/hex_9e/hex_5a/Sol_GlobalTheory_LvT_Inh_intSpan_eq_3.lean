-- Prove2me | solution 3 for GlobalTheory.LvT.Inh.intSpan_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:35.579952+00:00
-- url     : https://prove2.me/submissions/22ecb9ea-5046-41e9-a867-67b4f4bafe0f

import Mathlib
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
theorem solution (D : D7) (w : D.what₂.places.Pl) {n : ℕ} (lam : D.what₂.Tau → DomWeight n) :
    IntSpan D w lam = spanO D.what₂.embLL (Ow D w) lam := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold IntSpan; try unfold lam; try unfold spanO; first | rfl | omega | ring | norm_num | simp_all | grind)
