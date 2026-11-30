-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.ge_lpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:38:43.650676+00:00
-- url     : https://prove2.me/submissions/89e84b62-39d5-4094-ba5c-3eb76110d77a

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
variable {A A' : ℕ → Matrix (Fin n) (Fin n) C} {B B' : Matrix (Fin n) (Fin n) C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
theorem _root_.solution (k : ℕ) : V.Ge (k : ℝ) ((V.l : C) ^ k) := by
  show ((k : ℝ) : WithTop ℝ) ≤ V.v ((V.l : C) ^ k)
  rw [AddValuation.map_pow, V.v_l, nsmul_one]
  simp
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
