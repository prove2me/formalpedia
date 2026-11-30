-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:33:48.519716+00:00
-- url     : https://prove2.me/submissions/3d158b77-0836-4bae-b864-be3c77debb51

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_79.hex_a7.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_sub
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_37.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_sub
import Theorems.hex_49.hex_85.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_sub
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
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
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
theorem _root_.solution {B B' : Matrix (Fin n) (Fin n) C} (hB : B ∈ Acl K) (hB' : B' ∈ Acl K) : B - B' ∈ Acl K := by
  obtain ⟨s, hs⟩ := hB
  obtain ⟨s', hs'⟩ := hB'
  refine ⟨fun k => s k - s' k, ?_⟩
  simpa only [map_sub, Matrix.mul_sub] using hs.sub hs'
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
