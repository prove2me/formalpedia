-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.P_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:12:23.878206+00:00
-- url     : https://prove2.me/submissions/992584b6-7fd5-425e-ae2c-9e1f07a6cf16

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_b9.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_const
import Theorems.hex_e8.hex_36.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_mul
import Theorems.hex_32.hex_9a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_unique
import Theorems.hex_5e.hex_22.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_IntM_mul
import Theorems.hex_43.hex_71.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_hPT
import Theorems.hex_2c.hex_52.Thm_P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___comm_ce99f753a6bd
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_fc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_unique
import Theorems.hex_2a.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_unique
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul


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
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
theorem _root_.solution (x : O) : K.P * K.ρ x = K.ρ x * K.P := by
  have e : (fun k => K.ρ (K.ε ^ V.l ^ k) * K.ρ x) = fun k => K.ρ x * K.ρ (K.ε ^ V.l ^ k) :=
    funext fun k => ρ_comm K _ _
  have h1 : MT V (fun k => K.ρ (K.ε ^ V.l ^ k) * K.ρ x) (K.P * K.ρ x) := (hPT K).mul (MT.const _)
  rw [e] at h1
  exact h1.unique ((MT.const (K.ρ x)).mul (hPT K))
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
