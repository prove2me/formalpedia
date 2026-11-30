-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.int_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:14:45.963962+00:00
-- url     : https://prove2.me/submissions/3af233cd-2032-44b9-9492-86f9cc8f4856

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_e8.hex_36.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_mul
import Theorems.hex_54.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_IntM_of_MT
import Theorems.hex_5e.hex_22.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_IntM_mul
import Theorems.hex_d6.hex_a4.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_P_int
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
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
theorem _root_.solution {B : Matrix (Fin n) (Fin n) C} (hB : B ∈ Acl K) : IntM V B := by
  obtain ⟨s, hs⟩ := hB
  exact IntM.of_MT hs (fun k => IntM.mul (P_int K) (fun i j => K.ρ_int _ i j))
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
