-- Prove2me | solution 2 for UpperTheory.V.Af.BA.Cx.smul_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:51.420613+00:00
-- url     : https://prove2.me/submissions/b2b12c95-6105-4918-80a0-b23875039a91

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Theorems.hex_bd.hex_27.Thm_Formalism_L2_Col_DecoSet_smul_val
import Theorems.hex_0b.hex_66.Thm_UpperTheory_V_KH_Chain_smul_val
import Theorems.hex_3b.hex_60.Thm_UpperTheory_V_KT_Cell_smul_val
import Theorems.hex_37.hex_11.Thm_UpperTheory_V_KT_Simp_smul_val
import Theorems.hex_b4.hex_82.Thm_UpperTheory_V_KT_Sx_smul_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.BA
open UpperTheory.V.Af.CohB
open UpperTheory.V.Af.BA.Cx
variable {Γ I : Type} [Group Γ] [MulAction Γ I] (K : Cx Γ I)
theorem solution {p : ℕ} (g : Γ) (t : K.Tup p) (j : Fin (p + 1)) : (g • t).1 j = g • t.1 j := by 
  rfl
