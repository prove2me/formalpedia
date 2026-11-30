-- Prove2me | solution 1 for GlobalTheory.Mem.Top.finite_offSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:56.930134+00:00
-- url     : https://prove2.me/submissions/ed93ae8b-cf8c-41f5-85e2-2623ffdcc6b4

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
namespace GlobalTheory.Mem.Top
theorem _root_.solution (B : Pre) : (offSet B).Finite := by
  have h0 : 30 * B.host.condN ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero B.host.QS_pos.ne' B.host.hyp.1.ne_zero) B.host.hyp.2.1.ne_zero)
  refine (((30 * B.host.condN).divisors.finite_toSet.union (Set.finite_singleton (DC.q0H B.host))).union
    B.host.levelPrimes.finite_toSet).subset ?_
  rintro p (h | ⟨i, rfl⟩ | rfl | rfl | ⟨u, rfl⟩ | rfl | h)
  exacts [.inl (.inl (Nat.mem_divisors.2 ⟨h, h0⟩)), .inr (B.host.g_level i), .inr B.host.pde_level.1, .inr B.host.pde_level.2,
    .inr (B.T_level u), .inl (.inr rfl), .inr h]
end GlobalTheory.Mem.Top
