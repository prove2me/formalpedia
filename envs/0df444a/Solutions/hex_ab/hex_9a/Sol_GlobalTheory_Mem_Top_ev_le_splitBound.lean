-- Prove2me | solution 1 for GlobalTheory.Mem.Top.ev_le_splitBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:11:46.076667+00:00
-- url     : https://prove2.me/submissions/de07f257-5b24-4a7d-a6de-563bbcef5c82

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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7c.hex_e0.Thm_GlobalTheory_EX_HostVal_eps_div_le_ez
import Theorems.hex_e7.hex_c1.Thm_GlobalTheory_EX_HostVal_split_tie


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
theorem _root_.solution (n : ℕ) : Ev fun K => n ≤ K.P.H.splitBound := by
  refine ⟨1, one_pos, fun eps C8 he _ _ h8 => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun C _ hC _ =>
    ⟨0, fun _ _ => ⟨0, fun _ _ => ⟨(n : ℝ) ^ (5 * C8 / eps), fun K h1 _ _ h4 hx => ?_⟩⟩⟩⟩⟩
  have hv : HostVal K.s C8 K.P.H := by rw [← hC, ← h1]; exact K.ok.val
  have he' := hv.eps_div_le_ez
  rw [h4] at he'
  have h0 : 0 < C8 := by linarith
  refine le_trans (Nat.le_floor ?_) hv.split_tie
  calc (n : ℝ) = ((n : ℝ) ^ (5 * C8 / eps)) ^ (eps / C8 / 5) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), show 5 * C8 / eps * (eps / C8 / 5) = 1 by field_simp, Real.rpow_one]
    _ ≤ K.s.x ^ (eps / C8 / 5) := Real.rpow_le_rpow (by positivity) hx (by positivity)
    _ ≤ K.s.x ^ (K.s.ez / 5) := Real.rpow_le_rpow_of_exponent_le K.s.one_lt_alt.le (by linarith)
end GlobalTheory.Mem.Top
