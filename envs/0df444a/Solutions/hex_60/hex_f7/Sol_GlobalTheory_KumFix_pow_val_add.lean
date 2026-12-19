-- Prove2me | solution 1 for GlobalTheory.KumFix.pow_val_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:59:48.598599+00:00
-- url     : https://prove2.me/submissions/f157abce-392a-4cc1-9b43-00c700f9f61d

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerElementFixedFieldClosedSubgroup
import Theorems.hex_ee.hex_46.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_add
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_d1.hex_a3.Thm_GlobalTheory_Adelic_LinSys_val_add
import Theorems.hex_65.hex_80.Thm_GlobalTheory_AnalyticHom_val_add
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_45.hex_72.Thm_GlobalTheory_ZH_RatModel_val_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
open GlobalTheory GlobalTheory.KumFix
namespace GlobalTheory.KumFix
theorem _root_.solution {Ω : Type} [Field Ω] {n : ℕ} [NeZero n] {ζ : Ω} (h : ζ ^ n = 1) (a b : ZMod n) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) n, pow_add, pow_mul, h, one_pow, mul_one]
end GlobalTheory.KumFix
