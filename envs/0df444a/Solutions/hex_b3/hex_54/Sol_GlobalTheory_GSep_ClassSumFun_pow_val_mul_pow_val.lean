-- Prove2me | solution 1 for GlobalTheory.GSep.ClassSumFun.pow_val_mul_pow_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:22:52.140974+00:00
-- url     : https://prove2.me/submissions/84bd7f9d-caf8-4a7d-b472-23ac0ea9b270

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZeroStatement
import Definitions.hex_41.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTranslateEqTwistedSumsStatement
import Definitions.hex_1f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLabelsSurjectiveHomLatticeModLevelStatement
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_f2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassSumFunctionsThetaMembers
import Theorems.hex_d1.hex_a3.Thm_GlobalTheory_Adelic_LinSys_val_add
import Theorems.hex_65.hex_80.Thm_GlobalTheory_AnalyticHom_val_add
import Theorems.hex_1a.hex_7d.Thm_GlobalTheory_FlagMod_FlagCover_val_add
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_45.hex_72.Thm_GlobalTheory_ZH_RatModel_val_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.ClassSumFun
namespace GlobalTheory.GSep.ClassSumFun
theorem _root_.solution {M : Type} [Monoid M] {m : ℕ} [NeZero m] {q : M} (hq : q ^ m = 1) (x y : ZMod m) :
    q ^ x.val * q ^ y.val = q ^ (x + y).val := by
  rw [← pow_add, ZMod.val_add]
  conv_lhs => rw [← Nat.div_add_mod (x.val + y.val) m, pow_add, pow_mul, hq, one_pow, _root_.one_mul]
end GlobalTheory.GSep.ClassSumFun
