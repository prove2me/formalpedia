-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.tauCls_bal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:07:19.213594+00:00
-- url     : https://prove2.me/submissions/609c1293-e485-4611-b653-a168e33f505e

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_LocM_Bdy_toK_cls_eq
import Theorems.hex_e7.hex_b7.Thm_GlobalTheory_LocM_Bdy_toK_mul
import Theorems.hex_83.hex_33.Thm_GlobalTheory_PeriodBalance_coord_balance
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Bdy
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (Dg : DegData R (maximalIdeal R))
namespace GlobalTheory.LocM.Bdy
theorem _root_.solution {O : Type} [Ring O] [StarRing O] [Module O Dg.toPre.X] (ρ : Dg.toPre.OAct O) (x : O) (a b : Dg.toPre.X) :
    tauCls Dg (x • a) b = tauCls Dg a (star x • b) := by
  have n := coord_ne Dg
  have s := coord_spec Dg
  obtain ⟨u, hu⟩ := GlobalTheory.PeriodBalance.coord_balance Dg.toPre ρ x a b (s _) (s _) (s _) (s _) (s _) (s _)
  have h := toK_cls_eq (mul_ne_zero (mul_ne_zero (n _) (n _)) (n _))
    (mul_ne_zero (mul_ne_zero (n _) (n _)) (n _)) ⟨u, (mul_comm _ _).trans hu⟩
  rw [toK_mul (mul_ne_zero (n _) (n _)) (n _), toK_mul (n _) (n _), toK_mul (mul_ne_zero (n _) (n _)) (n _),
    toK_mul (n _) (n _)] at h
  have h' : psiCls Dg (x • a + b) * psiCls Dg a * psiCls Dg (star x • b) =
    psiCls Dg (a + star x • b) * psiCls Dg (x • a) * psiCls Dg b := h
  have E := congrArg Additive.ofMul h'
  apply Additive.ofMul.injective
  simp only [tauCls, ofMul_mul, ofMul_inv] at E ⊢
  rw [← sub_eq_zero] at E ⊢
  refine Eq.trans ?_ E
  abel
end GlobalTheory.LocM.Bdy
