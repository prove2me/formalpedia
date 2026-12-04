-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.tauCls_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:29:18.232749+00:00
-- url     : https://prove2.me/submissions/e7f74a14-d603-4926-9bbc-2f0663a96fee

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_LocM_Bdy_coord_rel
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_LocM_Bdy_toK_cls_eq
import Theorems.hex_e7.hex_b7.Thm_GlobalTheory_LocM_Bdy_toK_mul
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
theorem _root_.solution (a a' b : Dg.toPre.X) : tauCls Dg (a + a') b = tauCls Dg a b * tauCls Dg a' b := by
  have n := coord_ne Dg
  have h := toK_cls_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero (n _) (n _)) (n _)) (n _))
    (mul_ne_zero (mul_ne_zero (n _) (n _)) (n _)) ((coord_rel Dg _ (coord_spec Dg)).1 a a' b)
  rw [toK_mul (mul_ne_zero (mul_ne_zero (n _) (n _)) (n _)) (n _), toK_mul (mul_ne_zero (n _) (n _)) (n _),
    toK_mul (n _) (n _), toK_mul (mul_ne_zero (n _) (n _)) (n _), toK_mul (n _) (n _)] at h
  have h' : psiCls Dg (a + a' + b) * psiCls Dg a * psiCls Dg a' * psiCls Dg b =
    psiCls Dg (a + b) * psiCls Dg (a' + b) * psiCls Dg (a + a') := h
  have E := congrArg Additive.ofMul h'
  apply Additive.ofMul.injective
  simp only [tauCls, ofMul_mul, ofMul_inv] at E ⊢
  rw [← sub_eq_zero] at E ⊢
  refine Eq.trans ?_ E
  abel
end GlobalTheory.LocM.Bdy
