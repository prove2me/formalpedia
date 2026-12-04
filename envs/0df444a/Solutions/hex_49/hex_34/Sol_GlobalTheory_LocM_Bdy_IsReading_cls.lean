-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.IsReading.cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:40:52.798281+00:00
-- url     : https://prove2.me/submissions/2f4bf055-277c-429c-a084-8317668f5f30

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_68.hex_8b.Thm_GlobalTheory_LocM_Bdy_cls_eq_iff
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
variable {Dg}
namespace GlobalTheory.LocM.Bdy
namespace IsReading
theorem _root_.solution {O : Type} [Ring O] [StarRing O] [Module O Dg.toPre.X] {t} (h : IsReading Dg O t) (a b : Dg.toPre.X) :
    (t a b : Cls R) = tauCls Dg a b := by
  obtain ⟨u, hu⟩ := h.coord a b _ _ _ (coord_spec Dg _) (coord_spec Dg _) (coord_spec Dg _)
  rw [tauCls, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  refine (cls_eq_iff (x := t a b * toK _ (coord_ne Dg b) * toK _ (coord_ne Dg a)) (y := toK _ (coord_ne Dg (a + b)))).2 ⟨u, Eq.trans ?_ hu⟩
  simp only [map_mul, Units.val_mul, toK, Units.val_mk0]
  ring
end IsReading
end GlobalTheory.LocM.Bdy
