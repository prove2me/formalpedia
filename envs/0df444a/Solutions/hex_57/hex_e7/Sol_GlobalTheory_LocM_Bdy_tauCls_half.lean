-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.tauCls_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:34.183042+00:00
-- url     : https://prove2.me/submissions/dc5904d5-e6ad-475c-951d-27447754bb25

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_dd.hex_7c.Thm_GlobalTheory_LocM_Bdy_tauCls_symm
import Theorems.hex_7b.hex_61.Thm_GlobalTheory_LocM_Bdy_tauCls_add
import Theorems.hex_09.hex_6c.Thm_GlobalTheory_LocM_Bdy_tauCls_self
import Theorems.hex_80.hex_1e.Thm_GlobalTheory_LocM_Bdy_tauCls_bal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Bdy
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (Dg : DegData R (maximalIdeal R))
namespace GlobalTheory.LocM.Bdy
theorem _root_.solution [IsIntegrallyClosed R] {O : Type} [Ring O] [StarRing O] [Module O Dg.toPre.X] (ρ : Dg.toPre.OAct O)
    {w : O} (hw : w + star w = 1) (a : Dg.toPre.X) : tauCls Dg a (w • a) = psiCls Dg a := by
  refine pow_left_injective (n := 2) two_ne_zero ?_
  show _ ^ 2 = _ ^ 2
  rw [← tauCls_self, sq]
  nth_rewrite 2 [tauCls_symm]
  rw [tauCls_bal Dg ρ, tauCls_symm Dg a, tauCls_symm Dg a, ← tauCls_add, ← add_smul, hw, one_smul]
end GlobalTheory.LocM.Bdy
