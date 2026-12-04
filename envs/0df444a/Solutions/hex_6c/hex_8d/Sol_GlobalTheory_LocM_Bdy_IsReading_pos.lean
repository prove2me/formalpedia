-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.IsReading.pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:17:27.316079+00:00
-- url     : https://prove2.me/submissions/c2597d66-3c84-4ffa-8c2a-246de6197889

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_e7.hex_b7.Thm_GlobalTheory_LocM_Bdy_toK_mul
import Theorems.hex_09.hex_6c.Thm_GlobalTheory_LocM_Bdy_tauCls_self
import Theorems.hex_49.hex_34.Thm_GlobalTheory_LocM_Bdy_IsReading_cls
import Theorems.hex_c0.hex_7e.Thm_GlobalTheory_LocM_Bdy_mem_range_of_cls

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
variable {Dg}
namespace GlobalTheory.LocM.Bdy
namespace IsReading
theorem _root_.solution {O : Type} [Ring O] [StarRing O] [Module O Dg.toPre.X] {t} (h : IsReading Dg O t) (a : Dg.toPre.X) :
    (t a a : FractionRing R) ∈ (algebraMap R (FractionRing R)).range :=
  mem_range_of_cls (mul_ne_zero (coord_ne Dg a) (coord_ne Dg a)) (by
    rw [h.cls, tauCls_self, toK_mul (coord_ne Dg a) (coord_ne Dg a), sq]; rfl)
end IsReading
end GlobalTheory.LocM.Bdy
