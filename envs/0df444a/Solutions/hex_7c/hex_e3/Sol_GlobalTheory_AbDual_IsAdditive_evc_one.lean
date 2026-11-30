-- Prove2me | solution 1 for GlobalTheory.AbDual.IsAdditive.evc_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:31:33.899145+00:00
-- url     : https://prove2.me/submissions/e1c18931-d481-4fc6-8d2d-238d666aca4f

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_0c.hex_83.Thm_GlobalTheory_AbDual_isAdditive_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S : Scheme.{0}} {A B T Y Z : Over S}
variable [GrpObj A] [GrpObj B]
namespace GlobalTheory.AbDual
namespace IsAdditive
theorem _root_.solution {M : LB (A ⊗ T).left} (hM : M.IsLB) (h : IsAdditive M) (t : Y ⟶ T) :
    evc hM (1 : Y ⟶ A) t = 0 := by
  have e := (isAdditive_iff hM).1 h Y 1 1 t
  rw [_root_.mul_one] at e
  exact left_eq_add.1 e
end IsAdditive
end GlobalTheory.AbDual
