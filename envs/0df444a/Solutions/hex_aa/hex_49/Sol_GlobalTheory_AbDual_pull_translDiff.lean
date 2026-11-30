-- Prove2me | solution 1 for GlobalTheory.AbDual.pull_translDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:24:59.023127+00:00
-- url     : https://prove2.me/submissions/db16f630-0622-4e5c-a499-cc896b5f187f

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {G : Over S} [GrpObj G] {L : LB G.left} (hL : L.IsLB) (x : T ⟶ G)
    (h : (Out.translDiff G L x).IsLB) (t : Y ⟶ T) (u : Y ⟶ G) :
    CechPic.pull (lift t u).left (cls _ h) =
      CechPic.pull ((t ≫ x) * u).left (cls L hL) - CechPic.pull u.left (cls L hL) := by
  have e : cls _ h = CechPic.pull ((fst T G ≫ x) * snd T G).left (cls L hL) -
      CechPic.pull (snd T G).left (cls L hL) := by
    refine (cls_linComb hL _ _ h).trans ?_
    rw [Fin.sum_univ_two, sub_eq_add_neg]
    exact congrArg₂ (· + ·) (one_zsmul _) (neg_one_zsmul _)
  rw [e, map_sub, ← pull_comp, ← pull_comp, ← Over.comp_left, ← Over.comp_left, MonObj.comp_mul, lift_fst_assoc,
    lift_snd]
end GlobalTheory.AbDual
