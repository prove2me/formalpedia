-- Prove2me | solution 1 for GlobalTheory.AbDual.pull_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:47:52.916244+00:00
-- url     : https://prove2.me/submissions/6afb5bb3-353e-4831-929a-7a1b8aa1f044

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_08.hex_59.Thm_GlobalTheory_AbDual_pull_eq_zero_of_mem
import Theorems.hex_aa.hex_49.Thm_GlobalTheory_AbDual_pull_translDiff
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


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
theorem _root_.solution {G : Over S} [GrpObj G] {L : LB G.left} (hL : L.IsLB) {x : T ⟶ G} {V : T.left.Opens}
    (hc : Triv ((Out.translDiff G L x).pull ((fst T G).left ⁻¹ᵁ V).ι)) (t : Y ⟶ T) (ht : ∀ z, t.left z ∈ V)
    (u : Y ⟶ G) : CechPic.pull ((t ≫ x) * u).left (cls L hL) = CechPic.pull u.left (cls L hL) := by
  have hD : (Out.translDiff G L x).IsLB := LB.isLB_linComb hL _ _
  have z : CechPic.pull ((fst T G).left ⁻¹ᵁ V).ι (cls _ hD) = 0 := (cls_eq_zero_iff (pull_isLB hD _)).2 hc
  have e : (lift t u).left ≫ (fst T G).left = t.left := by rw [← Over.comp_left, lift_fst]
  rw [← sub_eq_zero, ← pull_translDiff hL x hD]
  exact pull_eq_zero_of_mem _ _ (fun z ↦ (congrArg (fun q ↦ q z ∈ V) e).mpr (ht z)) z
end GlobalTheory.AbDual
