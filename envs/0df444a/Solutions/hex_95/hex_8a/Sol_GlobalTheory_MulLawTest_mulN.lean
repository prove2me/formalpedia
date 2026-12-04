-- Prove2me | solution 1 for GlobalTheory.MulLawTest.mulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:44:20.769799+00:00
-- url     : https://prove2.me/submissions/d8a47e53-f4aa-4480-ad0a-9be0fb2aa721

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsOfH0EqOneClosedFields
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
import Theorems.hex_3d.hex_46.Thm_GlobalTheory_AbLaw_CubeAssembly_cube_and_sections
import Theorems.hex_f1.hex_c5.Thm_GlobalTheory_AbLaw_FromCube_mulA_props
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_95.hex_55.Thm_GlobalTheory_abMulN_holds
import Theorems.hex_63.hex_b4.Thm_GlobalTheory_laws_without_cohomology
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MulLawTest
namespace GlobalTheory.MulLawTest
theorem _root_.solution : MulNSt := by
  intro S _ P n hn
  obtain ⟨h1, h2, h3, h4⟩ :=
    GlobalTheory.AbLaw.FromCube.mulA_props GlobalTheory.AbLaw.CubeAssembly.cube_and_sections.1 S P n hn
  refine ⟨h1, h2, h3, h4, fun k _ _ t hk => ?_⟩
  obtain ⟨P', g, hg, hd, hm, -⟩ := GlobalTheory.laws_without_cohomology.2.2.1 S _ t P
  have hc := GlobalTheory.abMulN_holds k P'.A P'.g n P'.isAb P'.smoothDim hk
  rw [← hd, ← hc]
  let T : Over (Spec (CommRingCat.of k)) := 𝟙_ _
  have ht : T.hom ≫ t = t := Category.id_comp t
  let φ : (T ⟶ P'.A) →* (Over.mk (T.hom ≫ t) ⟶ P.A) := MonoidHom.mk' (toBase hg.w) (hm T)
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y e
      have e' : x.left ≫ g = y.left ≫ g := congrArg CommaMorphism.left e
      ext1
      exact hg.hom_ext e' (by rw [Over.w x, Over.w y])
    · intro y
      refine ⟨Over.homMk (hg.lift y.left T.hom (Over.w y)) (hg.lift_snd _ _ _), ?_⟩
      ext1
      exact hg.lift_fst _ _ _
  have : Nat.card {x : T ⟶ P'.A // x ^ n = 1} =
      Nat.card {x : Over.mk (T.hom ≫ t) ⟶ P.A // x ^ n = 1} :=
    Nat.card_congr ((MulEquiv.ofBijective φ hφ).toEquiv.subtypeEquiv fun x => by
      change _ ↔ φ x ^ n = 1
      rw [← map_pow, map_eq_one_iff φ hφ.1])
  rw [ht] at this
  exact this.symm
end GlobalTheory.MulLawTest
