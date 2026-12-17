-- Prove2me | solution 1 for GlobalTheory.ProjNormal.exists_relAmple_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:40.421263+00:00
-- url     : https://prove2.me/submissions/6e411e61-545d-43e1-8592-1a170dab2a00

import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleSectionNonzeroLocusEqAffineOpenAStatement
import Definitions.hex_62.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfAffineNonzeroLocusAbelianSchemeNoetherStatement
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_82.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelAmpleOfAffineOpenMeetsFibres
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_a9.hex_29.Thm_GlobalTheory_T_exists_section_nonzeroLocus_eq_affineOpen
import Theorems.hex_c1.hex_1f.Thm_GlobalTheory_T_relAmple_of_affine_nonzeroLocus_abelianScheme_noetherian
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ProjNormal
namespace GlobalTheory.ProjNormal
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ V : A.left.Opens, IsAffineOpen V → (∀ s : Sp R, ∃ x ∈ V, A.hom x = s) → ∃ L : LB A.left, L.IsLB ∧ Out.RelAmple A L := by
  intro R _ _ _ _ A _ hA V hV hV'
  obtain ⟨M, hM, s, hs⟩ := GlobalTheory.T.exists_section_nonzeroLocus_eq_affineOpen R A hA V hV hV'
  exact ⟨M, hM, GlobalTheory.T.relAmple_of_affine_nonzeroLocus_abelianScheme_noetherian R A hA M hM s (hs ▸ hV) (hs ▸ hV')⟩
end GlobalTheory.ProjNormal
