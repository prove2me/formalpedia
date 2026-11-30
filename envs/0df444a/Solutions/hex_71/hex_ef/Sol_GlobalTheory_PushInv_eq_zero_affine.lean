-- Prove2me | solution 1 for GlobalTheory.PushInv.eq_zero_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:15.207976+00:00
-- url     : https://prove2.me/submissions/eacd1967-8506-437b-bfb1-17769646d57f

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Theorems.hex_cc.hex_4e.Thm_GlobalTheory_PushInv_w_snd
import Theorems.hex_c9.hex_51.Thm_GlobalTheory_PushInv_gs_fst
import Theorems.hex_a6.hex_61.Thm_GlobalTheory_PushInv_fromSpec_bij
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.PushInv
open LBGerm
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left)
variable {A L} {V : S.Opens} {θ : ∀ i, Γ(A.left, A.hom ⁻¹ᵁ V ⊓ L.U i)}
namespace GlobalTheory.PushInv
theorem _root_.solution (H : IsBasisOn A L V θ) {W : S.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V) (a : Γ(S, W))
    (h : ∀ (g : A.left) i, A.hom g ∈ W → g ∈ L.U i → gs A.hom g W a * gs (𝟙 _) g _ (θ i) = 0) : a = 0 := by
  let q : Spec (CommRingCat.of Γ(S, W)) ⟶ S := hW.fromSpec
  refine (fromSpec_bij hW).1 (Eq.trans ?_ (map_zero _).symm)
  refine (H Γ(S, W) q (hW.range_fromSpec.le.trans hWV)).2 _ fun z i hi => ?_
  have hz : A.hom ((snd (Over.mk q) A).left z) ∈ W := by
    rw [← Scheme.Hom.comp_apply, w_snd, Scheme.Hom.comp_apply]; exact fromSpec_le hW trivial
  have e := congrArg ((snd (Over.mk q) A).left.stalkMap z).hom (h _ i hz hi)
  rw [map_mul, map_zero, ← gs_stalkMap _ z (A.hom ⁻¹ᵁ V ⊓ L.U i) ⟨hWV hz, hi⟩] at e
  exact (congrArg (· * _) (gs_fst (Over.mk q) W (fromSpec_le hW) a z)).trans e
end GlobalTheory.PushInv
