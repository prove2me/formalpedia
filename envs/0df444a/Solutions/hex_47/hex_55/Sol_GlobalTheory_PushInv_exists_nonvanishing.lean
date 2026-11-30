-- Prove2me | solution 1 for GlobalTheory.PushInv.exists_nonvanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:57:12.813012+00:00
-- url     : https://prove2.me/submissions/d9fb8192-cbb7-4094-9200-d47b5a180f9b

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
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_isReduced_scheme_of_smooth_of_isIntegrallyClosed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.PushInv
open LBGerm
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left)
variable {A L} {V : S.Opens} {θ : ∀ i, Γ(A.left, A.hom ⁻¹ᵁ V ⊓ L.U i)}
namespace GlobalTheory.PushInv
theorem _root_.solution [Smooth A.hom] (H : IsBasisOn A L V θ) (y : S) (hy : y ∈ V) :
    ∃ (g : A.left) (i : L.ι), A.hom g = y ∧ g ∈ A.left.basicOpen (θ i) := by
  by_contra hn
  let q : Spec (CommRingCat.of (S.residueField y)) ⟶ S := S.fromSpecResidueField y
  let T : Over S := Over.mk q
  have hq : Set.range q = {y} := S.range_fromSpecResidueField y
  haveI : Smooth (fst T A).left := inferInstanceAs (Smooth (pullback.fst T.hom A.hom))
  haveI : IsReduced (T ⊗ A).left :=
    isReduced_scheme_of_smooth_of_isIntegrallyClosed (S.residueField y) (fst T A).left
  have hz : ∀ z, A.hom ((snd T A).left z) = y := fun z => by
    rw [← Scheme.Hom.comp_apply, w_snd, Scheme.Hom.comp_apply]
    exact hq.le ⟨_, rfl⟩
  have h0 : ∀ i, ((snd T A).left.app _).hom (θ i) = 0 := fun i => by
    refine eq_zero_of_basicOpen_eq_bot _ (le_bot_iff.1 fun z h => hn ⟨(snd T A).left z, i, hz z, ?_⟩)
    rw [← Scheme.preimage_basicOpen] at h
    exact h
  have h1 := (H (S.residueField y) q (by rw [hq]; rintro _ rfl; exact hy)).2 1 fun z i hi => by
    have hm : (snd T A).left z ∈ A.hom ⁻¹ᵁ V ⊓ L.U i := ⟨by show A.hom _ ∈ V; rw [hz]; exact hy, hi⟩
    have : gs (snd T A).left z _ (θ i) = 0 := by rw [gs_eq _ z _ hm, h0, map_zero]
    exact (congrArg (_ * ·) this).trans (mul_zero _)
  exact one_ne_zero ((Scheme.ΓSpecIso (CommRingCat.of (S.residueField y))).commRingCatIsoToRingEquiv.symm.injective
    ((map_one _).trans (h1.trans (map_zero _).symm)))
end GlobalTheory.PushInv
