-- Prove2me | solution 1 for GlobalTheory.PushInv.eq_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:10.630668+00:00
-- url     : https://prove2.me/submissions/0e459743-e9de-4cd2-95da-29a1844f01d2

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
import Theorems.hex_71.hex_ef.Thm_GlobalTheory_PushInv_eq_zero_affine
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_LBGerm_gs_sub
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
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
theorem _root_.solution (H : IsBasisOn A L V θ) {W : S.Opens} (hWV : W ≤ V) (a a' : Γ(S, W))
    (h : ∀ (g : A.left) i, A.hom g ∈ W → g ∈ L.U i →
      gs A.hom g W a * gs (𝟙 _) g _ (θ i) = gs A.hom g W a' * gs (𝟙 _) g _ (θ i)) : a = a' := by
  refine fn_ext fun x hx => ?_
  obtain ⟨W', hW', hx', hle⟩ := exists_isAffineOpen_mem_and_subset hx
  have hle' : W' ≤ W := hle
  have e : resG S hle' (a - a') = 0 := eq_zero_affine H hW' (hle'.trans hWV) _ fun g i hg hi => by
    rw [gs_res _ g hle' hg, gs_sub _ g W (hle' hg), sub_mul, h g i (hle' hg) hi, sub_self]
  rw [← sub_eq_zero, ← gs_sub _ x W hx, ← gs_res _ x hle' hx']
  exact (congrArg _ e).trans (gs_zero _ x W' hx')
end GlobalTheory.PushInv
