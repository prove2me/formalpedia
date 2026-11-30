-- Prove2me | solution 1 for GlobalTheory.GtCoordCompare.exists_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:54:11.567785+00:00
-- url     : https://prove2.me/submissions/bc249a81-7b6e-4f60-a860-ec90a15484cf

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ef.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_CanonicalRigidImages
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_cf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosets
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
import Definitions.hex_af.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatSurjectiveKernel
import Theorems.hex_9c.hex_2b.Thm_GlobalTheory_GtCoordCompare_trF_cancel
import Theorems.hex_f6.hex_41.Thm_GlobalTheory_GtCoordCompare_ext_pull
import Theorems.hex_34.hex_b9.Thm_P2M_GlobalTheory_GtCoordCompare_comp___d03752202b0c
import Theorems.hex_af.hex_14.Thm_GlobalTheory_GtCoordCompare_gm_locU
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_GtCoordCompare_isWt_locU
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_invariant_functions_descend
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CanonicalRigidImages
open GlobalTheory GlobalTheory.GtCoordCompare
variable {S Y : Scheme.{0}} {X : Type} [AddCommGroup X] {G B : Over S} [GrpObj G] [GrpObj B] {q : G ⟶ B}
  {i : splitTorus S X ⟶ G} {L : LB Y} {K : Type} [Fintype K] {ε ε' : K → ℤ}
variable [IsMonHom q] (hi : i ≫ q = toUnit _ ≫ η[B]) (hL : L.IsLB) {φ : K → (B.left ⟶ Y)} {φ' : K → (G.left ⟶ Y)}
  (hφ : ∀ k, φ' k = q.left ≫ φ k) {x : LB.Gen (LB.LinComb L φ' ε')} (hx : x.IsGen) {χ : X} (hw : WtGen i x χ)
include hi hL hφ hx hw
omit hi
namespace GlobalTheory.GtCoordCompare
theorem _root_.solution [IsMonHom i] [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
    (hk : IsPullback i (toUnit _) q η[B]) (hε : ∀ k, ε' k = -ε k) {V : B.left.Opens}
    {a : Γ(G.left, q.left ⁻¹ᵁ V)} (ha : IsWt i _ a χ) :
    ∃ s : LB.Sec (LB.LinComb L (fun k => V.ι ≫ φ k) ε), Img q.left x V s a := by
  have ex : ∀ j, ∃ c : Γ(B.left, V ⊓ LB.wchart L φ j), (q.left.app _).hom c =
      (G.left.presheaf.map (homOfLE (q.left.preimage_mono inf_le_left)).op).hom a *
        ((locU hφ x (inf_le_right : V ⊓ LB.wchart L φ j ≤ _))⁻¹).val := fun j =>
    (invariant_functions_descend S G B _ q i ‹_› ‹_› ‹_› ‹_› ‹_› hk _).2.2 _ fun Z t g h₁ h₂ => by
      have := (ha.res (q.left.preimage_mono (inf_le_left : V ⊓ LB.wchart L φ j ≤ V))).mul
        (isWt_locU hk.w hL hφ hx hw (inf_le_right : V ⊓ LB.wchart L φ j ≤ _)).inv
      rw [this Z t g h₁ h₂, add_neg_cancel, ← chV_val, chV_zero, Units.val_one, _root_.one_mul]
  choose c hc using ex
  have le : ∀ j, LB.wchart L (fun k => V.ι ≫ φ k) j ≤ V.ι ⁻¹ᵁ (V ⊓ LB.wchart L φ j) := fun j y hy =>
    ⟨y.2, Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k⟩
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ V.toScheme) (g : Z ⟶ G.left), r ≫ V.ι = g ≫ q.left → ∀ (z : Z) j,
      r z ∈ LB.wchart L (fun k => V.ι ≫ φ k) j → gs r z _ ((V.ι.appLE _ _ (le j)).hom (c j)) =
        gs g z (q.left ⁻¹ᵁ V) a * ((gm g z (LB.wchart L φ' j) (x.s j))⁻¹).val := fun Z r g e z j hj => by
    have m : g z ∈ q.left ⁻¹ᵁ (V ⊓ LB.wchart L φ j) :=
      (congrArg (fun f => f z ∈ V ⊓ LB.wchart L φ j) e).mp (le j hj)
    rw [gs_appLE _ _ _ _ r z hj, e, ← gs_pull g q.left z _ m, hc, gs_mul g z _ m, gs_res g z _ m, gs_unit g z _ m,
      map_inv, gm_locU _ _ _ g z m]
  have p := isPullback_morphismRestrict q.left V
  have : Flat (q.left ∣_ V) := MorphismProperty.of_isPullback (P := @Flat) p.flip ‹_›
  have : Surjective (q.left ∣_ V) := MorphismProperty.of_isPullback (P := @Surjective) p.flip ‹_›
  refine ⟨⟨fun j => (V.ι.appLE _ _ (le j)).hom (c j), fun j j' => ext_pull (q.left ∣_ V) fun y hy => ?_⟩,
    fun Z r g e z j hj => ?_⟩
  · refine ((gs_res _ y _ hy _).trans (key _ _ _ p.w y j hy.1)).trans (Eq.trans ?_ ((gs_mul _ y _ hy _ _).trans
      (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans
        (congrArg Units.val (gm_linComb L _ ε (q.left ∣_ V) y j j' hy.1 hy.2)))
        ((gs_res _ y _ hy _).trans (key _ _ _ p.w y j' hy.2)))).symm)
    rw [gen_trans hx _ y (mem_congr (comp_φ hφ p.w) hy.1) (mem_congr (comp_φ hφ p.w) hy.2), mul_inv,
      ← eq_inv_of_mul_eq_one_left (trF_cancel (comp_φ hφ p.w) hε y j j'), Units.val_mul, mul_left_comm]
    rfl
  · refine Eq.trans ?_ (congrArg (· * _) (key Z r g e z j hj)).symm
    rw [_root_.mul_assoc, Units.inv_mul, _root_.mul_one]
end GlobalTheory.GtCoordCompare
