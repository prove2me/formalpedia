-- Prove2me | solution 1 for GlobalTheory.ConstGrp.isAdd_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:38.932696+00:00
-- url     : https://prove2.me/submissions/45d7cddf-8aa5-4079-a103-be86ad89a496

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Theorems.hex_4e.hex_13.Thm_GlobalTheory_ConstGrp_push_injective
import Theorems.hex_2e.hex_5c.Thm_GlobalTheory_ConstGrp_cubV_push
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_d8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_idx_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ConstGrp
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {D : DegPre R} {D₀ : DegPre R₀}
  {f : Sp R ⟶ Sp R₀} {φ : D.P.A.left ⟶ D₀.P.A.left} (gp : IsGrpPullback D.P.A D₀.P.A f φ)
  (w : LB.Iso D.P.L (D₀.P.L.pull φ)) (e : D₀.X → D.X) {T : Over (Sp R)} {F : Type} [Field F]
  [Algebra (FractionRing R₀) F] (ρ : Over.mk (T.hom ≫ f) ⟶ TF (R := R₀) F)
variable {gp w e ρ}
namespace GlobalTheory.ConstGrp
theorem _root_.solution (hG : GlobalFnsSt) (hw : PGen w)
    (hc : ∀ x, pushHom gp T (cP D T (e x)) = ρ ≫ cP D₀ _ x) (he : Function.Surjective e)
    {g g' g'' : GtPt D T} {g₀ g₀' g₀'' : GtPtF D₀ F} (r : Rel gp w e ρ g g₀) (r' : Rel gp w e ρ g' g₀')
    (r'' : Rel gp w e ρ g'' g₀'') (h₀ : g₀.IsAdd g₀' g₀'') : g.IsAdd g' g'' := by
  have hb : g''.b = g.b * g'.b := push_injective gp T (by
    rw [map_mul, r.1, r'.1, r''.1, h₀.1]; exact MonObj.comp_mul _ _ _)
  refine ⟨hb, fun χ => corr_of_val D.P.isLB fun z J' hJ' => ?_⟩
  obtain ⟨x, rfl⟩ := he χ
  obtain ⟨J, hJ⟩ := TLinPf.idx_exists D₀.P.L D₀.P.isLB z
  have a := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl (val_cub D₀.cub ρ hJ _ _ _))).symm.trans
    ((val_corr hJ (h₀.2 x) ρ.left).trans (val_mul hJ _ _ _))
  have c := cubV_push gp hG D.P.isAb D₀.cub D.cub hw (cP D T (e x)) g.b g'.b hJ hJ' _ (fun _ => rfl)
  rw [hc, r.1, r'.1] at c
  have b := r.2 x z J J' hJ hJ' _ (fun _ => rfl)
  have b' := r'.2 x z J J' hJ hJ' _ (fun _ => rfl)
  have b'' := r''.2 x z J J' hJ hJ' _ (fun _ => rfl)
  have a' := (congrArg₂ (· * ·) b'' c).symm.trans (a.trans (congrArg₂ (· * ·) b b'))
  have v := val_cub D.cub (𝟙 T) hJ' (cP D T (e x)) g.b g'.b
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at v
  refine ((val_mul hJ' _ _ _).trans (congrArg₂ (· * ·) rfl v)).trans (Eq.trans ?_ (val_mul hJ' _ _ _).symm)
  generalize val (g''.s (e x)) (𝟙 _) z J' = s'' at a' ⊢
  rw [hb, ← _root_.mul_assoc (cP D T (e x))] at a'
  apply Additive.ofMul.injective
  have a'' := congrArg Additive.ofMul a'
  simp only [ofMul_mul, ofMul_inv] at a'' ⊢
  linear_combination (norm := abel) a''
end GlobalTheory.ConstGrp
