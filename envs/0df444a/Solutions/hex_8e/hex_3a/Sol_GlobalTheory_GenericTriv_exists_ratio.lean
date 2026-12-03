-- Prove2me | solution 1 for GlobalTheory.GenericTriv.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:50:40.418054+00:00
-- url     : https://prove2.me/submissions/57b0a551-35f8-4359-9080-6fab91a8078f

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.GenericTriv
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.GenericTriv
theorem _root_.solution {N : LB X} (hN : N.IsLB) (σ : N.Sec) (π : Y ⟶ X) (t : (N.pull π).Gen) (ht : t.IsGen) :
    ∃ c : Γ(Y, ⊤), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i : N.ι), π (r z) ∈ N.U i →
      gs (r ≫ π) z (N.U i) (σ.f i) = gs r z ⊤ c * (gm r z ((N.pull π).U fun _ => i) (t.s fun _ => i)).val := by
  let W : N.ι → Y.Opens := fun i => (N.pull π).U fun _ => i
  have hW : ∀ i, W i ≤ π ⁻¹ᵁ N.U i := fun i y hy => mem_pull.1 hy
  let u : ∀ i, Γ(Y, W i) := fun i => (π.appLE (N.U i) (W i) (hW i)).hom (σ.f i) * ((t.s fun _ => i)⁻¹).val
  have hu : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i : N.ι), r z ∈ W i →
      gs r z (W i) (u i) = gs (r ≫ π) z (N.U i) (σ.f i) * ((gm r z (W i) (t.s fun _ => i))⁻¹).val := by
    intro Z r z i hz
    rw [gs_mul r z _ hz, gs_appLE π _ _ _ r z hz, gs_unit r z _ hz, map_inv]
  obtain ⟨c, hc⟩ := Out.TLinPf.glue W (eq_top_iff.2 fun y _ => by
      obtain ⟨i, hi⟩ := exists_chart hN (π y)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, mem_pull.2 hi⟩) u (fun i j => fn_ext fun y hy => by
    have hm : (𝟙 Y ≫ π) y ∈ N.U i ⊓ N.U j := ⟨hW i hy.1, hW j hy.2⟩
    have e := congrArg (gs (𝟙 Y ≫ π) y _) (σ.compat i j)
    rw [gs_res _ y _ hm, gs_mul _ y _ hm, gs_res _ y _ hm, gs_unit _ y _ hm] at e
    have e' := gen_trans ht (𝟙 Y) y (j := fun _ => i) (j' := fun _ => j) hy.1 hy.2
    rw [trF, Fintype.prod_unique, zpow_one] at e'
    rw [gs_res _ y _ hy, gs_res _ y _ hy, hu _ _ y i hy.1, hu _ _ y j hy.2, e]
    refine Eq.trans (congrArg (fun q => _ * (q⁻¹).val) e') ?_
    rw [mul_inv, Units.val_mul, _root_.mul_mul_mul_comm, Units.mul_inv, _root_.one_mul]
    rfl)
  refine ⟨c, fun Z r z i hi => ?_⟩
  have hz : r z ∈ W i := mem_pull.2 hi
  rw [← gs_res r z (le_top : W i ≤ ⊤) hz, hc, hu Z r z i hz, _root_.mul_assoc, Units.inv_mul, _root_.mul_one]
end GlobalTheory.GenericTriv
