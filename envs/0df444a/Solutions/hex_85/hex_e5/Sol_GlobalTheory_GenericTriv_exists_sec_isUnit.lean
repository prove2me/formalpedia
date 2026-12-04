-- Prove2me | solution 1 for GlobalTheory.GenericTriv.exists_sec_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:46:00.711711+00:00
-- url     : https://prove2.me/submissions/3be86ca6-4977-4e77-9829-2d731cd6fe25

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
import Theorems.hex_b4.hex_06.Thm_GlobalTheory_GenericTriv_isUnit_cst
import Theorems.hex_36.hex_32.Thm_GlobalTheory_GenericTriv_cst_zero
import Theorems.hex_8e.hex_3a.Thm_GlobalTheory_GenericTriv_exists_ratio
import Theorems.hex_3e.hex_5e.Thm_GlobalTheory_FlatSec_exists_comb_of_flat
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_7c.hex_b5.Thm_GlobalTheory_SecSpread_isUnit_cst
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
theorem _root_.solution {R k : Type} [CommRing R] [Field k] (j : R →+* k) (hj : j.Flat) [CompactSpace X]
    [QuasiSeparatedSpace X] (f : X ⟶ Sp R) (π : Y ⟶ X) (f' : Y ⟶ Sp k) (H : IsPullback π f' f (spMap j))
    [Nonempty Y] (hs : Function.Surjective f'.appTop.hom) {N : LB X} (hN : N.IsLB) (t : (N.pull π).Gen)
    (ht : t.IsGen) : ∃ σ : N.Sec, ∀ y i, π y ∈ N.U i → IsUnit (gs π y (N.U i) (σ.f i)) := by
  obtain ⟨n, c, u, hu⟩ := FlatSec.exists_comb_of_flat R k j hj X f Y π f' H N hN (genSec t ht)
  choose d hd using fun a => exists_ratio hN (u a) π t ht
  have hd' : ∀ a, ∃ κ : k, ∀ y i, π y ∈ N.U i → gs π y (N.U i) ((u a).f i) =
      cst f' y κ * (gm (𝟙 Y) y ((N.pull π).U fun _ => i) (t.s fun _ => i)).val := fun a => by
    obtain ⟨κ, hκ⟩ := hs (d a)
    obtain ⟨κ, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2 κ
    refine ⟨κ, fun y i hi => ?_⟩
    have := hd a Y (𝟙 Y) y i hi
    rw [← hκ] at this
    exact this.trans (congrArg (· * _) (gs_pull (𝟙 Y) f' y ⊤ trivial _))
  choose κ hκ using hd'
  obtain ⟨a, ha⟩ : ∃ a, κ a ≠ 0 := by
    by_contra! h0
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨i, hi⟩ := exists_chart hN (π y)
    have := hu y i hi
    rw [Finset.sum_eq_zero fun a _ => by rw [hκ a y i hi, h0 a, cst_zero, zero_mul, mul_zero]] at this
    exact Units.ne_zero _ ((gs_unit (𝟙 Y) y _ (mem_pull.2 hi) (t.s fun _ => i)).symm.trans this)
  exact ⟨u a, fun y i hi => by rw [hκ a y i hi]; exact (isUnit_cst f' y ha.isUnit).mul (Units.isUnit _)⟩
end GlobalTheory.GenericTriv
