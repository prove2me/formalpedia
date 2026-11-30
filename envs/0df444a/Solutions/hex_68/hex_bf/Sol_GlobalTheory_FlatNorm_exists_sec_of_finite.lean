-- Prove2me | solution 1 for GlobalTheory.FlatNorm.exists_sec_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:03:17.273002+00:00
-- url     : https://prove2.me/submissions/653797e5-0c54-419a-a955-f43cd996141e

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SecOnBasicOpenLocalization
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Theorems.hex_50.hex_12.Thm_GlobalTheory_FlatNorm_germAt_smul
import Theorems.hex_af.hex_08.Thm_GlobalTheory_AbLaw_SecOnR_chart_apply
import Theorems.hex_c3.hex_f2.Thm_GlobalTheory_AbLaw_SecOn_chart_apply
import Theorems.hex_29.hex_de.Thm_GlobalTheory_AbLaw_secOn_basicOpen_localization
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FlatNorm
open TopologicalSpace GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} (π : Y ⟶ X)
variable [IsFinite π] [Flat π] [IsLocallyNoetherian X]
variable {Z : Scheme.{0}} {L : LB Z}
namespace GlobalTheory.FlatNorm
theorem _root_.solution (hL : L.IsLB) {W : Z.Opens} (hW : IsAffineOpen W) {F : Set Z} (hF : F.Finite)
    (hd : _root_.IsDiscrete F) (hFW : F ⊆ W) : ∃ t : SecOn L W, ∀ y ∈ F, ∃ i, y ∈ Z.basicOpen (coord t i) := by
  classical
  choose i hi using exists_chart hL
  have key : ∀ y : F, ∃ (a : Γ(Z, W)) (t : SecOn L W), y.1 ∈ Z.basicOpen a ∧
      (∀ y' : F, y'.1 ∈ Z.basicOpen a → y' = y) ∧ IsUnit (germAt (i y) y.1 ⟨hFW y.2, hi y⟩ t) := by
    intro y
    obtain ⟨O, hO, e⟩ := isDiscrete_iff_forall_exists_isOpen.mp hd y.1 y.2
    have hyO : y.1 ∈ O := (e.ge rfl).1
    obtain ⟨a, ha, hya⟩ := hW.exists_basicOpen_le (V := ⟨O, hO⟩ ⊓ L.U (i y)) ⟨y.1, hyO, hi y⟩ (hFW y.2)
    have hU : Z.basicOpen a ≤ L.U (i y) := ha.trans inf_le_right
    obtain ⟨k, t, ht⟩ := (secOn_basicOpen_localization Z L W _ a (Z.basicOpen_le a) hL hW.isCompact
      hW.isQuasiSeparated rfl).2 ((SecOn.chart hL _ hU).symm 1)
    refine ⟨a, t, hya, fun y' hy' => Subtype.ext (e.le ⟨(ha hy').1, y'.2⟩), ?_⟩
    have h₁ := congrArg (SecOn.chart hL _ hU) ht
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, _root_.mul_one, SecOn.chart_apply,
      SecOn.coord_restrict, rs_rs] at h₁
    have h₂ := congrArg (gs (𝟙 Z) y.1 _) h₁
    rw [gs_res _ _ _ hya, gs_pow _ _ _ hya, gs_res _ _ _ hya] at h₂
    exact (congrArg IsUnit h₂).mpr (((isUnit_gs_iff (𝟙 Z) y.1 W (hFW y.2) a).2 hya).pow k)
  choose a t h₁ h₂ h₃ using key
  have := hF.fintype
  refine ⟨∑ y, a y • t y, fun y hy => ⟨i y, ?_⟩⟩
  have hy' : y ∈ W ⊓ L.U (i y) := ⟨hFW hy, hi y⟩
  refine (isUnit_gs_iff (𝟙 Z) y _ hy' _).1 (show IsUnit (germAt (i y) y hy' _) from ?_)
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨y, hy⟩ : F))]
  have u : IsUnit (germAt (i y) y hy' (a ⟨y, hy⟩ • t ⟨y, hy⟩)) := by
    rw [germAt_smul]
    exact ((isUnit_gs_iff (𝟙 Z) y W (hFW hy) _).2 (h₁ ⟨y, hy⟩)).mul (h₃ ⟨y, hy⟩)
  have m : ∑ z ∈ Finset.univ.erase (⟨y, hy⟩ : F), germAt (i y) y hy' (a z • t z) ∈
      IsLocalRing.maximalIdeal _ := Ideal.sum_mem _ fun z hz => by
    rw [germAt_smul]
    refine Ideal.mul_mem_right _ _ fun hu => ?_
    exact (Finset.mem_erase.1 hz).1 (h₂ z ⟨y, hy⟩ ((isUnit_gs_iff (𝟙 Z) y W (hFW hy) _).1 hu)).symm
  by_contra hn
  exact (add_mem_cancel_right m).1 (show _ ∈ IsLocalRing.maximalIdeal _ from hn) u
end GlobalTheory.FlatNorm
