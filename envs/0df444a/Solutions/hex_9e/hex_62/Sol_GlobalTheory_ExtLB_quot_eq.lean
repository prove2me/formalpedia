-- Prove2me | solution 1 for GlobalTheory.ExtLB.quot_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:02.78879+00:00
-- url     : https://prove2.me/submissions/6ba9c368-22b8-4d08-8db7-d05742ba1ff3

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Theorems.hex_87.hex_81.Thm_GlobalTheory_ExtLB_toSt_bijective
import Theorems.hex_4d.hex_1a.Thm_GlobalTheory_ExtLB_gs_sv
import Theorems.hex_f6.hex_51.Thm_GlobalTheory_ExtLB_gm_gv
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ExtLB
open IsLocalRing
variable {X : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
variable {L : LB X}
namespace GlobalTheory.ExtLB
theorem _root_.solution (hL : L.IsLB) {C : Type} [CommRing C] [IsLocalRing C] (g : A →+* C) (g' : B →+* C)
    {x : Sp A ⟶ X} {χ : Sp B ⟶ X} (hc : spMap g ≫ x = spMap g' ≫ χ) (e : LB.Gen (L.pull x)) (he : e.IsGen)
    (e' : LB.Gen (L.pull χ))
    (hv : ∀ z J, Good L z J → val (L := L) (φ := fun _ : PUnit => x) (ε := fun _ => 1) e (spMap g) z J =
      val (L := L) (φ := fun _ : PUnit => χ) (ε := fun _ => 1) e' (spMap g') z J)
    {i i' : L.ι} (h : ⊤ ≤ x ⁻¹ᵁ L.U i) (h' : ⊤ ≤ χ ⁻¹ᵁ L.U i') {d : ℕ} (s : H0 L d) :
    g (sv s x h * ((gv e h)⁻¹ ^ d).val) = g' (sv s χ h' * ((gv e' h')⁻¹ ^ d).val) := by
  have m : (spMap g ≫ x) (cp C) ∈ L.U i := h (Set.mem_univ _)
  have m' : (spMap g ≫ x) (cp C) ∈ L.U i' := by rw [hc]; exact h' (Set.mem_univ _)
  obtain ⟨J, hJ, hJi⟩ := exists_good L hL (cp C) (fun _ : PUnit => spMap g ≫ x) (fun _ => i') (fun _ _ _ => rfl)
    (fun _ => m')
  have v := hv _ J hJ
  rw [val_of (L := L) (φ := fun _ : PUnit => x) e _ _ J (fun _ => i') (fun _ => hJi PUnit.unit),
    val_of (L := L) (φ := fun _ : PUnit => χ) e' _ _ J (fun _ => i') (fun _ => hc ▸ hJi PUnit.unit),
    gen_trans (L := L) (φ := fun _ : PUnit => x) he (spMap g) (cp C) (j := fun _ => i') (j' := fun _ => i)
      (Set.mem_iInter.2 fun _ => m') (Set.mem_iInter.2 fun _ => m), trF, Fintype.prod_unique, zpow_one] at v
  have v' := congrArg Units.val v
  rw [Units.val_mul, gm_gv g e h, gm_gv g' e' h'] at v'
  have w := sec_trans s (spMap g ≫ x) (cp C) (j := fun _ => i') (j' := fun _ => i)
      (Set.mem_iInter.2 fun _ => m') (Set.mem_iInter.2 fun _ => m)
  rw [trF, Fintype.prod_unique, zpow_natCast, Category.comp_id, gs_sv s g x h, Units.val_pow_eq_pow_val] at w
  have w' := gs_sv s g' χ h' (cp C)
  rw [← hc, w] at w'
  apply toSt_bijective.1
  have u : toSt (cp C) (g (gv e h).val) * toSt (cp C) (g (gv e h)⁻¹.val) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have u' : toSt (cp C) (g' (gv e' h').val) * toSt (cp C) (g' (gv e' h')⁻¹.val) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  simp only [map_mul, map_pow, Units.val_pow_eq_pow_val]
  rw [← w', mul_comm (_ ^ d), _root_.mul_assoc, ← mul_pow]
  congr 2
  rw [← v'] at u'
  linear_combination (-toSt (cp C) (g (gv e h)⁻¹.val)) * u' + ((gm (spMap g ≫ x) (cp C) _ (L.g i' i)).val *
    toSt (cp C) (g' (gv e' h')⁻¹.val)) * u
end GlobalTheory.ExtLB
