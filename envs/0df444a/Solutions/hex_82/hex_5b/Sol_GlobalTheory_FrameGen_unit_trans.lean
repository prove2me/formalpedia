-- Prove2me | solution 1 for GlobalTheory.FrameGen.unit_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:33:04.493313+00:00
-- url     : https://prove2.me/submissions/8cbd49c4-a04d-459f-adc8-a23ca6d7a16e

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_f9.hex_2f.Thm_GlobalTheory_FrameGen_rel_of_lin
import Theorems.hex_6f.hex_e9.Thm_GlobalTheory_FrameGen_exists_lift
import Theorems.hex_c7.hex_84.Thm_GlobalTheory_FrameGen_gm_lift
import Theorems.hex_14.hex_64.Thm_GlobalTheory_FrameGen_det_trans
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}
namespace GlobalTheory.FrameGen
theorem _root_.solution (hL : L.IsLB) (Am : AmpFrames G L N) {Y : Scheme.{0}} {x : Y ⟶ Z}
    {θ : LB.Sec (LPow G L ((1 : ℕ) : ℤ) (Over.mk x))} {f : Fin Am.n → LB.Sec (LPow G L (N : ℤ) (Over.mk x))}
    (hθ : BasisAlong G L 1 (𝟙 _) (fun _ : Fin 1 => θ)) (hf : BasisAlong G L N (𝟙 _) f) {i j : Am.A.ι}
    (hi : ∀ t, x t ∈ Am.A.U i) (hj : ∀ t, x t ∈ Am.A.U j)
    {xi : Over.mk x ⟶ Over.mk (Am.A.U i).ι} {xj : Over.mk x ⟶ Over.mk (Am.A.U j).ι}
    {C C' : GL (Fin 1) Γ(Y, ⊤)} {M M' : GL (Fin Am.n) Γ(Y, ⊤)}
    (hC : Rel G L 1 xi (fun _ : Fin 1 => Am.th i) (𝟙 _) (fun _ : Fin 1 => θ) C.val)
    (hC' : Rel G L 1 xj (fun _ : Fin 1 => Am.th j) (𝟙 _) (fun _ : Fin 1 => θ) C'.val)
    (hM : Rel G L N xi (Am.b i) (𝟙 _) f M.val) (hM' : Rel G L N xj (Am.b j) (𝟙 _) f M'.val)
    {Y' : Scheme.{0}} (r : Y' ⟶ Y) (z : Y') :
    gm r z ⊤ (Matrix.GeneralLinearGroup.det C ^ Am.r * Matrix.GeneralLinearGroup.det M ^ Am.s) =
      gm (r ≫ x) z _ (Am.A.g i j) *
        gm r z ⊤ (Matrix.GeneralLinearGroup.det C' ^ Am.r * Matrix.GeneralLinearGroup.det M' ^ Am.s) := by
  obtain ⟨c, P, hc, hP, e⟩ := Am.trans i j
  obtain ⟨y⟩ := exists_lift x (Am.A.U i ⊓ Am.A.U j) (fun t => ⟨hi t, hj t⟩)
  obtain ⟨y₀, e₀⟩ : ∃ y₀ : Y ⟶ (Am.A.U i ⊓ Am.A.U j).toScheme, y₀ ≫ (Am.A.U i ⊓ Am.A.U j).ι = x := ⟨y.left, Over.w y⟩
  have d₁ := det_trans hL hθ (P := Matrix.of fun _ _ => c.val) (rel_of_lin hL (fun _ => hc)) c
    (Matrix.det_unique (Matrix.of fun _ _ : Fin 1 => c.val)).symm y₀ e₀ hC hC' r z
  have d₂ := det_trans hL hf (P := P.val) (rel_of_lin hL hP) (Matrix.GeneralLinearGroup.det P) rfl y₀ e₀ hM hM' r z
  rw [gm_lift y₀ e₀ r z _ _ e]
  simp only [map_mul, map_zpow]
  rw [d₁, d₂, mul_zpow, mul_zpow, _root_.mul_mul_mul_comm]
end GlobalTheory.FrameGen
