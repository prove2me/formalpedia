-- Prove2me | solution 2 for GlobalTheory.Models.FamTest.famCore_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:53:25.39135+00:00
-- url     : https://prove2.me/submissions/eca5a036-da4c-43b4-99ab-b214db8ad747

import Mathlib
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Theorems.hex_de.hex_c9.Thm_GlobalTheory_Models_FamTest_fullObj_zero
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_Models_FamTest_hom_comp_eSec
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_Models_FamTest_lbIso_triv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_58.hex_52.Thm_GlobalTheory_LN_Frames_abLocus_eq_univ
import Theorems.hex_14.hex_b9.Thm_GlobalTheory_LN_Model_abLocus_eq_univ
import Theorems.hex_08.hex_6f.Thm_GlobalTheory_Models_Inhab_isProjOver_id
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_e4.hex_a8.Thm_GlobalTheory_exists_sabMap_of_lbIso
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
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
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.FamTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {Xo : ∀ l : Level H, Moduli D l} {n N : ℕ}
variable {S : Scheme.{0}} {s : S ⟶ Sp (RZ H n N)} {t : SAB H S} {lv}
namespace GlobalTheory.Models.FamTest
theorem _root_.solution (h₁ : Out.Laws) (h₂ : Out.Laws2) (H : Host E) (n N : ℕ) :
    FamCore (Test.zeroDatum H) (𝟙 (Sp (RZ H n N))) (Inhab.zeroTriple H _) (fun _ => 1) := by
  refine ⟨inferInstance, inferInstance, ?_, inferInstance, fullObj_zero _, fun S s t lv hr _ hf h => ?_,
    fun k _ x _ _ _ _ e _ _ => by simpa using e⟩
  · obtain ⟨M, i, a, b⟩ := Inhab.isProjOver_id (RZ H n N)
    exact ⟨M, i, inferInstance, inferInstance, b⟩
  refine ⟨s, ⟨Category.comp_id _, ?_⟩, fun f hf => (Category.comp_id f).symm.trans hf.1⟩
  have e := hom_comp_eSec h₁ h₂ h
  have he : eSec t.G ≫ t.G.hom = 𝟙 S := Over.w η[t.G]
  have : IsIso t.G.hom := ⟨eSec t.G, e, he⟩
  have gp : IsGrpPullback t.G (Inhab.zeroTriple H (Sp (RZ H n N))).G s (t.G.hom ≫ s) := by
    have : IsIso (Inhab.zeroTriple H (Sp (RZ H n N))).G.hom := inferInstanceAs (IsIso (𝟙 _))
    refine ⟨IsPullback.of_vert_isIso ⟨Category.comp_id _⟩, fun T x y x₀ y₀ _ _ => ?_⟩
    exact (Category.comp_id _).symm.trans ((Over.w (x₀ * y₀)).trans (Over.w_assoc (x * y) s).symm)
  obtain ⟨c, hc⟩ := gen_chartPull (chartPullSec t.PP.L (eSec t.G) t.G.hom e) t.PP.rig t.PP.rigGen
  obtain ⟨ν, hν⟩ := exists_sabMap_of_lbIso E H _ _ (Inhab.zeroTriple H _) t s (t.G.hom ≫ s)
    ⟨hr, by rw [Inhab.abLocus_eq_univ _ h.proper]; exact Set.subset_univ _⟩ gp
    (fun a => (Over.w_assoc (t.act.act a) s).trans (Category.comp_id _).symm) (lbIso_triv _ _ c hc)
  refine ⟨ν, fun a => ?_⟩
  rw [hν]
  exact (Over.w_assoc (lv a) s).trans ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
    (congrArg (s ≫ ·) ((Over.w (1 : 𝟙_ (Over (Sp (RZ H n N))) ⟶ 𝟙_ _)).symm.trans (Category.comp_id _)))))
end GlobalTheory.Models.FamTest
