-- Prove2me | solution 1 for GlobalTheory.Models.FamTest.zOn_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:24.496467+00:00
-- url     : https://prove2.me/submissions/8a534abf-0696-431f-a92d-d126ec010cd3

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
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_b3.hex_b0.Thm_GlobalTheory_Models_Inhab_exists_pull
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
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
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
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
namespace GlobalTheory.Models.FamTest
theorem _root_.solution (T : Top Xo n N) (m : ℕ) (a : GlobalTheory.LN.AmpFrames T.t.G T.t.PP.L (m ^ 2)) :
    ∃ X : ZOn T.sM T.tM m, X.Z = T.Z := by
  obtain ⟨W, hW, hiso⟩ := T.u_gen
  have := T.MM_flat
  have := T.flat
  have gen : ∀ {X : Scheme.{0}} (f : X ⟶ Sp (RZ H n N)) [Flat f] (y : X), ∃ y', y' ⤳ y ∧ (f y').asIdeal = ⊥ :=
    fun f _ y => by
      obtain ⟨y', hy', hb⟩ := Flat.generalizingMap f
        (show (⊥ : PrimeSpectrum (RZ H n N)) ⤳ f y from (PrimeSpectrum.le_iff_specializes _ _).1 bot_le)
      exact ⟨y', hy', congrArg PrimeSpectrum.asIdeal hb⟩
  let i : W.toScheme ⟶ T.U.toScheme := inv (T.u ∣_ W) ≫ (T.u ⁻¹ᵁ W).ι
  have hi : i ≫ T.u = W.ι := by
    simp only [i, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  obtain ⟨tW, ⟨mu⟩⟩ := Inhab.exists_pull i T.tU
  obtain ⟨m₁, -⟩ := ObjMaps.exists_sab_comp T.mM mu
  obtain ⟨m₂, -⟩ := ObjMaps.exists_sab_comp T.mU mu
  have hU : Dense (T.U : Set T.Z) := by
    rw [T.U_eq]
    exact Dense.mono T.ga (fun y => by
      obtain ⟨C, hC, hy⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y} isIrreducible_singleton
      have hg := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
      have hm : hC.1.genericPoint ∈ genericPoints T.Z := by
        show closure _ ∈ irreducibleComponents _
        rw [hg.def]; exact hC
      exact closure_mono (Set.singleton_subset_iff.2 hm) (hg.specializes (hy rfl)).mem_closure)
  have hdom : IsDominant (T.u ⁻¹ᵁ W).ι := ⟨fun y => by
    obtain ⟨y', hy', hb⟩ := gen (T.U.ι ≫ T.s) y
    refine closure_mono (Set.singleton_subset_iff.2 ?_) hy'.mem_closure
    rw [Scheme.Opens.range_ι]
    refine hW _ ?_
    rw [← Scheme.Hom.comp_apply, T.u_over]; exact hb⟩
  have : IsDominant T.U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  refine ⟨⟨T.Z, T.s, T.normal, T.proj, T.flat, T.t, T.qproj, T.good, W, fun y => ?_, i ≫ T.U.ι, inferInstance,
    inferInstance, by rw [Category.assoc, ← T.u_over, ← Category.assoc, hi], tW, hi ▸ m₁, m₂, a⟩, rfl⟩
  obtain ⟨y', hy', hb⟩ := gen T.sM y
  exact closure_mono (Set.singleton_subset_iff.2 (hW _ hb)) hy'.mem_closure
end GlobalTheory.Models.FamTest
