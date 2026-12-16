-- Prove2me | solution 1 for GlobalTheory.LKGeo.KNLevel.congOne_of_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:13:39.237863+00:00
-- url     : https://prove2.me/submissions/d6fd2d5b-084d-4e09-8e83-e7b89778fef8

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Theorems.hex_81.hex_17.Thm_GlobalTheory_LKGeo_KNLevel_repr_isIntAf
import Theorems.hex_47.hex_56.Thm_GlobalTheory_LKGeo_KNLevel_mem_laHat_iff
import Theorems.hex_c2.hex_a2.Thm_GlobalTheory_LKGeo_KNLevel_isIntAf_iff
import Theorems.hex_63.hex_a3.Thm_GlobalTheory_LKGeo_KNLevel_actG_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open scoped RestrictedProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.KNLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Fintype κ] [DecidableEq κ] {G : HTGroup p}
namespace GlobalTheory.LKGeo.KNLevel
theorem _root_.solution (b : Module.Basis κ ℤ D.La) (L : Link D G) {N : ℕ} (hN : 0 < N) {g : G.GAf}
    (h : ∀ i j, IsIntAf (((N : ℚ)⁻¹ • (matL b L (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) :
      AfP p ⊗[ℚ] G.C) - 1)) i j)) : L.CongOne N g := by
  intro v hv
  set X := matL b L (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C) with hXdef
  set W : Matrix κ κ (AfP p) := (N : ℚ)⁻¹ • (X - 1) with hW
  set c : κ → AfP p := ⇑((bA b).repr v) with hc
  have hcI : ∀ j, c j ∈ LevelExists.intAfP p := fun j => repr_isIntAf b v hv j
  refine ⟨(bA b).equivFun.symm (W *ᵥ c), ?_, ?_⟩
  · rw [mem_laHat_iff b]
    intro i
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, isIntAf_iff]
    exact sum_mem fun j _ => mul_mem (h i j) (hcI j)
  · have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have hX : X = 1 + N • W := by
      rw [hW, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hN', one_smul, add_sub_cancel]
    apply (bA b).equivFun.injective
    have e1 : (bA b).equivFun (L.actG g v) = X *ᵥ c := by
      rw [Module.Basis.equivFun_apply, hc, hXdef, actG_eq]
      exact (LinearMap.toMatrix_mulVec_repr (bA b) (bA b) _ v).symm
    rw [e1, map_add, map_nsmul, LinearEquiv.apply_symm_apply, hX, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Module.Basis.equivFun_apply]
end GlobalTheory.LKGeo.KNLevel
