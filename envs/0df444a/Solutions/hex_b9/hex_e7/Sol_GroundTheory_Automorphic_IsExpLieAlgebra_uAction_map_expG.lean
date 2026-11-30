-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.uAction_map_expG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:29:13.265307+00:00
-- url     : https://prove2.me/submissions/207fa44d-5985-4d09-a4bb-ae67e2265479

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Theorems.hex_af.hex_dc.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordSum_nil
import Theorems.hex_95.hex_f9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_wordSum
import Theorems.hex_f2.hex_ba.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_wordSum
import Theorems.hex_a7.hex_4a.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_hasDerivAt_wordSum_expG
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_53.hex_53.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_expG_add_smul
import Theorems.hex_cc.hex_1c.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_hasDerivAt_expG_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_07.hex_52.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_nil
import Theorems.hex_bc.hex_87.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_ofLie_toLie
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.listOp_nil
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.wordSum_nil

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
variable [CompleteSpace E]
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (hπ : ∀ g, ‖π g‖ ≤ 1) {z : UniversalEnvelopingAlgebra ℝ h.lieSubalgebra}
    (hz : z ∈ h.centerU) {v : E} (hv : h.IsSmoothVector π v) (X : 𝔤) :
    (h.uAction π z ⟨π (h.expG X) v, h.isSmoothVector_map π hv _⟩ : E) =
      π (h.expG X) (h.uAction π z ⟨v, hv⟩) := by
  obtain ⟨L, hL⟩ := h.exists_wordSum π z
  have hX : h.derivEnd π X = h.uAction π (UniversalEnvelopingAlgebra.ι ℝ (h.toLie X)) := by
    rw [uAction_ι, ofLie_toLie]
  have hc : UniversalEnvelopingAlgebra.ι ℝ (h.toLie X) * z =
      z * UniversalEnvelopingAlgebra.ι ℝ (h.toLie X) :=
    Subalgebra.mem_center_iff.1 hz _

  have hzero : ∀ w : h.smoothVectors π, HasDerivAt
      (fun s : ℝ => π (h.expG (s • (-X))) (h.wordSum π L (π (h.expG (s • X)) (w : E)))) 0 0 := by
    intro w
    have h1 := h.hasDerivAt_expG_apply π hπ
      (w := fun s => h.wordSum π L (π (h.expG (s • X)) (w : E)))
      (h.hasDerivAt_wordSum_expG π hπ w.2 X L) (by simpa using h.isSmoothVector_wordSum π w.2 L) (-X)
    convert h1 using 1
    simp only [zero_smul, h.expG_zero, BanachRep.map_one_apply, h.derivOp_neg_left]
    rw [show h.derivOp π X (w : E) = ((h.derivEnd π X w : h.smoothVectors π) : E) from
        (coe_derivEnd _ _ _ _).symm, ← hL, ← hL,
      show h.derivOp π X ((h.uAction π z w : h.smoothVectors π) : E) =
        ((h.derivEnd π X (h.uAction π z w) : h.smoothVectors π) : E) from (coe_derivEnd _ _ _ _).symm,
      hX, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hc, neg_add_cancel]

  set c : ℝ → E := fun t => π (h.expG (t • (-X))) (h.wordSum π L (π (h.expG (t • X)) v)) with hcdef
  have hderiv : ∀ t, HasDerivAt c 0 t := by
    intro t
    set w : h.smoothVectors π := ⟨π (h.expG (t • X)) v, h.isSmoothVector_map π hv _⟩
    have h2 := ((π (h.expG (t • (-X)))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hzero w)
    simp only [map_zero] at h2
    have h3 : HasDerivAt (fun s : ℝ => π (h.expG (t • (-X)))
        (π (h.expG ((s - t) • (-X))) (h.wordSum π L (π (h.expG ((s - t) • X)) (w : E))))) 0 t := by
      have h2' : HasDerivAt (fun s : ℝ => π (h.expG (t • (-X)))
          (π (h.expG (s • (-X))) (h.wordSum π L (π (h.expG (s • X)) (w : E))))) 0 (t - t) := by
        rw [sub_self]; exact h2
      exact h2'.comp_sub_const t t
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show π (h.expG (s • (-X))) (h.wordSum π L (π (h.expG (s • X)) v)) = _
    simp only [w]
    rw [← BanachRep.map_mul_apply, ← h.expG_add_smul, add_sub_cancel, ← BanachRep.map_mul_apply,
      ← h.expG_add_smul, sub_add_cancel]
  have hconst : c 1 = c 0 :=
    is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) 1 0
  simp only [hcdef, one_smul, zero_smul, h.expG_zero, BanachRep.map_one_apply] at hconst
  have e3 := congrArg (π (h.expG X)) hconst
  rw [← BanachRep.map_mul_apply, h.expG_neg, mul_inv_cancel, BanachRep.map_one_apply] at e3
  exact (hL ⟨_, h.isSmoothVector_map π hv _⟩).trans (e3.trans (congrArg _ (hL ⟨v, hv⟩).symm))
end GroundTheory.Automorphic.IsExpLieAlgebra
