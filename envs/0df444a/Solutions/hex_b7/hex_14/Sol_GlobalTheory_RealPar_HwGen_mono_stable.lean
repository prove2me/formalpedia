-- Prove2me | solution 1 for GlobalTheory.RealPar.HwGen.mono_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:59:23.730274+00:00
-- url     : https://prove2.me/submissions/3e782a09-2915-4197-84ab-169ed7bd7a7d

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Theorems.hex_28.hex_02.Thm_GlobalTheory_RealPar_HwGen_isKC_Eab
import Theorems.hex_23.hex_4a.Thm_GlobalTheory_RealPar_HwGen_isKC_mul
import Theorems.hex_a7.hex_be.Thm_GlobalTheory_RealPar_HwGen_isKC_sub
import Theorems.hex_af.hex_af.Thm_GlobalTheory_RealPar_HwGen_sameBlock_cases
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_RealPar_HwGen_act_comm
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.HwGen
variable {p q : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.RealPar.HwGen
theorem _root_.solution {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (h : IsLieAct act) {μ : Ix p q → ℚ} {v : V}
    (hv : ∀ a, act (Eab a a) v = ((μ a : ℚ) : ℂ) • v) (hr : ∀ a b, posC a b → act (Eab a b) v = 0) :
    KStable act (Submodule.span ℂ (Set.range (mono act v))) := by
  set W := Submodule.span ℂ (Set.range (mono act v)) with hW
  have hm : ∀ l, mono act v l ∈ W := fun l => Submodule.subset_span ⟨l, rfl⟩
  have ext : ∀ T : Module.End ℂ V, (∀ l, T (mono act v l) ∈ W) → ∀ w ∈ W, T w ∈ W := by
    intro T hT w hw
    have : W ≤ W.comap T := Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hT l)
    exact this hw
  have low : ∀ r : PosRoot p q, ∀ w ∈ W, act (Eab r.1.2 r.1.1) w ∈ W :=
    fun r => ext _ fun l => hm (r :: l)
  have key : ∀ l, ∀ Z, IsKC Z → act Z (mono act v l) ∈ W := by
    intro l
    induction l with
    | nil =>
      intro Z hZ
      have hZ' : Z = ∑ a, ∑ b, Z a b • Eab a b := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
        simp [Eab]
      rw [hZ']
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine W.sum_mem fun a _ => W.sum_mem fun b _ => ?_
      by_cases hab : sameBlock a b
      · refine W.smul_mem _ ?_
        rcases sameBlock_cases hab with x | x | x
        · subst x
          rw [mono, hv]; exact W.smul_mem _ (hm [])
        · rw [mono, hr a b x]; exact W.zero_mem
        · exact hm [⟨(b, a), x⟩]
      · rw [hZ a b hab, zero_smul]; exact W.zero_mem
    | cons r l ih =>
      intro Z hZ
      rw [mono, act_comm h]
      have hF := isKC_Eab r.2
      exact W.add_mem (low r _ (ih Z hZ)) (ih _ (isKC_sub (isKC_mul hZ hF) (isKC_mul hF hZ)))
  exact fun Z hZ => ext _ fun l => key l Z hZ
end GlobalTheory.RealPar.HwGen
