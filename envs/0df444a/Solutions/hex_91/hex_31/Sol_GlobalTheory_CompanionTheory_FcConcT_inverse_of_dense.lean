-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.inverse_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:33:56.877696+00:00
-- url     : https://prove2.me/submissions/86a766aa-33f0-4c3c-8dd8-d1458973b31f

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Theorems.hex_34.hex_2f.Thm_GlobalTheory_CompanionTheory_FcConcT_twice
import Theorems.hex_3a.hex_28.Thm_GlobalTheory_CompanionTheory_FcConcT_symB
import Theorems.hex_41.hex_e3.Thm_GlobalTheory_CompanionTheory_FcConcT_coerB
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
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.FcConcT
theorem _root_.solution [CompleteSpace H] (M : Submodule ℂ H) (Ω : M →ₗ[ℂ] M) (D : Submodule ℂ H)
    (hDM : D ≤ M) (hD : Dense (D : Set H))
    (hsym : ∀ x y : M, ⟪(Ω x : H), y⟫_ℂ = ⟪(x : H), Ω y⟫_ℂ)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTD : ∀ d : D, T ((d : H) + (Ω (Ω ⟨d, hDM d.2⟩) : H)) = d)
    (hTM : ∀ x : M, ∃ v : M, (v : H) = T x ∧ (Ω v : H) = T (Ω x)) :
    (∀ x : M, ∃ v : M, (v : H) = T x ∧ (v : H) + (Ω (Ω v) : H) = x) ∧
      ∀ x : M, T ((x : H) + (Ω (Ω x) : H)) = x := by
  have hTinner : ∀ u v : H, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := by
    intro u v
    rw [← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]
  have key : ∀ x : M, T ((x : H) + (Ω (Ω x) : H)) = x := by
    intro x
    set y : M := x + Ω (Ω x) with hy
    obtain ⟨v, hv, -⟩ := hTM y
    have hyH : (y : H) = (x : H) + (Ω (Ω x) : H) := rfl
    set w : M := v - x with hw
    have hwH : (w : H) = T y - x := by simp [hw, hv]
    have horth : ∀ d : D, ⟪(w : H) + (Ω (Ω w) : H), (d : H)⟫_ℂ = 0 := by
      intro d
      have hd := hTD d
      rw [symB M Ω hsym w ⟨d, hDM d.2⟩]
      change ⟪(w : H), (d : H) + (Ω (Ω ⟨d, hDM d.2⟩) : H)⟫_ℂ = 0
      rw [hwH, inner_sub_left, hTinner, hd]
      have := symB M Ω hsym x ⟨d, hDM d.2⟩
      simp only at this
      rw [← this, hyH, sub_self]
    have hz : (w : H) + (Ω (Ω w) : H) = 0 := by
      have hfun : (fun u : H => ⟪(w : H) + (Ω (Ω w) : H), u⟫_ℂ) = fun _ => 0 :=
        Continuous.ext_on hD (by fun_prop) continuous_const (fun u hu => horth ⟨u, hu⟩)
      exact inner_self_eq_zero.1 (congrFun hfun _)
    have hn := coerB M Ω hsym w
    rw [hz, inner_zero_left, Complex.zero_re] at hn
    have hw0 : ‖(w : H)‖ = 0 := by
      have a2 := sq_nonneg ‖(Ω w : H)‖
      have a1 := sq_nonneg ‖(w : H)‖
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
    have hw1 : (w : H) = 0 := norm_eq_zero.1 hw0
    rw [hwH] at hw1
    rw [← hyH]
    exact sub_eq_zero.1 hw1
  refine ⟨fun x => ?_, key⟩
  obtain ⟨v, hv, hv2⟩ := twice M Ω T hTM x
  exact ⟨v, hv, by rw [hv, hv2, ← map_add]; exact key x⟩
end GlobalTheory.CompanionTheory.FcConcT
