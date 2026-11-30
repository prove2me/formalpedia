-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlagHerm.flagField_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:43.663448+00:00
-- url     : https://prove2.me/submissions/018e6e41-3fb5-449b-a5ee-bb2abdbe8662

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
import Theorems.hex_9b.hex_e8.Thm_GlobalTheory_CompanionTheory_FlagHerm_exists_isPr
import Theorems.hex_be.hex_8d.Thm_GlobalTheory_CompanionTheory_FlagHerm_IsPr_mul_of_sub
import Theorems.hex_44.hex_0d.Thm_GlobalTheory_CompanionTheory_FlagHerm_IsPr_unique
import Theorems.hex_a7.hex_cd.Thm_GlobalTheory_CompanionTheory_FlagHerm_IsPr_perp
import Theorems.hex_a7.hex_ab.Thm_GlobalTheory_CompanionTheory_FlagHerm_IsPr_unitary
import Theorems.hex_79.hex_ce.Thm_GlobalTheory_CompanionTheory_FlagHerm_prF_isPr
import Theorems.hex_c7.hex_ab.Thm_GlobalTheory_CompanionTheory_FlagHerm_prF_smooth
import Theorems.hex_5a.hex_fe.Thm_GlobalTheory_CompanionTheory_FlagHerm_im_mul
import Theorems.hex_20.hex_a7.Thm_GlobalTheory_CompanionTheory_FlagHerm_im_cancel
import Theorems.hex_e0.hex_d0.Thm_GlobalTheory_CompanionTheory_FlagHerm_mul_mem_GLs
import Theorems.hex_62.hex_f8.Thm_GlobalTheory_CompanionTheory_FlagHerm_prF_one
import Theorems.hex_63.hex_13.Thm_GlobalTheory_CompanionTheory_FlagHerm_im_of_map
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
open Matrix
open scoped ContDiff ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagHerm
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FlagHerm
theorem _root_.solution : PositivityTheory.RgBcC.FlagField := by
  intro n W₁ W₂ hW hne
  obtain ⟨Q₁, h₁⟩ := exists_isPr W₁
  obtain ⟨Q₂, h₂⟩ := exists_isPr W₂
  have hH1 : prF Q₁ 1 - (1 - prF Q₂ 1) = Q₁ - (1 - Q₂) := by rw [prF_one h₁, prF_one h₂]
  refine ⟨fun x => prF Q₁ x - (1 - prF Q₂ x), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (prF_smooth h₁.herm h₁.idem).sub (contDiffOn_const.sub (prF_smooth h₂.herm h₂.idem))
  · intro x hx
    simp only [IsHermitian, conjTranspose_sub, conjTranspose_one, (prF_isPr h₁ hx).herm, (prF_isPr h₂ hx).herm]
  · show ((prF Q₁ 1 - (1 - prF Q₂ 1)) * (prF Q₁ 1 - (1 - prF Q₂ 1))).trace ≠ 0
    rw [hH1]
    intro ht
    have hherm : (Q₁ - (1 - Q₂))ᴴ = Q₁ - (1 - Q₂) := by
      simp only [conjTranspose_sub, conjTranspose_one, h₁.herm, h₂.herm]
    have h0 : Q₁ - (1 - Q₂) = 0 :=
      Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (by rwa [hherm])
    have h3 : Q₁ = 1 - Q₂ := sub_eq_zero.1 h0
    have h4 : Q₂ * Q₁ = Q₁ := h₁.mul_of_sub h₂ hW
    have h5 : Q₁ = 0 := by
      have h6 : Q₁ * Q₁ = Q₁ - Q₂ * Q₁ := by
        conv_lhs => rw [h3]
        rw [sub_mul, Matrix.one_mul, ← h3]
      rw [h₁.idem, h4, sub_self] at h6
      exact h6
    apply hne
    rw [eq_bot_iff]
    intro v hv
    have := (h₁.mem v).1 hv
    rw [h5, zero_mulVec] at this
    simp [← this]
  · intro x hx k
    have h1 : k.1ᴴ * k.1 = 1 := by
      rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 k.2
    have h2 : k.1 * k.1ᴴ = 1 := by
      rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 k.2
    have hk : k.1 ∈ GLs n := by
      have : k.1.det * k.1ᴴ.det = 1 := by rw [← det_mul, h2, det_one]
      exact left_ne_zero_of_mul_eq_one this
    have hinv : k.1⁻¹ = k.1ᴴ := Matrix.inv_eq_left_inv h1
    have hp : ∀ {Q : Mat n} {U : Set (Fin n → ℂ)}, IsPr Q U → prF Q (x * k.1) = k.1ᴴ * prF Q x * k.1 := fun h =>
      (prF_isPr h (mul_mem_GLs hx hk)).unique (by
        rw [Matrix.mul_inv_rev, hinv, im_mul]
        exact (prF_isPr h hx).unitary h1 h2)
    show prF Q₁ (x * k.1) - (1 - prF Q₂ (x * k.1)) = k.1ᴴ * (prF Q₁ x - (1 - prF Q₂ x)) * k.1
    rw [hp h₁, hp h₂, mul_sub, sub_mul, mul_sub, sub_mul, Matrix.mul_one, h1]
  · intro q hq hq₁ hq₂ x hx
    have hp : ∀ {Q : Mat n} {W : Submodule ℂ (Fin n → ℂ)}, IsPr Q (W : Set (Fin n → ℂ)) →
        W.map (Matrix.mulVecLin q) = W → prF Q (q * x) = prF Q x := fun {Q W} h hm =>
      (prF_isPr h (mul_mem_GLs hq hx)).unique (by
        have hi : im q⁻¹ (W : Set (Fin n → ℂ)) = W := by
          conv_lhs => rw [← im_of_map hm]
          exact im_cancel hq _
        rw [Matrix.mul_inv_rev, im_mul, hi]
        exact prF_isPr h hx)
    show prF Q₁ (q * x) - (1 - prF Q₂ (q * x)) = prF Q₁ x - (1 - prF Q₂ x)
    rw [hp h₁ hq₁, hp h₂ hq₂]
  · intro d hd hd₁ hd₂
    have e₁ : prF Q₁ d = 1 - Q₂ :=
      (prF_isPr h₁ hd).unique (by
        have : im d⁻¹ (W₁ : Set (Fin n → ℂ)) = perp W₂ := by
          rw [← hd₁]; exact im_cancel hd _
        rw [this]; exact h₂.perp)
    have e₂ : prF Q₂ d = 1 - Q₁ :=
      (prF_isPr h₂ hd).unique (by
        have : im d⁻¹ (W₂ : Set (Fin n → ℂ)) = perp W₁ := by
          rw [← hd₂]; exact im_cancel hd _
        rw [this]; exact h₁.perp)
    show prF Q₁ d - (1 - prF Q₂ d) = -(prF Q₁ 1 - (1 - prF Q₂ 1))
    rw [hH1, e₁, e₂]
    abel
end GlobalTheory.CompanionTheory.FlagHerm
