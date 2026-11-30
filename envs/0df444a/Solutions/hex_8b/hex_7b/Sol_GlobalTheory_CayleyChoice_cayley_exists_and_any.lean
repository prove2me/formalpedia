-- Prove2me | solution 1 for GlobalTheory.CayleyChoice.cayley_exists_and_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:38:57.471779+00:00
-- url     : https://prove2.me/submissions/8877f094-8f40-4849-9eb8-51e4fb01d4a8

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_03.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsIsCayleyUIff
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Theorems.hex_fa.hex_6c.Thm_GlobalTheory_CayleyChoice_isDS_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_e4.Thm_GlobalTheory_UnitaryCayley_exists_isCayleyU_iff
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
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CayleyChoice
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.CayleyChoice
namespace _root_.GlobalTheory.CayleyChoice
theorem _root_.solution : ∀ (k r : ℕ),
    (1 ≤ k → ∃ Q, _root_.PI.UpqRep.IsCayleyU k r (_root_.PI.BesselPeriodGGP.eps48 k r) Q) ∧
    ∀ (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ)
      (R : _root_.BranchingSupport.Rep k r),
      R.IsDS ε mu → ∀ Q, _root_.PI.UpqRep.IsCayleyU k r ε Q →
        _root_.PI.UpqRep.IsDS ε mu (fun g => R.σ (Q⁻¹ * g * Q)) := by
  intro k r
  refine ⟨fun hk => ?_, ?_⟩
  · rw [_root_.GlobalTheory.UnitaryCayley.exists_isCayleyU_iff]
    have hcount : ∀ m : ℕ, (∑ x ∈ range (2 * m + 2), if x % 2 = 0 then 1 else 0) = m + 1 := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
        have h1 : (2 * m + 2) % 2 = 0 := by omega
        have h2 : (2 * m + 2 + 1) % 2 ≠ 0 := by omega
        simp [h1, h2]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [card_filter]
    simp only [_root_.PI.BesselPeriodGGP.eps48, Nat.add_sub_cancel]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => if (if i < j then true else decide ((i - j) % 2 = 0)) = true then 1 else 0)]
    rw [show 2 * r + (j + 1) + 1 = j + (2 * r + 2) by ring, sum_range_add]
    have e1 : (∑ x ∈ range j,
        if (if x < j then true else decide ((x - j) % 2 = 0)) = true then 1 else 0) = j := by
      rw [sum_congr rfl (g := fun _ => 1) (fun x hx => by simp [mem_range.mp hx])]
      simp
    have e2 : (∑ x ∈ range (2 * r + 2),
        if (if j + x < j then true else decide ((j + x - j) % 2 = 0)) = true then 1 else 0)
          = r + 1 := by
      rw [← hcount r]
      refine sum_congr rfl (fun x _ => ?_)
      simp
    rw [e1, e2]
    ring
  · intro ε mu R hR Q hQ
    obtain ⟨_, P, hP, hDS⟩ := hR
    have hPd : IsUnit P ∧ Pᴴ * _root_.PI.UpqRep.Jm ε * P = _root_.PI.UpqRep.Hpk k r := hP.1
    have hQd : IsUnit Q ∧ Qᴴ * _root_.PI.UpqRep.Jm ε * Q = _root_.PI.UpqRep.Hpk k r := hQ.1
    have hPi : P * P⁻¹ = 1 := mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hPd.1)
    have hPi' : P⁻¹ * P = 1 := nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hPd.1)
    have hQi : Q * Q⁻¹ = 1 := mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQd.1)
    have mem : ∀ {A B : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ},
        Aᴴ * _root_.PI.UpqRep.Jm ε * A = _root_.PI.UpqRep.Hpk k r → Bᴴ * _root_.PI.UpqRep.Jm ε * B = _root_.PI.UpqRep.Hpk k r →
          B * B⁻¹ = 1 → A * B⁻¹ ∈ _root_.PI.UpqRep.UJset ε := by
      intro A B hA hB hBB
      show (A * B⁻¹)ᴴ * _root_.PI.UpqRep.Jm ε * (A * B⁻¹) = _root_.PI.UpqRep.Jm ε
      rw [conjTranspose_mul, show (B⁻¹)ᴴ * Aᴴ * _root_.PI.UpqRep.Jm ε * (A * B⁻¹)
          = (B⁻¹)ᴴ * (Aᴴ * _root_.PI.UpqRep.Jm ε * A) * B⁻¹ by simp only [Matrix.mul_assoc], hA, ← hB,
        show (B⁻¹)ᴴ * (Bᴴ * _root_.PI.UpqRep.Jm ε * B) * B⁻¹ = (B * B⁻¹)ᴴ * _root_.PI.UpqRep.Jm ε * (B * B⁻¹) by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc],
        hBB, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hprod : Q * P⁻¹ * (P * Q⁻¹) = 1 := by
      rw [show Q * P⁻¹ * (P * Q⁻¹) = Q * (P⁻¹ * P) * Q⁻¹ by simp only [Matrix.mul_assoc], hPi',
        Matrix.mul_one, hQi]
    have key := _root_.GlobalTheory.CayleyChoice.isDS_conj hDS (mem hQd.2 hPd.2 hPi)
      (mem hPd.2 hQd.2 hQi) hprod
    convert key using 2 with g
    rw [show P⁻¹ * (P * Q⁻¹ * g * (Q * P⁻¹)) * P = (P⁻¹ * P) * Q⁻¹ * g * Q * (P⁻¹ * P) by
      simp only [Matrix.mul_assoc], hPi', Matrix.one_mul, Matrix.mul_one]
end _root_.GlobalTheory.CayleyChoice
end GlobalTheory.CayleyChoice
