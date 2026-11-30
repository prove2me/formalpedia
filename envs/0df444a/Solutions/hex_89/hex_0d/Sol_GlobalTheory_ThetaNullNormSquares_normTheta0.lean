-- Prove2me | solution 1 for GlobalTheory.ThetaNullNormSquares.normTheta0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:21:42.453698+00:00
-- url     : https://prove2.me/submissions/3081e373-a257-4d96-bc2c-0de85cae58d1

import Mathlib
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_8c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeanSquareNormalizedThetaTwoTorsion
import Theorems.hex_7b.hex_66.Thm_GlobalTheory_ThetaNullNormSquares_normSq1_eq_nrm1Sq
import Theorems.hex_06.hex_e7.Thm_GlobalTheory_ThetaNullNormSquares_norm_sq_oddTheta
import Theorems.hex_f6.hex_39.Thm_GlobalTheory_ThetaNullNormSquares_meanSquare_normalizedThetaTwoTorsion
import Theorems.hex_0a.hex_85.Thm_GlobalTheory_ThetaNullNormSquares_thetaChar_eq_zero_iff
import Theorems.hex_41.hex_6d.Thm_GlobalTheory_ThetaNullNormSquares_existsUnique_char
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_90.hex_c4.Thm_GlobalTheory_OddThetaNorm_half_mem_iff
import Theorems.hex_33.hex_3e.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_JacobiThetaHalfCharacteristic_jacobiTheta__half_18bd3b7df034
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.OddThetaNorm
open scoped BigOperators UpperHalfPlane Real
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ThetaNullNormSquares
open GlobalTheory.IndefiniteRowSideFullHecke.JacobiThetaHalfCharacteristic (thetaChar IsEvenChar IsPeriodLattice NormTheta0 jacobiTheta₂_half)
namespace GlobalTheory.ThetaNullNormSquares
theorem _root_.solution : NormTheta0 := by
  intro Λ ω₁ τ t₀ hω hτ hP h2 ht
  let τ' : ℍ := ⟨τ, hτ⟩
  have hτ' : (τ' : ℂ) = τ := rfl
  have h : ∀ x, x ∈ Λ ↔ ∃ m n : ℤ, ω₁ * (m * (τ' : ℂ) + n) = x := fun x => by
    rw [hP x]
    constructor
    · rintro ⟨m, n, rfl⟩
      exact ⟨n, m, by rw [hτ']; ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨n, m, by rw [hτ']; ring⟩
  obtain ⟨m, n, hmn⟩ := (h _).1 h2
  have hu : t₀ / ω₁ = (m * (τ' : ℂ) + n) / 2 := by
    rw [div_eq_iff hω]
    linear_combination (-1 / 2 : ℂ) * hmn
  have hnot : ¬ (Even m ∧ Even n) := by
    intro hp
    apply ht
    have hm := (half_mem_iff hω h m n).2 (by
      obtain ⟨hm, hn⟩ := hp
      simp [parity_simps, hm, hn])
    rwa [hmn, mul_div_cancel_left₀ _ (two_ne_zero)] at hm
  rw [normSq1_eq_nrm1Sq]
  obtain ⟨hpos, hinv⟩ := meanSquare_normalizedThetaTwoTorsion hω h ht
  refine ⟨?_, hpos, ?_⟩
  · rw [hu]
    simp only [show τ = (τ' : ℂ) from rfl, thetaChar_eq_zero_iff hω h]
    exact existsUnique_char m n hnot
  · intro A B _ hz
    rw [hu, show τ = (τ' : ℂ) from rfl, thetaChar_eq_zero_iff hω h] at hz
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hz
    rw [hinv]
    refine congrArg (fun x => Real.sqrt (2 * τ.im) * x) (norm_sq_oddTheta τ' A B
      (r + 1 - ((A : ℕ) : ℤ)) (s + 1 - ((B : ℕ) : ℤ)) _ ?_)
    have hm : (m : ℂ) = 2 * r + 1 - ((A : ℕ) : ℂ) := by
      have : m = 2 * r + 1 - ((A : ℕ) : ℤ) := by omega
      rw [this]
      push_cast
      ring
    have hn : (n : ℂ) = 2 * s + 1 - ((B : ℕ) : ℂ) := by
      have : n = 2 * s + 1 - ((B : ℕ) : ℤ) := by omega
      rw [this]
      push_cast
      ring
    rw [hu, hm, hn]
    push_cast
    ring
end GlobalTheory.ThetaNullNormSquares
