-- Prove2me | solution 1 for GlobalTheory.Mem.An.JacobiMean.twisted_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:42.646231+00:00
-- url     : https://prove2.me/submissions/1220986d-4f3d-4054-9875-4e58e24a45a8

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
import Theorems.hex_81.hex_49.Thm_GlobalTheory_Mem_An_JacobiMean_li_rpow_le
import Theorems.hex_f8.hex_cd.Thm_GlobalTheory_Mem_An_JacobiMean_finite_core
import Theorems.hex_95.hex_3c.Thm_GlobalTheory_Mem_An_JacobiMean_abs_jacobi_le
import Theorems.hex_1d.hex_0b.Thm_GlobalTheory_Mem_An_JacobiMean_sum_primes_fiber
import Theorems.hex_82.hex_51.Thm_GlobalTheory_Mem_An_JacobiMean_sum_cls_jacobi
import Theorems.hex_c0.hex_b0.Thm_GlobalTheory_Mem_An_JacobiMean_sq_apply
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)
namespace GlobalTheory.Mem.An.JacobiMean
theorem _root_.solution {m₀ a₀ s : ℕ} [NeZero (m₀ * s)] {lo X ρ δ : ℝ} (hm : 8 ≤ m₀) (ha : Nat.Coprime a₀ m₀)
    (h1 : 1 < s) (ho : Odd s) (hsq : Squarefree s) (hc : Nat.Coprime s m₀)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) (hδ : δ ≤ 1 / 2) (hX : 16 ≤ X) (hlo : 24 * X ^ (lo - 1) ≤ δ)
    (hT : ∀ (b : ℕ) (θ : ℤ) (β : ℝ), Nat.Coprime b (m₀ * s) →
      ((θ = 0 ∧ ∀ (χ : DirichletCharacter ℂ (m₀ * s)) (β' : ℝ), ¬ IsExcRat χ β') ∨
        ∃ χ : DirichletCharacter ℂ (m₀ * s), IsExcRat χ β ∧ χ (b : ZMod (m₀ * s)) = (θ : ℂ)) →
      |((m₀ * s).totient : ℝ) * (((Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD m₀ * s])).card : ℝ) - Emain θ β X| ≤
        ρ * Emain θ β X)
    (hE : ¬ Exc m₀ a₀ lo s) :
    |∑ p ∈ (Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀]), (jacobiSym (p : ℤ) s : ℝ)| ≤
      (2 * ρ + 4 * δ) * (((Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀])).card : ℝ) := by
  classical
  have hM := NeZero.pos (m₀ * s)
  obtain ⟨k1, k2⟩ := sum_primes_fiber m₀ s a₀ ⌊X⌋₊ (by omega) (by omega)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hlo
  have hφ : (0 : ℝ) < (m₀ * s).totient := by exact_mod_cast Nat.totient_pos.2 hM
  have hcop : ∀ b ∈ cls m₀ s a₀, Nat.Coprime b (m₀ * s) := fun b hb => by
    have hb' := (Finset.mem_filter.1 hb).2
    refine Nat.Coprime.mul_right ?_ hb'.2
    unfold Nat.Coprime
    rw [hb'.1.gcd_eq]; exact ha
  have hs0 := sum_cls_jacobi (a₀ := a₀) (by omega : 0 < m₀) h1 ho hsq hc
  rw [k1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k2 (by positivity))
  by_cases hex : ∃ (χ : DirichletCharacter ℂ (m₀ * s)) (β : ℝ), IsExcRat χ β
  · obtain ⟨χ, β, hχ⟩ := hex
    have hβ : 1 / 2 ≤ β := by
      have h2 : (2 : ℝ) ≤ ((m₀ * s : ℕ) : ℝ) := by
        have : 2 ≤ m₀ * s := by nlinarith
        exact_mod_cast this
      have h3 : Real.log 2 ≤ Real.log ((m₀ * s : ℕ) : ℝ) := Real.log_le_log (by norm_num) h2
      have h4 := Real.log_two_gt_d9
      have h5 : 1 / (8 * Real.log ((m₀ * s : ℕ) : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [hχ.2.1]
    obtain ⟨l1, l2, l3⟩ := li_rpow_le hX hβ
    set θ : ℕ → ℤ := fun b => if χ (b : ZMod (m₀ * s)) = 1 then 1 else -1 with hθ
    have hθχ : ∀ b ∈ cls m₀ s a₀, χ (b : ZMod (m₀ * s)) = (θ b : ℂ) := fun b hb => by
      simp only [hθ]
      split_ifs with h
      · simpa using h
      · simpa using (sq_eq_one_iff.1 (sq_apply χ hχ.1 (hcop b hb))).resolve_left h
    refine finite_core _ _ _ (fun b => (θ b : ℝ)) _ (Li X) (Li (X ^ β)) ρ δ hφ hρ0 hρ hδ0 hδ l2 l1
      (fun b _ => abs_jacobi_le _ _) (fun b _ => ?_) hs0
      (fun b hb => hT b (θ b) β (hcop b hb) (Or.inr ⟨χ, hχ, hθχ b hb⟩)) ?_
    · simp only [hθ]
      split_ifs <;> simp
    · rcases lt_or_ge lo β with hb | hb
      · left
        have h0 : ∑ b ∈ cls m₀ s a₀, (jacobiSym (b : ℤ) s : ℂ) * χ (b : ZMod (m₀ * s)) = 0 := by
          by_contra h
          exact hE ⟨inferInstance, χ, β, hχ, hb, h⟩
        rw [Finset.sum_congr rfl (fun b hb => by rw [hθχ b hb])] at h0
        exact_mod_cast h0
      · right
        refine l3.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hlo) l2)
        have : X ^ (β - 1) ≤ X ^ (lo - 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        linarith
  · push Not at hex
    obtain ⟨l1, l2, -⟩ := li_rpow_le (β := 1) hX (by norm_num)
    refine finite_core _ _ _ (fun _ => ((0 : ℤ) : ℝ)) _ (Li X) (Li (X ^ (1 : ℝ))) ρ δ hφ hρ0 hρ hδ0 hδ l2 l1
      (fun b _ => abs_jacobi_le _ _) (fun b _ => by simp) hs0
      (fun b hb => hT b 0 1 (hcop b hb) (Or.inl ⟨rfl, hex⟩)) (Or.inl (by simp))
end GlobalTheory.Mem.An.JacobiMean
