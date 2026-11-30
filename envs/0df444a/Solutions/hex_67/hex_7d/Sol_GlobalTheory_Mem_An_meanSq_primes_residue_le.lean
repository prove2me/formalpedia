-- Prove2me | solution 1 for GlobalTheory.Mem.An.meanSq_primes_residue_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:16:08.152594+00:00
-- url     : https://prove2.me/submissions/bc65cdac-8d88-471f-b42a-70d7964e1201

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_ef.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacobiSymEqOfModEqFourMul
import Definitions.hex_9b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InPartMulOutPartMulSq
import Definitions.hex_76.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSqCardPrimeFactorsOutPart
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptionalStatement
import Definitions.hex_39.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSum
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_Mem_An_squarefree_prod_primeFactors_filter
import Theorems.hex_b9.hex_3e.Thm_GlobalTheory_Mem_An_outPart_coprime_modulus
import Theorems.hex_cc.hex_2b.Thm_GlobalTheory_Mem_An_outPart_le_self
import Theorems.hex_8c.hex_07.Thm_GlobalTheory_Mem_An_abs_sum_jacobiSym_le_outPart
import Theorems.hex_cc.hex_18.Thm_GlobalTheory_Mem_An_rpow_lt_of_mem_PP
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_22.hex_36.Thm_GlobalTheory_Mem_An_card_primes_residue_ge_rpow
import Theorems.hex_87.hex_ab.Thm_GlobalTheory_Mem_An_sum_vonMangoldt_le_two_mul
import Theorems.hex_7d.hex_d1.Thm_GlobalTheory_T_squarefree_prime_sum_exceptional
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_meanSq_core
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
open Finset ArithmeticFunction
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An
open Formalism.HermitianLattices.GL2PrimeSums Formalism.HermitianLattices.GL2a2
namespace GlobalTheory.Mem.An
theorem _root_.solution : GlobalTheory.Mem.An.TZRat → GlobalTheory.Mem.An.PageThm → Formalism.ZeroFreeDirichlet.ZFRDirichlet → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x₀ C : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ m₀ a₀ : ℕ, 8 ∣ m₀ → 0 < m₀ → Nat.Coprime a₀ m₀ → a₀ % 4 = 3 → (∀ p : ℕ, p.Prime → p ∣ m₀ → (p : ℝ) ≤ x ^ (eps / 5) ∨ x ^ (400 : ℝ) < p) → ∀ X : ℝ, 0 < X → (1 / 4) * Real.log x ^ 2 * Real.log m₀ ≤ Real.log X → x ^ (eps / 6) ≤ Real.log X → ∀ κ : ℕ → ℂ, κ 1 = 1 → (∀ m n, κ (m * n) = κ m * κ n) → (∀ n, ‖κ n‖ ≤ 1) → (∑ p ∈ Formalism.HermitianLattices.GL2PrimeSums.PP m₀ a₀ X, ‖Formalism.HermitianLattices.GL2PrimeSums.sqSum x κ p‖ ^ 2) / (Formalism.HermitianLattices.GL2PrimeSums.PP m₀ a₀ X).card ≤ C * x * Real.log x := by
  intro hTZ hPage hZ eps he he'
  obtain ⟨x₁, C', c', hC', hc', hmu⟩ := GlobalTheory.T.squarefree_prime_sum_exceptional hTZ hPage hZ eps he he'
  obtain ⟨x₂, hcard⟩ := card_primes_residue_ge_rpow hTZ eps he he'
  obtain ⟨x₃, C, hcore⟩ :=
    GlobalTheory.meanSq_core sum_vonMangoldt_le_two_mul eps he (by linarith) C' c' hC' hc'
  refine ⟨max (max x₁ x₂) (max x₃ (Real.exp 1600)), C, ?_⟩
  intro x hx m₀ a₀ h8 hm hcop ha hpr X hX h1 h2 κ hκ1 hκm hκb
  simp only [max_le_iff] at hx
  obtain ⟨⟨hx1, hx2⟩, hx3, hx4⟩ := hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx4
  have h8' : 8 ≤ m₀ := Nat.le_of_dvd hm h8
  obtain ⟨nStar, hn⟩ := hmu x hx1 m₀ a₀ h8 hm hcop X hX h1 h2
  have hc := hcard x hx2 m₀ a₀ (by omega) hcop X hX h1 h2
  have hpos : (0 : ℝ) < (PP m₀ a₀ X).card := lt_of_lt_of_le (Real.rpow_pos_of_pos hX _) hc
  have hmem : ∀ q ∈ PP m₀ a₀ X, q.Prime ∧ q % 4 = 3 ∧ x ^ (400 : ℝ) < q := by
    intro q hq
    have h := (Finset.mem_filter.1 hq).2
    refine ⟨h.1, ?_, rpow_lt_of_mem_PP hx4 h8' hX h1 hq⟩
    have h4 : q ≡ a₀ [MOD 4] := h.2.of_dvd (Dvd.dvd.trans (by norm_num) h8)
    exact (show q % 4 = a₀ % 4 from h4).trans ha
  refine hcore x hx3 m₀ (PP m₀ a₀ X) κ nStar h8 hm hpr
    (Finset.card_pos.1 (by exact_mod_cast hpos)) hmem hκ1 hκm hκb ?_
  intro n n' hn1 hn2 _ _ hne1 hne2
  have hz : (0 : ℝ) ≤ x ^ (400 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
  obtain ⟨hn1a, hn1b⟩ := Finset.mem_Icc.1 hn1
  obtain ⟨hn2a, hn2b⟩ := Finset.mem_Icc.1 hn2
  have hn1c : (n : ℝ) ≤ x ^ (400 : ℝ) := (Nat.le_floor_iff hz).1 hn1b
  have hn2c : (n' : ℝ) ≤ x ^ (400 : ℝ) := (Nat.le_floor_iff hz).1 hn2b
  have hnn : 0 < n * n' := Nat.mul_pos hn1a hn2a
  have hsq : Squarefree (outPart m₀ (n * n')) := squarefree_prod_primeFactors_filter _ _
  have hs1 : 1 < outPart m₀ (n * n') := by
    have := hsq.ne_zero
    omega
  have hsle : (outPart m₀ (n * n') : ℝ) ≤ x ^ (800 : ℝ) := by
    have h3 : (outPart m₀ (n * n') : ℝ) ≤ (n : ℝ) * n' := by exact_mod_cast outPart_le_self m₀ _ hnn
    have h4 : x ^ (800 : ℝ) = x ^ (400 : ℝ) * x ^ (400 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    rw [h4]
    exact h3.trans (mul_le_mul hn1c hn2c (Nat.cast_nonneg _) hz)
  refine le_trans ?_ (hn _ hs1 hsq (outPart_coprime_modulus _ _) hsle hne2)
  rw [abs_div, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  refine abs_sum_jacobiSym_le_outPart m₀ a₀ (n * n') _ h8 hnn ?_
  intro q hq
  obtain ⟨hp, h4, hlt⟩ := hmem q hq
  refine ⟨h4, (Finset.mem_filter.1 hq).2.2, ?_⟩
  have hl : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ x ^ (400 : ℝ) → Nat.Coprime k q := fun k hk hk' =>
    (Nat.coprime_of_lt_prime (by omega) (by exact_mod_cast hk'.trans_lt hlt) hp).symm
  exact Nat.Coprime.mul_left (hl n hn1a hn1c) (hl n' hn2a hn2c)
end GlobalTheory.Mem.An
