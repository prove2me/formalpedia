-- Prove2me | solution 1 for GlobalTheory.Mem.An.abs_sum_jacobiSym_le_outPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:20:30.498834+00:00
-- url     : https://prove2.me/submissions/b1dbfa59-8f0b-4e8b-9ac9-aa6bb2beaac8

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
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_Mem_An_inPart_dvd_modulus
import Theorems.hex_b9.hex_3e.Thm_GlobalTheory_Mem_An_outPart_coprime_modulus
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f1.hex_1d.Thm_GlobalTheory_jacobiInOut
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_jacobiSym_const_on_class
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
theorem _root_.solution (m₀ a₀ m : ℕ) (S : Finset ℕ) (h8 : 8 ∣ m₀) (hm : 0 < m)
    (hS : ∀ q ∈ S, q % 4 = 3 ∧ q ≡ a₀ [MOD m₀] ∧ Nat.Coprime m q) :
    |∑ q ∈ S, (jacobiSym (m : ℤ) q : ℝ)| ≤ |∑ q ∈ S, (jacobiSym (q : ℤ) (outPart m₀ m) : ℝ)| := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp
  have hodd : ∀ q ∈ S, Odd q := fun q hq => by
    have := (hS q hq).1
    rw [Nat.odd_iff]; omega
  have hs : Odd (outPart m₀ m) := by
    have h2 : Nat.Coprime (outPart m₀ m) 2 :=
      (outPart_coprime_modulus m₀ m).coprime_dvd_right (Dvd.dvd.trans (by norm_num) h8)
    exact Nat.coprime_two_right.1 h2
  have key : ∀ q ∈ S, jacobiSym (m : ℤ) q =
      (jacobiSym (inPart m₀ m : ℤ) q₀ * (-1) ^ (outPart m₀ m / 2)) * jacobiSym (q : ℤ) (outPart m₀ m) := by
    intro q hq
    obtain ⟨h4, hc, hcop⟩ := hS q hq
    rw [GlobalTheory.jacobiInOut m₀ m q hm hcop,
      GlobalTheory.jacobiSym_const_on_class m₀ (inPart m₀ m) q q₀ h8 (inPart_dvd_modulus m₀ m)
        (squarefree_prod_primeFactors_filter _ _) (hodd q hq) (hodd q₀ hq₀) (hc.trans (hS q₀ hq₀).2.1.symm),
      jacobiSym.quadratic_reciprocity hs (hodd q hq), mul_comm (outPart m₀ m / 2), pow_mul,
      Odd.neg_one_pow (show Odd (q / 2) by rw [Nat.odd_iff]; omega), mul_assoc]
  rw [Finset.sum_congr rfl (fun q hq => by rw [key q hq, Int.cast_mul]), ← Finset.mul_sum, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  push_cast
  rw [abs_mul, abs_neg_one_pow, mul_one]
  rcases jacobiSym.trichotomy (inPart m₀ m : ℤ) q₀ with h | h | h <;> simp [h]
end GlobalTheory.Mem.An
