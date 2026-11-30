-- Prove2me | solution 1 for GlobalTheory.HkInv.reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:24.988335+00:00
-- url     : https://prove2.me/submissions/28dab059-5f78-4405-917a-53b296755e10

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_eb.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperTriangularMulEqMulUpperTriangularGamma1InteStatement
import Definitions.hex_3a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperMulEqMulDiamondDiagGamma1InterGamma0Statement
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondDiagMulEqMulOfDvdLowerLeftGamma1InterGammStatement
import Definitions.hex_82.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondDiagMulEqMulUpperTriangularOfNotDvdLowerLStatement
import Definitions.hex_e1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesCosetsDistinctStatement
import Definitions.hex_43.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTSlashInvariant
import Theorems.hex_6d.hex_65.Thm_GlobalTheory_T_diamond_diag_mul_eq_mul_of_dvd_lowerLeft_gamma1InterGamma0
import Theorems.hex_da.hex_77.Thm_GlobalTheory_T_diamond_diag_mul_eq_mul_upperTriangular_of_not_dvd_lowerLeft
import Theorems.hex_22.hex_75.Thm_GlobalTheory_T_upperTriangular_mul_eq_mul_upperTriangular_gamma1InterGamma0
import Theorems.hex_30.hex_31.Thm_GlobalTheory_T_upper_mul_eq_mul_diamond_diag_gamma1InterGamma0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HkInv
open GlobalTheory.HeckeFamilyMatrices
namespace GlobalTheory.HkInv
theorem _root_.solution (N l q : ℕ) (σ γ : SL(2, ℤ)) (hq : q.Prime) (hqN : ¬ q ∣ N * l) (hσ : GlobalTheory.Hk.IsDia N l q σ)
    (hγ : γ ∈ GlobalTheory.Hk.lev N l) (i : Fin (q + 1)) :
    ∃ i' : Fin (q + 1), ∃ γ' ∈ GlobalTheory.Hk.lev N l, tqFam q σ i * mat γ = mat γ' * tqFam q σ i' := by
  by_cases hi : (i : ℕ) < q
  · have e : tqFam q σ i = !![(1 : ℤ), ((i : ℕ) : ℤ); 0, (q : ℤ)] := by rw [tqFam, if_pos hi]
    rw [e]
    by_cases hd : (q : ℤ) ∣ mat γ 0 0 + ((i : ℕ) : ℤ) * mat γ 1 0
    · obtain ⟨γ', h1, h2⟩ := GlobalTheory.T.upper_mul_eq_mul_diamond_diag_gamma1InterGamma0 N l q i σ γ hq hqN hσ hi hγ hd
      refine ⟨Fin.last q, γ', h1, ?_⟩
      rw [h2, tqFam, if_neg (by simp)]
    · obtain ⟨j', hj', γ', h1, h2⟩ := GlobalTheory.T.upperTriangular_mul_eq_mul_upperTriangular_gamma1InterGamma0 N l q i γ hq hqN hi hγ hd
      refine ⟨⟨j', by omega⟩, γ', h1, ?_⟩
      rw [h2, tqFam, if_pos (by simpa using hj')]
  · have e : tqFam q σ i = mat σ * dg q 1 := by rw [tqFam, if_neg hi]
    rw [e]
    by_cases hd : (q : ℤ) ∣ mat γ 1 0
    · obtain ⟨γ', h1, h2⟩ := GlobalTheory.T.diamond_diag_mul_eq_mul_of_dvd_lowerLeft_gamma1InterGamma0 N l q σ γ hq hqN hσ hγ hd
      refine ⟨Fin.last q, γ', h1, ?_⟩
      rw [h2, tqFam, if_neg (by simp)]
    · obtain ⟨j', hj', γ', h1, h2⟩ := GlobalTheory.T.diamond_diag_mul_eq_mul_upperTriangular_of_not_dvd_lowerLeft N l q σ γ hq hqN hσ hγ hd
      refine ⟨⟨j', by omega⟩, γ', h1, ?_⟩
      rw [h2, tqFam, if_pos (by simpa using hj')]
end GlobalTheory.HkInv
