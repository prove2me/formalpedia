-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForward_proof_9e976d16f87d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:13.230591+00:00
-- url     : https://prove2.me/submissions/a7e8666c-3a0a-4433-9734-33ec3022a239

import Mathlib
import Definitions.hex_e4.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDivPushForward
import Definitions.hex_47.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsContractRelDimLe
import Definitions.hex_ca.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDivPushForwardLocal
import Definitions.hex_52.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivCycleSupport
import Definitions.hex_c3.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFDegree
import Definitions.hex_93.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPushForward
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_35.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomog_rename_fd9a6cb3fd55
import Theorems.hex_f8.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiProjPrime_contractPrime_7e3d9fd91401


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FieldNumbers
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.FieldNumbers
namespace DivPushForward
theorem _root_.solution (hC : ContractRelDimLe.Statement.{u})
    (hL : DivPushForwardLocal.Statement.{u}) : DivPushForward.Statement.{u} := by
  classical
  intro F _ K K' _ _ _ _ j ι' _ P' hP' n hdim hdimP c a ha haP N' N h1 h2
  have := hP'.isPrime
  have hP := isMultiProjPrime_contractPrime j ι' hP'
  have hsup' := DivCycleSupport.proof F K' ι' P' hP' n hdim _ (rename (blockIncl j ι') a)
    (isMultiHomog_rename j ι' ha) haP
  have hsup := DivCycleSupport.proof F K _ _ hP n hdimP c a ha haP
  set D' := divCycle P' (rename (blockIncl j ι') a) with hD'
  set D := divCycle (contractPrime j P') a with hD
  have hfin : (Function.support D').Finite := by
    refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _
      (P' ⊔ Ideal.span {rename (blockIncl j ι') a})).subset fun W' hW' => ?_
    by_contra h
    exact hW' (by rw [hD', divCycle, dif_neg (fun h' => h h'.1)])

  let rd : Ideal (MRing ι' F) → ℤ := fun W' =>
    if h : W'.IsPrime then haveI := h; (relDeg j W' : ℤ) else 0
  let M : Ideal (MRing (fun k => ι' (j k)) F) → Ideal (MRing ι' F) → ℤ := fun W W' =>
    if contractPrime j W' = W ∧ relDim W = (n : ℕ) then rd W' else 0
  have hM0 : ∀ W W', ¬ (contractPrime j W' = W ∧ relDim W = (n : ℕ)) → M W W' = 0 :=
    fun _ _ h => if_neg h
  have hM1 : ∀ (W : Ideal (MRing (fun k => ι' (j k)) F)) (W' : Ideal (MRing ι' F)) [hW' : W'.IsPrime], contractPrime j W' = W → relDim W = (n : ℕ) →
      M W W' = (relDeg j W' : ℤ) :=
    fun _ _ hW' hc hd => (if_pos ⟨hc, hd⟩).trans (dif_pos hW')

  have step1 : ∀ W', D' W' * N' W' = ∑ᶠ W, D' W' * M W W' * N W := by
    intro W'
    by_cases h0 : D' W' = 0
    · simp [h0]
    obtain ⟨hW', hdW'⟩ := hsup' W' h0
    rw [finsum_eq_single _ (contractPrime j W') (fun W hW => by
      rw [hM0 W W' (fun h => hW h.1.symm), mul_zero, zero_mul])]
    have hle := hC F K K' j ι' W' hW'
    rw [hdW'] at hle
    rcases hle.lt_or_eq with hlt | heq
    · rw [h2 W' hW' hdW' hlt]
      rw [hM0 _ W' (fun h => (ne_of_lt hlt) h.2), mul_zero, zero_mul]
    · rw [h1 W' hW' hdW' heq]
      rw [@hM1 _ W' hW'.isPrime rfl heq]
      ring

  have step2 : ∀ W, ∑ᶠ W', D' W' * M W W' = relDeg j P' * D W := by
    intro W
    by_cases hW : IsMultiProjPrime W ∧ relDim W = (n : ℕ)
    · exact hL F K K' j ι' P' hP' n hdim hdimP c a ha haP W hW.1 hW.2 (M W)
        (fun W' hW' hc => @hM1 W W' hW'.isPrime hc hW.2)
        (fun W' hc => hM0 W W' (fun h => hc h.1))
    · have hDW : D W = 0 := by
        by_contra h
        exact hW (hsup W h)
      rw [hDW, mul_zero]
      refine (finsum_congr fun W' => ?_).trans finsum_zero
      by_cases h0 : D' W' = 0
      · rw [h0, zero_mul]
      by_cases hc : contractPrime j W' = W ∧ relDim W = (n : ℕ)
      · exact absurd ⟨hc.1 ▸ isMultiProjPrime_contractPrime j ι' (hsup' W' h0).1, hc.2⟩ hW
      · rw [hM0 W W' hc, mul_zero]

  set s := hfin.toFinset
  set t := s.image (contractPrime j)
  have hsub : ∀ W', D' W' ≠ 0 → W' ∈ s := fun W' h => hfin.mem_toFinset.2 h
  have hzero : ∀ W' W, W' ∉ s ∨ W ∉ t → D' W' * M W W' * N W = 0 := by
    rintro W' W (h | h)
    · rw [show D' W' = 0 by by_contra h'; exact h (hsub W' h'), zero_mul, zero_mul]
    · by_cases h0 : D' W' = 0
      · rw [h0, zero_mul, zero_mul]
      have hc : ¬ (contractPrime j W' = W ∧ relDim W = (n : ℕ)) := fun hc =>
        h (Finset.mem_image.2 ⟨W', hsub W' h0, hc.1⟩)
      rw [hM0 W W' hc, mul_zero, zero_mul]
  have swap : ∑ᶠ W', ∑ᶠ W, D' W' * M W W' * N W = ∑ᶠ W, ∑ᶠ W', D' W' * M W W' * N W := by
    rw [finsum_congr fun W' => finsum_eq_sum_of_support_subset _ (s := t) fun W hW => by
        by_contra h; exact hW (hzero W' W (Or.inr h)),
      finsum_congr fun W => finsum_eq_sum_of_support_subset _ (s := s) fun W' hW' => by
        by_contra h; exact hW' (hzero W' W (Or.inl h)),
      finsum_eq_sum_of_support_subset _ (s := s) fun W' hW' => by
        by_contra h; exact hW' (Finset.sum_eq_zero fun W _ => hzero W' W (Or.inl h)),
      finsum_eq_sum_of_support_subset _ (s := t) fun W hW => by
        by_contra h; exact hW (Finset.sum_eq_zero fun W' _ => hzero W' W (Or.inr h)),
      Finset.sum_comm]
  calc cycEval N' D' = ∑ᶠ W', D' W' * N' W' := rfl
    _ = ∑ᶠ W', ∑ᶠ W, D' W' * M W W' * N W := finsum_congr step1
    _ = ∑ᶠ W, ∑ᶠ W', D' W' * M W W' * N W := swap
    _ = ∑ᶠ W, (∑ᶠ W', D' W' * M W W') * N W := finsum_congr fun W => (finsum_mul _ _).symm
    _ = ∑ᶠ W, (relDeg j P' : ℤ) * (D W * N W) := finsum_congr fun W => by rw [step2]; ring
    _ = relDeg j P' * cycEval N D := (mul_finsum _ _).symm
end DivPushForward
end GroundTheory.Heights₂.Heights.FieldNumbers
