-- Prove2me | solution 1 for GlobalTheory.TriangularityLowCoeff.exists_mul_coeff_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T22:05:15.094663+00:00
-- url     : https://prove2.me/submissions/ad325499-5136-4306-93cc-cb2305d51698

import Mathlib
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAnnihilatedOfAevalMemKerPow
import Theorems.hex_21.hex_fc.Thm_GlobalTheory_TriangularityLowCoeff_degree_expOf
import Theorems.hex_df.hex_b6.Thm_GlobalTheory_TriangularityLowCoeff_expOf_toList
import Theorems.hex_fd.hex_60.Thm_GlobalTheory_TriangularityLowCoeff_fac_dvd
import Theorems.hex_72.hex_05.Thm_GlobalTheory_TriangularityLowCoeff_iterDer_mem
import Theorems.hex_c2.hex_18.Thm_GlobalTheory_TriangularityLowCoeff_coeff_iterPD
import Theorems.hex_20.hex_f5.Thm_GlobalTheory_TriangularityLowCoeff_eval_iterDer_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.TriangularityLowCoeff
open MvPolynomial
namespace GlobalTheory.TriangularityLowCoeff
theorem _root_.solution (d N : ℕ) : ∃ K : ℕ, 0 < K ∧ ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
    (ε : B →ₐ[R] R) (y : Fin d → B) (D : Fin d → Derivation R B B), (∀ i, ε (y i) = 0) →
    (∀ i j, ε (D i (y j)) = if i = j then 1 else 0) → ∀ P : MvPolynomial (Fin d) R,
    (∀ α : Fin d →₀ ℕ, N ≤ α.degree → MvPolynomial.coeff α P = 0) →
    MvPolynomial.aeval y P ∈ RingHom.ker ε ^ N → ∀ α, (K : R) * MvPolynomial.coeff α P = 0 := by
  refine ⟨(N.factorial ^ N) ^ N, by positivity, ?_⟩
  intro R B _ _ _ ε y D hy hD P hhi hP
  set c : ℕ := N.factorial ^ N with hc
  have claim : ∀ k, k ≤ N → ∀ α : Fin d →₀ ℕ, α.degree < k → ((c ^ k : ℕ) : R) * coeff α P = 0 := by
    intro k
    induction k with
    | zero => intro _ α h; omega
    | succ k ih =>
      intro hk α hα
      rcases Nat.lt_or_ge α.degree k with h | h
      · rw [pow_succ, Nat.cast_mul, mul_comm ((c ^ k : ℕ) : R), mul_assoc, ih (by omega) α h, mul_zero]
      · have hdeg : α.degree = k := by omega
        set L := (Finsupp.toMultiset α).toList
        have hL : expOf L = α := expOf_toList α
        have hlen : L.length = k := by rw [← degree_expOf, hL, hdeg]
        set P' := C ((c ^ k : ℕ) : R) * P
        have hP'1 : P' ∈ idealOfVars (Fin d) R ^ L.length := by
          rw [mem_pow_idealOfVars_iff', hlen]
          intro β hβ
          rw [coeff_C_mul, ih (by omega) β hβ]
        have hP'2 : aeval y P' ∈ RingHom.ker ε ^ (L.length + 1) := by
          rw [map_mul]
          refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) hP)
        have e1 := eval_iterDer_aeval ε y D hy hD L P' hP'1
        have e2 := iterDer_mem D (RingHom.ker ε) L 1 _ hP'2
        rw [pow_one, RingHom.mem_ker, e1, coeff_iterPD, zero_add, hL, coeff_C_mul] at e2
        obtain ⟨g, hg⟩ : fac L 0 ∣ c := by
          refine (fac_dvd L).trans ?_
          rw [hc, hlen]
          exact (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega)) k).trans
            (pow_dvd_pow _ (by omega))
        have hg' : (c : R) = (fac L 0 : R) * (g : R) := by rw [hg, Nat.cast_mul]
        push_cast at e2
        calc ((c ^ (k + 1) : ℕ) : R) * coeff α P = (c : R) ^ k * (c : R) * coeff α P := by
              push_cast; ring
          _ = (c : R) ^ k * ((fac L 0 : R) * (g : R)) * coeff α P := by rw [← hg']
          _ = ((c : R) ^ k * coeff α P * (fac L 0 : R)) * g := by ring
          _ = 0 := by rw [e2, zero_mul]
  intro α
  rcases Nat.lt_or_ge α.degree N with h | h
  · exact claim N le_rfl α h
  · rw [hhi α h, mul_zero]
end GlobalTheory.TriangularityLowCoeff
