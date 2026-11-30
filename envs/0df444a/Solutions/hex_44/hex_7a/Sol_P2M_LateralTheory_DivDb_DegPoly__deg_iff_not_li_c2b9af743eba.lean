-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DegPoly__deg_iff_not_li_c2b9af743eba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:51:13.857638+00:00
-- url     : https://prove2.me/submissions/7e2906db-324c-4eaf-b6a5-b94a07280d56

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegPoly₂
namespace LateralTheory.DivDb.DegPoly₂
theorem _root_.solution {F : Type} [Field F] {N n : ℕ} (x : Mat F N) :
    Deg n x ↔ ¬ LinearIndependent F (fun (b : Fin (n+1)) (p : Fin N × Fin N) => (x ^ (b : ℕ)) p.1 p.2) := by
  classical
  rw [Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨q, hq0, hqd, hqx⟩
    refine ⟨fun b => q.coeff b, ?_, ?_⟩
    · have h1 : q = ∑ i ∈ Finset.range (n+1), Polynomial.monomial i (q.coeff i) :=
        q.as_sum_range' (n+1) (by omega)
      have h2 : Polynomial.aeval x q = ∑ b : Fin (n+1), q.coeff b • x ^ (b : ℕ) := by
        conv_lhs => rw [h1]
        rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun i => Polynomial.aeval x (Polynomial.monomial i (q.coeff i)))]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Polynomial.aeval_monomial, Algebra.smul_def]
      rw [h2] at hqx
      funext p
      have := congrArg (fun M : Mat F N => M p.1 p.2) hqx
      simpa [Matrix.sum_apply, Finset.sum_apply] using this
    · by_contra hall
      push Not at hall
      apply hq0
      ext i
      by_cases hi : i < n + 1
      · simpa using hall ⟨i, hi⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  · rintro ⟨g, hg, i, hi⟩
    refine ⟨∑ b : Fin (n+1), Polynomial.monomial (b : ℕ) (g b), ?_, ?_, ?_⟩
    · intro h0
      apply hi
      have := congrArg (fun q => Polynomial.coeff q (i : ℕ)) h0
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single i] at this
      · simpa using this
      · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h)
      · simp
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro b _
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · rw [map_sum]
      ext j k
      have := congrFun hg (j, k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Polynomial.aeval_monomial, Matrix.sum_apply, Matrix.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul]
end LateralTheory.DivDb.DegPoly₂
