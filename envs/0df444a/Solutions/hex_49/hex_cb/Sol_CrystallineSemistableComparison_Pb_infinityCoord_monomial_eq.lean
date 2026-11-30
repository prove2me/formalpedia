-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.infinityCoord_monomial_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:27:39.953544+00:00
-- url     : https://prove2.me/submissions/58db20c6-e47d-4f7c-b00d-7a172c1a3098

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c1.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_InfinityCoordAlgebraicIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (N : ℕ) (α : Fin (n + 1) → ℕ) (hα : ∑ i, α i ≤ N) :
    (t 0 : R) ^ N * ∏ i, (u0 t i : R) ^ α i =
      ∏ i, (t i : R) ^ (Fin.cons (N - ∑ i, α i) (fun j => α j.succ) : Fin (n + 1) → ℕ) i := by
  have huv : (t 0 : R) * (((t 0)⁻¹ : Rˣ) : R) = 1 := (t 0).mul_inv
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [u0, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, Units.val_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_succ] at hα ⊢
  obtain ⟨k, hk⟩ : ∃ k, N = k + α 0 + ∑ j : Fin n, α j.succ := ⟨N - (α 0 + ∑ j : Fin n, α j.succ), by omega⟩
  have hk' : N - (α 0 + ∑ j : Fin n, α j.succ) = k := by omega
  rw [hk', hk]
  calc (t 0 : R) ^ (k + α 0 + ∑ j : Fin n, α j.succ) *
        ((((t 0)⁻¹ : Rˣ) : R) ^ α 0 * ((∏ j : Fin n, (t j.succ : R) ^ α j.succ) *
          (((t 0)⁻¹ : Rˣ) : R) ^ ∑ j : Fin n, α j.succ))
      = (t 0 : R) ^ k * (∏ j : Fin n, (t j.succ : R) ^ α j.succ) *
          ((t 0 : R) * (((t 0)⁻¹ : Rˣ) : R)) ^ α 0 *
          ((t 0 : R) * (((t 0)⁻¹ : Rˣ) : R)) ^ ∑ j : Fin n, α j.succ := by ring
    _ = _ := by rw [huv, one_pow, one_pow, mul_one, mul_one]
end CrystallineSemistableComparison.Pb
