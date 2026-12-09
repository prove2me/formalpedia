-- Prove2me | solution 1 for CanonicalStiefelLieSync.stiefel_complex_euclidean_cs_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:22:11.234933+00:00
-- url     : https://prove2.me/submissions/7c6955fd-271d-4635-b0cf-5ea1ad8fb8ff

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (d r C S F2 M : Int)
    (hCS : C * C + S * S ≤ r * F2) (h3r : 3 * r ≤ 2 * d) (hM : 0 < M) (hdiff : C < r * M) :
    let T2 := (4 * d - 2 * r) * (M * (r * M - C)) - r * (r * (M * M) - F2) -
              ((r * M) * (r * M) - C * C + S * S)
    T2 ≥ 2 * (2 * d - 3 * r) * (M * (r * M - C)) + 2 * ((r * M - C) * (r * M - C)) ∧ 0 < T2 := by
  have hident :
      (4 * d - 2 * r) * (M * (r * M - C)) - 2 * ((r * M) * (r * M) - C * C) =
      2 * (2 * d - 3 * r) * (M * (r * M - C)) + 2 * ((r * M - C) * (r * M - C)) :=
    expr4_eq_of_norm stC_cs_lhs stC_cs_rhs rfl d r C M
  have hrm : r * (r * (M * M) - F2) = (r * M) * (r * M) - r * F2 := by
    rw [Int.mul_sub]
    have h1 : r * (r * (M * M)) = (r * M) * (r * M) := by
      rw [← Int.mul_assoc r M M, Int.mul_comm r M, Int.mul_assoc M r M, ← Int.mul_assoc r M (r * M)]
      rw [Int.mul_comm r M]
    rw [h1]
  have hdel : 0 < r * M - C := by omega
  have hMdel : 0 ≤ M * (r * M - C) := Int.mul_nonneg (by omega) (by omega)
  have hlin : 0 ≤ 2 * (2 * d - 3 * r) * (M * (r * M - C)) :=
    Int.mul_nonneg (by omega) hMdel
  have hsq : 0 < (r * M - C) * (r * M - C) := Int.mul_pos hdel hdel
  dsimp only
  rw [hrm]
  exact ⟨by omega, by omega⟩
