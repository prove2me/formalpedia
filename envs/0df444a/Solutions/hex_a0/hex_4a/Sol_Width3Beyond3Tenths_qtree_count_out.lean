-- Prove2me | solution 1 for Width3Beyond3Tenths.qtree_count_out
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:29:56.760346+00:00
-- url     : https://prove2.me/submissions/d2df96c2-cfc7-451b-9710-89fc2aa5198b

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_23.hex_7d.Thm_Width3Beyond3Tenths_countCovering_append

open Width3Beyond3Tenths

theorem solution (t : QTree) :
    ∀ u0 u1 v0 v1 x y, qtreeValid t u0 u1 v0 v1 = true →
    (x < u0 ∨ u1 ≤ x ∨ y < v0 ∨ v1 ≤ y) → countCovering x y (qtreeLeaves t) = 0 := by
  induction t with
  | leaf a b c d =>
    intro u0 u1 v0 v1 x y hv hout
    simp only [qtreeValid, Bool.and_eq_true, beq_iff_eq] at hv
    cases hv with | intro h1 h4 =>
    cases h1 with | intro h2 h3 =>
    cases h2 with | intro ha hb =>
    subst a; subst b; subst c; subst d
    simp only [qtreeLeaves, countCovering, Nat.add_zero]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases hcond with | intro hc1 hy1 =>
      cases hc1 with | intro hc2 hy0 =>
      cases hc2 with | intro hx0 hx1 =>
      cases hout with
      | inl h => omega
      | inr h => cases h with
        | inl h => omega
        | inr h => cases h with
          | inl h => omega
          | inr h => omega
    · rfl
  | split a m b c n d q00 q10 q01 q11 ih00 ih10 ih01 ih11 =>
    intro u0 u1 v0 v1 x y hv hout
    simp only [qtreeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    cases hv with | intro p11 h11 =>
    cases p11 with | intro p10 h01 =>
    cases p10 with | intro p9 h10 =>
    cases p9 with | intro p8 h00 =>
    cases p8 with | intro p7 hnv =>
    cases p7 with | intro p6 hvn =>
    cases p6 with | intro p5 hmu =>
    cases p5 with | intro p4 hum =>
    cases p4 with | intro p3 hd =>
    cases p3 with | intro p2 hc =>
    cases p2 with | intro ha hb =>
    subst a; subst b; subst c; subst d
    simp only [qtreeLeaves, countCovering_append]
    have hsub : ∀ p0 p1 q0 q1, u0 ≤ p0 → p1 ≤ u1 → v0 ≤ q0 → q1 ≤ v1 →
        x < p0 ∨ p1 ≤ x ∨ y < q0 ∨ q1 ≤ y := by
      intro p0 p1 q0 q1 hp0 hp1 hq0 hq1
      cases hout with
      | inl h => exact Or.inl (by omega)
      | inr h => cases h with
        | inl h => exact Or.inr (Or.inl (by omega))
        | inr h => cases h with
          | inl h => exact Or.inr (Or.inr (Or.inl (by omega)))
          | inr h => exact Or.inr (Or.inr (Or.inr (by omega)))
    rw [ih00 u0 m v0 n x y h00 (hsub u0 m v0 n (Nat.le_refl _) hmu (Nat.le_refl _) hnv),
        ih10 m u1 v0 n x y h10 (hsub m u1 v0 n hum (Nat.le_refl _) (Nat.le_refl _) hnv),
        ih01 u0 m n v1 x y h01 (hsub u0 m n v1 (Nat.le_refl _) hmu hvn (Nat.le_refl _)),
        ih11 m u1 n v1 x y h11 (hsub m u1 n v1 hum (Nat.le_refl _) hvn (Nat.le_refl _))]
