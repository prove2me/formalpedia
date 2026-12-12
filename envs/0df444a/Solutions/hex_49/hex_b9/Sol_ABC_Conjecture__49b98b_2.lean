-- Prove2me | solution 2 for ABC_Conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-12T21:07:22.784505+00:00
-- url     : https://prove2.me/submissions/2c425438-364a-45ed-9836-cfeeea277abd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b6.hex_53.Thm_abc_conjecture

-- Set.Pairwise only constrains distinct elements. If a ≠ b, all three pairs are distinct
-- and coprime, so the triple lies in abc_conjecture's exceptional set. If a = b, then
-- c = 2a and Coprime a (2a) forces a = 1, giving the single triple (1, 1, 2).
-- radical is the same product as the target's radicalDM, so the types agree by unfolding.
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ({abc : ℕ × ℕ × ℕ |
        0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
        ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
        abc.1 + abc.2.1 = abc.2.2 ∧
        (radical (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + ε) < abc.2.2}).Finite := by
  have hfin := abc_conjecture ε hε
  refine (hfin.union (Set.finite_singleton (1, 1, 2))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hpw, hsum, hrad⟩
  dsimp only at ha hb hc hpw hsum hrad ⊢
  by_cases hab : a = b
  · subst hab
    subst hsum
    have hcop : Nat.Coprime a (a + a) := hpw (by simp) (by simp) (by omega)
    have ha1 : a = 1 := Nat.Coprime.eq_one_of_dvd hcop (dvd_add dvd_rfl dvd_rfl)
    subst ha1
    exact Or.inr rfl
  · have hac : a ≠ c := by omega
    have hbc : b ≠ c := by omega
    have h1 : Nat.Coprime a b := hpw (by simp) (by simp) hab
    have h2 : Nat.Coprime b c := hpw (by simp) (by simp) hbc
    have h3 : Nat.Coprime a c := hpw (by simp) (by simp) hac
    exact Or.inl ⟨ha, hb, hc, h1, h2, h3, hsum, hrad⟩
