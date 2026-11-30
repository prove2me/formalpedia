-- Prove2me | solution 1 for DetStreamClique.MaxClique.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:19:18.670144+00:00
-- url     : https://prove2.me/submissions/618ce423-964a-4822-bd00-83b2fa3e3e82

import Mathlib

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.Aux_F2

lemma line_unique (q : ℕ) (hq : q.Prime) (a c a' c' x y : ℕ) (ha : a < q) (hc : c < q)
    (ha' : a' < q) (hc' : c' < q) (hx : x < q) (hy : y < q) (hxy : x ≠ y)
    (h1 : (a * x + c) % q = (a' * x + c') % q) (h2 : (a * y + c) % q = (a' * y + c') % q) :
    a = a' ∧ c = c' := by
  have := Fact.mk hq
  have e1 : ((a * x + c : ℕ) : ZMod q) = ((a' * x + c' : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 h1
  have e2 : ((a * y + c : ℕ) : ZMod q) = ((a' * y + c' : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 h2
  push_cast at e1 e2
  have hxy' : ((x : ℕ) : ZMod q) - (y : ZMod q) ≠ 0 := by
    intro h
    apply hxy
    have h' : ((x : ℕ) : ZMod q) = (y : ZMod q) := sub_eq_zero.1 h
    have := congrArg ZMod.val h'
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at this
  have hA : ((a : ℕ) : ZMod q) = (a' : ZMod q) := by
    have h : ((a : ZMod q) - a') * ((x : ZMod q) - y) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hxy'
  have hC : ((c : ℕ) : ZMod q) = (c' : ZMod q) := by
    rw [hA] at e1; linear_combination e1
  have h3 := congrArg ZMod.val hA
  have h4 := congrArg ZMod.val hC
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt ha'] at h3
  rw [ZMod.val_natCast_of_lt hc, ZMod.val_natCast_of_lt hc'] at h4
  exact ⟨h3, h4⟩

lemma enc_eq (q x y r s : ℕ) (hq : 0 < q) (hr : r < q) (hs : s < q)
    (h : q * x + r = q * y + s) : x = y ∧ r = s := by
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div hq, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at h1 h2
  exact ⟨by simpa using h1, h2⟩

/-- The point `(x, a x + c)` of the `m × q` grid, encoded in `Fin n`. -/
def emb (n m q : ℕ) (hq : 0 < q) (hmq : m * q ≤ n) (a c : ℕ) : Fin m ↪ Fin n where
  toFun x := ⟨q * x.val + (a * x.val + c) % q, by
    have h1 := Nat.mod_lt (a * x.val + c) hq
    have h2 : q * (x.val + 1) ≤ q * m := Nat.mul_le_mul_left _ x.isLt
    nlinarith⟩
  inj' := by
    intro x y hxy
    simp only [Fin.mk.injEq] at hxy
    exact Fin.ext (enc_eq q _ _ _ _ hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) hxy).1

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ b : ℝ, 1 ≤ b →
        b ≤ Real.sqrt (n : ℝ) / 36 →
        (∃ r : ℕ, (r : ℝ) = 18 * b) →
        ∃ (ℓ : ℕ) (B : Fin ℓ → Finset (Fin n)),
          (∀ i, ((B i).card : ℝ) = 18 * b) ∧
          (∀ i j, i ≠ j → ((B i) ∩ (B j)).card ≤ 1) ∧
          c * (n : ℝ)^2 / b^2 ≤ (ℓ : ℝ) ∧
          (ℓ : ℝ) ≤ C * (n : ℝ)^2 / b^2 := by
  refine ⟨1 / 1296, 1, by norm_num, by norm_num, 2, le_refl _, ?_⟩
  intro n _hn b hb hbn ⟨m, hm⟩
  have hm18 : (18 : ℝ) ≤ m := by linarith
  have hm1 : 18 ≤ m := by exact_mod_cast hm18
  have hsq : (2 * m : ℝ) ≤ Real.sqrt n := by linarith
  have h4 : 4 * m * m ≤ n := by
    have h := pow_le_pow_left₀ (by positivity) hsq 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h
    have : ((4 * m * m : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  have h2m : 0 < 2 * m := by omega
  set k := n / (2 * m) with hk
  have hk2m : 2 * m ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le h2m]; nlinarith
  obtain ⟨q, hqp, hkq, hq2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hq0 : 0 < q := hqp.pos
  have hmq : m < q := by omega
  have hmqn : m * q ≤ n := by
    calc m * q ≤ m * (2 * k) := Nat.mul_le_mul_left _ hq2k
      _ = (2 * m) * (n / (2 * m)) := by rw [hk]; ring
      _ ≤ n := Nat.mul_div_le n (2 * m)
  have hnq : n < 2 * m * q := by
    have h := Nat.lt_mul_div_succ n h2m
    have : 2 * m * (n / (2 * m) + 1) ≤ 2 * m * q := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨q * q, fun i => (Finset.univ : Finset (Fin m)).map
    (emb n m q hq0 hmqn (i.val / q) (i.val % q)), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hm]
  · intro i j hij
    rw [Finset.card_le_one]
    intro p hp p' hp'
    by_contra hne
    simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and] at hp hp'
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hp
    obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := hp'
    have hxy := congrArg Fin.val (hx.trans hy.symm)
    have hxy' := congrArg Fin.val (hx'.trans hy'.symm)
    simp only [emb] at hxy hxy'
    obtain ⟨e1, r1⟩ := enc_eq q _ _ _ _ hq0 (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0) hxy
    obtain ⟨e2, r2⟩ := enc_eq q _ _ _ _ hq0 (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0) hxy'
    have hxx : x.val ≠ x'.val := by
      intro h
      apply hne
      rw [← hx, ← hx', Fin.ext h]
    rw [← e1] at r1
    rw [← e2] at r2
    have hiq : i.val / q < q := by
      rw [Nat.div_lt_iff_lt_mul hq0]; exact i.isLt
    have hjq : j.val / q < q := by
      rw [Nat.div_lt_iff_lt_mul hq0]; exact j.isLt
    obtain ⟨ha, hc⟩ := line_unique q hqp _ _ _ _ _ _ hiq (Nat.mod_lt _ hq0) hjq
      (Nat.mod_lt _ hq0) (by omega) (by omega) hxx r1 r2
    apply hij
    apply Fin.ext
    rw [← Nat.div_add_mod i.val q, ← Nat.div_add_mod j.val q, ha, hc]
  · have hb' : b = (m : ℝ) / 18 := by linarith
    subst hb'
    have hmpos : (0 : ℝ) < m := by linarith
    have hn : (n : ℝ) ≤ 2 * m * q := by exact_mod_cast hnq.le
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (n : ℝ) ^ 2 ≤ (2 * m * q) ^ 2 := pow_le_pow_left₀ hn0 hn 2
    nlinarith
  · have hb' : b = (m : ℝ) / 18 := by linarith
    subst hb'
    have hmpos : (0 : ℝ) < m := by linarith
    have hn : (m : ℝ) * q ≤ n := by exact_mod_cast hmqn
    have hq0' : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have : ((m : ℝ) * q) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
    nlinarith

end DetStreamClique.MaxClique.Aux_F2

open DetStreamClique.MaxClique.Aux_F2 in
theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ b : ℝ, 1 ≤ b →
        b ≤ Real.sqrt (n : ℝ) / 36 →
        (∃ r : ℕ, (r : ℝ) = 18 * b) →
        ∃ (ℓ : ℕ) (B : Fin ℓ → Finset (Fin n)),
          (∀ i, ((B i).card : ℝ) = 18 * b) ∧
          (∀ i j, i ≠ j → ((B i) ∩ (B j)).card ≤ 1) ∧
          c * (n : ℝ)^2 / b^2 ≤ (ℓ : ℝ) ∧
          (ℓ : ℝ) ≤ C * (n : ℝ)^2 / b^2 := main
