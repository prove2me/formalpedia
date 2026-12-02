-- Prove2me | solution 1 for KumthekarGasarch2026.theorem_3_1_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:19:05.330228+00:00
-- url     : https://prove2.me/submissions/34fac37e-6c75-48f8-93d7-6f388853bfea

import Mathlib
import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs

namespace RadoLib

open KumthekarGasarch2026

section
variable {a : ℕ} {P : ℕ → ℕ} {N : ℕ} {f : ℕ → Bool}

/-- No-solution consequence: if `x = y + a P z` in range and `f x = f y`, then `f z ≠ f y`. -/
theorem ne_root (hno : ¬ HasMonoSol a P N f) {x y z : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hx : x ≤ N) (hzN : z ≤ N) (he : x = y + a * P z) (hxy : f x = f y) : f y ≠ f z :=
  fun h => hno ⟨x, y, z, hy, hz, hx, hzN, he, hxy, h⟩

/-- Step 1 (odd cycle on `u_i = 1 + i a`): the roots `1` and `h` have the same colour. -/
theorem same_colour_one_h (hno : ¬ HasMonoSol a P N f) (hP1 : P 1 = 1)
    {h H : ℕ} (hH : P h = H) (hHev : Even H) (hHpos : 0 < H) (h1 : 1 ≤ h) (hhN : h ≤ N)
    (hN : 1 + 2 * H * a ≤ N) : f 1 = f h := by
  by_contra hne
  set u : ℕ → ℕ := fun i => 1 + i * a with hu
  have hu_le : ∀ i, i ≤ 2 * H → u i ≤ N := fun i hi => by
    simp only [hu]; nlinarith
  -- consecutive entries are not both coloured like `1`
  have cons : ∀ i, i + 1 ≤ 2 * H → f (u i) = f 1 → f (u (i + 1)) ≠ f 1 := by
    intro i hi hci hci1
    have hx : u (i + 1) = u i + a * P 1 := by simp only [hu, hP1]; ring
    exact ne_root hno (by simp [hu]) le_rfl (hu_le _ hi) (by omega) hx (by rw [hci1, hci]) hci
  -- an entry not coloured like `1` forces the entry `H` later to be coloured like `1`
  have jump : ∀ i, i + H ≤ 2 * H → f (u i) ≠ f 1 → f (u (i + H)) = f 1 := by
    intro i hi hci
    by_contra hcj
    have hfi : f (u i) = f h := by
      cases h1' : f (u i) <;> cases h2' : f 1 <;> cases h3' : f h <;> simp_all
    have hfj : f (u (i + H)) = f h := by
      cases h1' : f (u (i + H)) <;> cases h2' : f 1 <;> cases h3' : f h <;> simp_all
    have hx : u (i + H) = u i + a * P h := by simp only [hu, hH]; ring
    exact ne_root hno (by simp [hu]) h1 (hu_le _ hi) hhN hx (by rw [hfj, hfi]) (by rw [hfi])
  -- the contrapositive of `jump`
  have back : ∀ i, i + H ≤ 2 * H → f (u (i + H)) ≠ f 1 → f (u i) = f 1 := by
    intro i hi h' ; by_contra hc; exact h' (jump i hi hc)
  have u0 : f (u 0) = f 1 := by simp [hu]
  have u1 : f (u 1) ≠ f 1 := by simpa using cons 0 (by omega) u0
  -- induction: odd positions are not coloured like `1`, even positions are
  have key : ∀ k, 2 * k + 2 ≤ H → f (u (2 * k + 1)) ≠ f 1 ∧ f (u (2 * k + 2)) = f 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨u1, ?_⟩
      have a1 := jump 1 (by omega) u1
      have a2 := cons (1 + H) (by omega) a1
      have a3 := back 2 (by omega) (by rwa [show 2 + H = 1 + H + 1 by ring])
      simpa using a3
    | succ k ih =>
      intro hk
      obtain ⟨-, hev⟩ := ih (by omega)
      have o := cons (2 * k + 2) (by omega) hev
      refine ⟨by rwa [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring], ?_⟩
      have a1 := jump (2 * k + 3) (by omega) (by rwa [show 2 * k + 3 = 2 * k + 2 + 1 by ring])
      have a2 := cons (2 * k + 3 + H) (by omega) a1
      have a3 := back (2 * k + 4) (by omega) (by rwa [show 2 * k + 4 + H = 2 * k + 3 + H + 1 by ring])
      rwa [show 2 * (k + 1) + 2 = 2 * k + 4 by ring]
  -- `u_H` is coloured like `1` (H even) but also not (from `u_1`)
  obtain ⟨m, hm⟩ := hHev
  have hm1 : 1 ≤ m := by omega
  have hHc : f (u H) = f 1 := by
    have := (key (m - 1) (by omega)).2
    rwa [show 2 * (m - 1) + 2 = H by omega] at this
  have b1 := jump 1 (by omega) u1
  have hHn : f (u H) ≠ f 1 := by
    intro hc
    exact cons H (by omega) hc (by rwa [show H + 1 = 1 + H by ring])
  exact hHn hHc

theorem bool_eq_of_ne {p q c : Bool} (hp : p ≠ c) (hq : q ≠ c) : p = q := by
  cases p <;> cases q <;> cases c <;> simp_all

/-- Two rows `R`, `S` (as colour-equals-`c` predicates): no two consecutive entries of a row both
coloured `c`, and no column with both entries not coloured `c`. If `R 0` is coloured `c` then so is
`R (2k)` for `2k ≤ H`. -/
theorem rows_alternate {c : Bool} (R S : ℕ → Bool) (H : ℕ)
    (hR : ∀ i, i + 1 ≤ H → R i = c → R (i + 1) ≠ c)
    (hS : ∀ i, i + 1 ≤ H → S i = c → S (i + 1) ≠ c)
    (hcol : ∀ i, i ≤ H → R i ≠ c → S i ≠ c → False) (h0 : R 0 = c) :
    ∀ k, 2 * k ≤ H → R (2 * k) = c := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have r := ih (by omega)
    have r1 := hR (2 * k) (by omega) r
    have s1 : S (2 * k + 1) = c := by
      by_contra hs; exact hcol (2 * k + 1) (by omega) r1 hs
    have s2 := hS (2 * k + 1) (by omega) s1
    by_contra hr2
    exact hcol (2 * k + 2) (by omega) (by rwa [show 2 * k + 2 = 2 * (k + 1) by ring]) s2

/-- Step 2 (two rows): if the roots `1` and `h` share a colour, any root `z` of the other colour
with `1 + a P z + H a ≤ N` gives a monochromatic solution. -/
theorem two_rows (hno : ¬ HasMonoSol a P N f) (hP1 : P 1 = 1)
    {h H : ℕ} (hH : P h = H) (hHev : Even H) (h1 : 1 ≤ h) (hhN : h ≤ N) (hsame : f 1 = f h)
    {z : ℕ} (hz1 : 1 ≤ z) (hzN : z ≤ N) (hz : f z ≠ f 1) (hN : 1 + a * P z + H * a ≤ N) : False := by
  set t : ℕ → ℕ := fun i => 1 + i * a with ht
  set b : ℕ → ℕ := fun i => 1 + a * P z + i * a with hb
  have tb : ∀ i, t i ≤ b i := fun i => by simp only [ht, hb]; omega
  have b_le : ∀ i, i ≤ H → b i ≤ N := fun i hi => by
    simp only [hb]; nlinarith
  have t_le : ∀ i, i ≤ H → t i ≤ N := fun i hi => (tb i).trans (b_le i hi)
  have rowT : ∀ i, i + 1 ≤ H → f (t i) = f 1 → f (t (i + 1)) ≠ f 1 := by
    intro i hi hc hc1
    have hx : t (i + 1) = t i + a * P 1 := by simp only [ht, hP1]; ring
    exact ne_root hno (by simp [ht]) le_rfl (t_le _ hi) (by omega) hx (by rw [hc1, hc]) hc
  have rowB : ∀ i, i + 1 ≤ H → f (b i) = f 1 → f (b (i + 1)) ≠ f 1 := by
    intro i hi hc hc1
    have hx : b (i + 1) = b i + a * P 1 := by simp only [hb, hP1]; ring
    exact ne_root hno (by simp only [hb]; omega) le_rfl (b_le _ hi) (by omega) hx (by rw [hc1, hc]) hc
  have col : ∀ i, i ≤ H → f (t i) ≠ f 1 → f (b i) ≠ f 1 → False := by
    intro i hi h1' h2'
    have e1 := bool_eq_of_ne h1' hz
    have e2 := bool_eq_of_ne h2' hz
    have hx : b i = t i + a * P z := by simp only [ht, hb]; ring
    exact ne_root hno (by simp [ht]) hz1 (b_le _ hi) hzN hx (by rw [e1, e2]) e1
  obtain ⟨m, hm⟩ := hHev
  have closeT : f (t 0) = f 1 → f (t H) = f 1 → False := by
    intro h0 hH'
    have hx : t H = t 0 + a * P h := by simp only [ht, hH]; ring
    exact ne_root hno (by simp [ht]) h1 (t_le _ le_rfl) hhN hx (by rw [hH', h0]) (by rw [h0, hsame])
  have closeB : f (b 0) = f 1 → f (b H) = f 1 → False := by
    intro h0 hH'
    have hx : b H = b 0 + a * P h := by simp only [hb, hH]; ring
    exact ne_root hno (by simp only [hb]; omega) h1 (b_le _ le_rfl) hhN hx (by rw [hH', h0]) (by rw [h0, hsame])
  by_cases h0 : f (t 0) = f 1
  · have := rows_alternate (c := f 1) (fun i => f (t i)) (fun i => f (b i)) H rowT rowB col h0 m
      (by omega)
    exact closeT h0 (by simpa [show 2 * m = H by omega] using this)
  · have hb0 : f (b 0) = f 1 := by by_contra hb0; exact col 0 (by omega) h0 hb0
    have := rows_alternate (c := f 1) (fun i => f (b i)) (fun i => f (t i)) H rowB rowT
      (fun i hi x y => col i hi y x) hb0 m (by omega)
    exact closeB hb0 (by simpa [show 2 * m = H by omega] using this)

/-- **Lemma 3.2 (upper bound), general form.** Let `P 1 = 1`, `1 ≤ h ≤ a + 1`, `P h` even and
positive, `P h ≤ P (a+1)`. Then every 2-colouring of `[1, aP(a+1) + aP(h) + 1]` has a monochromatic
solution of `x - y = a P(z)`. -/
theorem upper_bound (hP1 : P 1 = 1) {h : ℕ} (h1 : 1 ≤ h) (hha : h ≤ a + 1) (hev : Even (P h))
    (hpos : 0 < P h) (hmono : P h ≤ P (a + 1)) (f : ℕ → Bool) :
    HasMonoSol a P (a * P (a + 1) + a * P h + 1) f := by
  by_contra hno
  set N := a * P (a + 1) + a * P h + 1 with hN
  have hhN : h ≤ N := by
    have : h ≤ a + 1 := hha
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0; omega
    · nlinarith
  have hsame := same_colour_one_h (N := N) (f := f) hno hP1 rfl hev hpos h1 hhN (by nlinarith)
  by_cases hc : f (a + 1) = f 1
  · exact hno ⟨a + 1, 1, 1, le_rfl, le_rfl, by nlinarith, by omega, by rw [hP1]; ring, hc, rfl⟩
  · exact two_rows hno hP1 rfl hev h1 hhN hsame (z := a + 1) (by omega) (by nlinarith) hc
      (by rw [hN]; ring_nf; omega)

/-- Block colouring of Figure 3 (`true` = red): with `Q = P(a+1)` and `H = P(h)`, block `i` is red iff
`i ≤ H` and `i` is odd, or `i > Q` and `i - Q` is even. -/
def blockCol (Q H i : ℕ) : Bool :=
  decide ((i ≤ H ∧ i % 2 = 1) ∨ (Q < i ∧ (i - Q) % 2 = 0))

/-- The colouring of `[1, a(Q + H)]` by blocks of length `a`. -/
def lowerCol (a Q H : ℕ) (n : ℕ) : Bool := blockCol Q H ((n - 1) / a + 1)

theorem block_shift {a y m : ℕ} (ha : 0 < a) (hy : 1 ≤ y) :
    (y + a * m - 1) / a = (y - 1) / a + m := by
  rw [show y + a * m - 1 = (y - 1) + a * m by omega, Nat.add_mul_div_left _ _ ha]

/-- Red blocks. -/
def Red (Q H i : ℕ) : Prop := (i ≤ H ∧ i % 2 = 1) ∨ (Q < i ∧ (i - Q) % 2 = 0)

/-- Core case analysis on block indices. `bz` is the block of the root `z`. -/
theorem block_core {Q H bx bY Pz : ℕ} (_hH2 : 2 ≤ H) (hHev : H % 2 = 0) (hHQ : H < Q)
    (hshift : bx = bY + Pz) (hbY : 1 ≤ bY) (hbxle : bx ≤ Q + H) (hPz1 : 1 ≤ Pz)
    (hcase : (Pz < Q ∧ (Pz % 2 = 1 ∨ H ≤ Pz) ∧ (∀ r, Pz + r = Q → r = 0 ∨ H ≤ r + 1 ∨ r % 2 = 0)
              ∧ Red Q H bx ∧ Red Q H bY) ∨
             (Q ≤ Pz ∧ (∀ r, Q + r = Pz → r = 0 ∨ H ≤ r + 1 ∨ r % 2 = 0) ∧ ¬ Red Q H bx ∧
              ¬ Red Q H bY)) : False := by
  unfold Red at hcase
  rcases hcase with ⟨hlt, hpar, hk, hx, hy⟩ | ⟨hge, hk, hx, hy⟩
  · have k := hk (Q - Pz) (by omega)
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> omega
  · have k := hk (Pz - Q) (by omega)
    push Not at hx hy
    omega

/-- **Lower bound (Theorem 3.1, sufficiency).** Under the hypotheses of Theorem 3.1 and condition
`(5)` failing for every `j ≤ 2a`, the block colouring of `[1, a(P(a+1) + P(h))]` has no monochromatic
solution of `x - y = a P(z)`. -/
theorem lower_bound (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ} (h2 : 2 ≤ h) (hha : h ≤ a)
    (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0)
    (h3 : P (a + 1) + P h ≤ P (2 * a + 1))
    (h5 : ∀ j, 1 ≤ j → j ≤ 2 * a → ∀ r, 0 < r → r + 1 < P h → r % 2 = 1 →
      P j + r ≠ P (a + 1) ∧ P (a + 1) + r ≠ P j) :
    ¬ HasMonoSol a P (a * (P (a + 1) + P h)) (lowerCol a (P (a + 1)) (P h)) := by
  rintro ⟨x, y, z, hy, hz, hx, hzN, he, hxy, hyz⟩
  have ha : 0 < a := by omega
  have hH2 : 2 ≤ P h := by
    have : P 1 < P h := hmono (by omega); omega
  have hHQ : P h < P (a + 1) := hmono (by omega)
  have hshift : (x - 1) / a + 1 = ((y - 1) / a + 1) + P z := by
    rw [he, block_shift ha hy]; ring
  have hbxle : (x - 1) / a + 1 ≤ P (a + 1) + P h := by
    have h1 : x - 1 < (P (a + 1) + P h) * a := by rw [mul_comm]; omega
    have := (Nat.div_lt_iff_lt_mul ha).2 h1
    omega
  have hPz1 : 1 ≤ P z := by
    rcases Nat.eq_or_lt_of_le hz with h1 | h1
    · rw [← h1, hP1]
    · have := hmono h1; omega
  simp only [lowerCol, blockCol, decide_eq_decide] at hxy hyz
  rcases Nat.lt_or_ge a z with hza | hza
  · rcases Nat.lt_or_ge (2 * a) z with hz2 | hz2
    · -- (C) z ≥ 2a+1: the difference is too large
      have hPz : P (a + 1) + P h ≤ P z := h3.trans (hmono.monotone (by omega))
      generalize (x - 1) / a + 1 = bx at hshift hbxle
      generalize (y - 1) / a = bY at hshift
      omega
    · -- (B) a+1 ≤ z ≤ 2a: the root lies in block 2, which is blue
      have hbz : (z - 1) / a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hbz] at hyz
      have hge : P (a + 1) ≤ P z := hmono.monotone (by omega)
      have hk : ∀ r, P (a + 1) + r = P z → r = 0 ∨ P h ≤ r + 1 ∨ r % 2 = 0 := by
        intro r hr; by_contra hc; push Not at hc
        exact (h5 z hz hz2 r (by omega) (by omega) (by omega)).2 hr
      have hnz : ¬ Red (P (a + 1)) (P h) 2 := by unfold Red; omega
      exact block_core hH2 hev hHQ hshift (Nat.le_add_left 1 _) hbxle hPz1 (Or.inr ⟨hge, hk,
        fun hr => hnz (hyz.1 (hxy.1 hr)), fun hr => hnz (hyz.1 hr)⟩)
  · -- (A) 1 ≤ z ≤ a: the root lies in block 1, which is red
    have hbz : (z - 1) / a = 0 := Nat.div_eq_of_lt (by omega)
    rw [hbz] at hyz
    have hlt : P z < P (a + 1) := hmono (by omega)
    have hpar : P z % 2 = 1 ∨ P h ≤ P z := by
      rcases Nat.lt_or_ge z h with hzh | hzh
      · exact Or.inl (hodd z hz hzh)
      · exact Or.inr (hmono.monotone hzh)
    have hk : ∀ r, P z + r = P (a + 1) → r = 0 ∨ P h ≤ r + 1 ∨ r % 2 = 0 := by
      intro r hr; by_contra hc; push Not at hc
      exact (h5 z hz (by omega) r (by omega) (by omega) (by omega)).1 hr
    have hz1 : Red (P (a + 1)) (P h) (0 + 1) := by unfold Red; omega
    exact block_core hH2 hev hHQ hshift (Nat.le_add_left 1 _) hbxle hPz1 (Or.inl ⟨hlt, hpar, hk,
      hxy.2 (hyz.2 hz1), hyz.2 hz1⟩)

end

theorem hasMonoSol_mono {a : ℕ} {P : ℕ → ℕ} {M N : ℕ} {f : ℕ → Bool} (h : HasMonoSol a P M f)
    (hMN : M ≤ N) : HasMonoSol a P N f := by
  obtain ⟨x, y, z, hy, hz, hx, hzN, he, h1, h2⟩ := h
  exact ⟨x, y, z, hy, hz, hx.trans hMN, hzN.trans hMN, he, h1, h2⟩

/-- **Theorem 3.1 (sufficiency direction).** If no `j ≤ 2a` satisfies condition (5), then
`R₂(x - y = a P(z)) = a P(a+1) + a P(h) + 1 = a P(a+1) + W(aP(z), 2)`. -/
theorem rado2_eq {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ} (h2 : 2 ≤ h)
    (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0)
    (h3 : P (a + 1) + P h ≤ P (2 * a + 1))
    (h5 : ∀ j, 1 ≤ j → j ≤ 2 * a → ∀ r, 0 < r → r + 1 < P h → r % 2 = 1 →
      P j + r ≠ P (a + 1) ∧ P (a + 1) + r ≠ P j) :
    rado2 a P = a * P (a + 1) + a * P h + 1 := by
  have hH2 : 2 ≤ P h := by have : P 1 < P h := hmono (by omega); omega
  have hup : ∀ f, HasMonoSol a P (a * P (a + 1) + a * P h + 1) f :=
    upper_bound hP1 (by omega) (by omega) (Nat.even_iff.2 hev) (by omega)
      (hmono.monotone (by omega))
  have hmem : a * P (a + 1) + a * P h + 1 ∈ {N | ∀ f : ℕ → Bool, HasMonoSol a P N f} := hup
  unfold rado2
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  intro M hM
  by_contra hlt
  push Not at hlt
  exact lower_bound hmono hP1 h2 hha hodd hev h3 h5
    (hasMonoSol_mono (hM _) (by rw [mul_add]; omega))


/-- Bernoulli-type bound: `m^(n+1) + (n+1) m^n ≤ (m+1)^(n+1)`. -/
theorem pow_succ_bernoulli (m n : ℕ) : m ^ (n + 1) + (n + 1) * m ^ n ≤ (m + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := Nat.mul_le_mul_left (m + 1) ih
    have e1 : m ^ (n + 1 + 1) = m * (m * m ^ n) := by ring
    have e2 : m ^ (n + 1) = m * m ^ n := by ring
    have e3 : (m + 1) ^ (n + 1 + 1) = (m + 1) * (m + 1) ^ (n + 1) := by ring
    rw [e1, e2, e3]
    rw [e2] at hm
    nlinarith [Nat.zero_le (m ^ n), Nat.zero_le m]

/-- Consecutive `d`-th powers above `2` differ by at least `2^d`. -/
theorem pow_gap (m d : ℕ) (hm : 2 ≤ m) (hd : 2 ≤ d) : m ^ d + 2 ^ d ≤ (m + 1) ^ d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hb := pow_succ_bernoulli m n
  have h2 : 2 ^ n ≤ m ^ n := Nat.pow_le_pow_left hm n
  have hn : 1 ≤ n := by omega
  have : 2 ^ (n + 1) ≤ (n + 1) * m ^ n := by
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [this]
    calc 2 * 2 ^ n ≤ 2 * m ^ n := Nat.mul_le_mul_left 2 h2
      _ ≤ (n + 1) * m ^ n := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Section 4 family.** For `a ≥ 2` and `d ≥ 2`,
`R₂(x - y = a z^d) = a (a+1)^d + a 2^d + 1`. -/
theorem rado2_pow (a d : ℕ) (ha : 2 ≤ a) (hd : 2 ≤ d) :
    rado2 a (fun z => z ^ d) = a * (a + 1) ^ d + a * 2 ^ d + 1 := by
  have hmono : StrictMono (fun z : ℕ => z ^ d) := Nat.pow_left_strictMono (by omega)
  have key := rado2_eq (a := a) (P := fun z => z ^ d) hmono (by simp) (h := 2) le_rfl ha
    (fun j hj hj2 => by
      have : j = 1 := by omega
      subst this; simp)
    (by
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      simp [pow_succ])
    (by
      have h1 := pow_add_pow_le (Nat.zero_le (a + 1)) (Nat.zero_le a) (n := d) (by omega)
      have h2 : 2 ^ d ≤ a ^ d := Nat.pow_le_pow_left ha d
      have : a + 1 + a = 2 * a + 1 := by ring
      rw [this] at h1; omega)
    (by
      intro j hj1 hj2 r hr0 hr hrodd
      constructor
      · intro he
        -- j ≤ a: the gap (a+1)^d - j^d ≥ (a+1)^d - a^d ≥ 2^d
        have hja : j ≤ a := by
          by_contra hc
          have : (a + 1) ^ d ≤ j ^ d := Nat.pow_le_pow_left (by omega) d
          omega
        have hg := pow_gap a d ha hd
        have : j ^ d ≤ a ^ d := Nat.pow_le_pow_left hja d
        omega
      · intro he
        -- j ≥ a+2: the gap j^d - (a+1)^d ≥ (a+2)^d - (a+1)^d ≥ 2^d
        have hja : a + 2 ≤ j := by
          by_contra hc
          have : j ^ d ≤ (a + 1) ^ d := Nat.pow_le_pow_left (by omega) d
          omega
        have hg : (a + 1) ^ d + 2 ^ d ≤ (a + 2) ^ d := by
          have := pow_gap (a + 1) d (by omega) hd
          rwa [show a + 1 + 1 = a + 2 by ring] at this
        have : (a + 2) ^ d ≤ j ^ d := Nat.pow_le_pow_left hja d
        omega)
  simpa using key


/-- Instances checked independently by exhaustive search: 27, 61, 117, 71. -/
theorem rado2_examples :
    rado2 2 (fun z => z ^ 2) = 27 ∧ rado2 3 (fun z => z ^ 2) = 61 ∧
    rado2 4 (fun z => z ^ 2) = 117 ∧ rado2 2 (fun z => z ^ 3) = 71 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [rado2_pow _ _ (by norm_num) (by norm_num)]; norm_num)


/-- **Lemma 3.3 and the necessity direction of Theorem 3.1.** If some `j ≤ 2a` has `P j` at odd
distance `r` from `P (a+1)` with `0 < r < P h - 1`, then every 2-colouring of
`[1, a (P(a+1) + P h)]` already has a monochromatic solution. -/
theorem forced_sol {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ} (h2 : 2 ≤ h)
    (hha : h ≤ a) (hev : P h % 2 = 0) {j r : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 2 * a) (hr0 : 0 < r)
    (hr : r + 1 < P h) (hrodd : r % 2 = 1) (hjr : P j + r = P (a + 1) ∨ P (a + 1) + r = P j)
    (f : ℕ → Bool) : HasMonoSol a P (a * (P (a + 1) + P h)) f := by
  by_contra hno
  have hHQ : P h < P (a + 1) := hmono (by omega)
  have hH2 : 2 ≤ P h := by have : P 1 < P h := hmono (by omega); omega
  obtain ⟨Q, hQ⟩ : ∃ Q, P (a + 1) = Q := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, P h = H := ⟨_, rfl⟩
  rw [hQ, hH] at hno
  rw [hQ] at hHQ hjr
  rw [hH] at hHQ hH2 hr hev
  have ha1 : 1 ≤ a := by omega
  have hNa : 2 * a ≤ a * (Q + H) := by nlinarith
  have hN1 : 1 + 2 * H * a ≤ a * (Q + H) := by nlinarith
  have hsame := same_colour_one_h hno hP1 hH (Nat.even_iff.2 hev) (by omega) (by omega)
    (by omega) hN1
  have L_le : ∀ i, i + 1 ≤ Q + H → 1 + i * a ≤ a * (Q + H) := fun i hi => by nlinarith
  have cons : ∀ i, i + 2 ≤ Q + H → f (1 + i * a) = f 1 → f (1 + (i + 1) * a) ≠ f 1 := by
    intro i hi hc hc1
    exact ne_root hno (by omega) le_rfl (L_le _ (by omega)) (by omega)
      (by rw [hP1]; ring) (by rw [hc1, hc]) hc
  have col : ∀ i, i + 1 ≤ H → f (1 + i * a) ≠ f 1 → f (1 + (i + Q) * a) ≠ f 1 → False := by
    intro i hi h1' h2'
    have hA : f (a + 1) ≠ f 1 := by simpa [add_comm] using cons 0 (by omega) (by simp)
    have hxy : f (1 + (i + Q) * a) = f (1 + i * a) := bool_eq_of_ne h2' h1'
    exact ne_root hno (by omega) (by omega) (L_le _ (by omega)) (by omega)
      (by rw [hQ]; ring) hxy (bool_eq_of_ne h1' hA)
  set R : ℕ → Bool := fun i => f (1 + i * a) with hRdef
  set S : ℕ → Bool := fun i => f (1 + (i + Q) * a) with hSdef
  have Reven : ∀ k, 2 * k ≤ H - 1 → R (2 * k) = f 1 :=
    rows_alternate R S (H - 1) (fun i hi hc => cons i (by omega) hc)
      (fun i hi hc => by
        have := cons (i + Q) (by omega) hc
        simpa [hSdef, show i + 1 + Q = i + Q + 1 by ring] using this)
      (fun i hi h1' h2' => col i (by omega) h1' h2') (by simp [hRdef])
  have Rodd : ∀ k, 2 * k + 1 ≤ H - 1 → R (2 * k + 1) ≠ f 1 := fun k hk =>
    cons (2 * k) (by omega) (Reven k (by omega))
  have Sodd : ∀ k, 2 * k + 1 ≤ H - 1 → S (2 * k + 1) = f 1 := fun k hk => by
    by_contra hs; exact col (2 * k + 1) (by omega) (Rodd k hk) hs
  have Seven : ∀ k, 2 * k + 2 ≤ H - 1 → S (2 * k + 2) ≠ f 1 := fun k hk => by
    have := cons (2 * k + 1 + Q) (by omega) (Sodd k (by omega))
    simpa [hSdef, show 2 * k + 1 + Q + 1 = 2 * k + 2 + Q by ring] using this
  obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
  have hH4 : 2 * m + 4 ≤ H := by omega
  apply hno
  rcases hjr with hjr | hjr
  · by_cases hfj : f j = f 1
    · -- x = 1 + (1+Q) a, y = 1 + (r+1) a
      refine ⟨1 + (1 + Q) * a, 1 + (2 * (m + 1)) * a, j, by omega, hj1, L_le _ (by omega),
        by omega, by rw [← hjr]; ring, ?_, ?_⟩
      · exact (show S (2 * 0 + 1) = R (2 * (m + 1)) from
          (Sodd 0 (by omega)).trans (Reven (m + 1) (by omega)).symm)
      · rw [hfj]; exact Reven (m + 1) (by omega)
    · refine ⟨1 + (2 + Q) * a, 1 + (2 * (m + 1) + 1) * a, j, by omega, hj1, L_le _ (by omega),
        by omega, by rw [← hjr]; ring, ?_, ?_⟩
      · exact bool_eq_of_ne (Seven 0 (by omega)) (Rodd (m + 1) (by omega))
      · exact bool_eq_of_ne (Rodd (m + 1) (by omega)) hfj
  · by_cases hfj : f j = f 1
    · refine ⟨1 + (2 * m + 1 + Q) * a, 1 + 0 * a, j, by omega, hj1, L_le _ (by omega),
        by omega, by rw [← hjr]; ring, ?_, ?_⟩
      · exact (Sodd m (by omega)).trans (Reven 0 (by omega)).symm
      · exact (Reven 0 (by omega)).trans hfj.symm
    · refine ⟨1 + (2 * m + 2 + Q) * a, 1 + (2 * 0 + 1) * a, j, by omega, hj1, L_le _ (by omega),
        by omega, by rw [← hjr]; ring, ?_, ?_⟩
      · exact bool_eq_of_ne (Seven m (by omega)) (Rodd 0 (by omega))
      · exact bool_eq_of_ne (Rodd 0 (by omega)) hfj


/-- **Theorem 3.1 (Kumthekar and Gasarch).** Under conditions (1)-(3) and `h ≤ a`,
`R₂(x - y = a P(z)) = a P(a+1) + a P(h) + 1` exactly when no `j ≤ 2a` has `P j` at odd distance
`r` from `P (a+1)` with `0 < r < P h - 1`. -/
theorem rado2_eq_iff {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ}
    (h2 : 2 ≤ h) (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0)
    (h3 : P (a + 1) + P h ≤ P (2 * a + 1)) :
    rado2 a P = a * P (a + 1) + a * P h + 1 ↔
      ∀ j, 1 ≤ j → j ≤ 2 * a → ∀ r, 0 < r → r + 1 < P h → r % 2 = 1 →
        P j + r ≠ P (a + 1) ∧ P (a + 1) + r ≠ P j := by
  constructor
  · intro heq j hj1 hj r hr0 hr hrodd
    by_contra hbad
    have hjr : P j + r = P (a + 1) ∨ P (a + 1) + r = P j := by
      by_contra hc; push Not at hc; exact hbad ⟨hc.1, hc.2⟩
    have hall := forced_sol hmono hP1 h2 hha hev hj1 hj hr0 hr hrodd hjr
    have hmem : a * (P (a + 1) + P h) ∈ {N | ∀ f : ℕ → Bool, HasMonoSol a P N f} := hall
    have hle : rado2 a P ≤ a * (P (a + 1) + P h) := Nat.sInf_le hmem
    rw [heq, mul_add] at hle
    omega
  · exact rado2_eq hmono hP1 h2 hha hodd hev h3


theorem hasMonoDiff_mono {Q : ℕ → ℕ} {M N : ℕ} {f : ℕ → Bool} (h : HasMonoDiff Q M f)
    (hMN : M ≤ N) : HasMonoDiff Q N f := by
  obtain ⟨u, v, t, hu, huv, hv, ht, he, hf⟩ := h
  exact ⟨u, v, t, hu, huv, hv.trans hMN, ht, he, hf⟩

theorem bool_alt (x y z : Bool) (h1 : y ≠ x) (h2 : z ≠ y) : z = x := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Upper bound of Lemmas 2.2 and 2.3: every 2-colouring of `[1, a P(h) + 1]` has a monochromatic
pair at distance `a P(t)`. -/
theorem vdW2_upper {a : ℕ} {P : ℕ → ℕ} (hP1 : P 1 = 1) (ha : 1 ≤ a) {h : ℕ} (h1 : 1 ≤ h)
    (hev : P h % 2 = 0) (hpos : 0 < P h) (f : ℕ → Bool) :
    HasMonoDiff (fun z => a * P z) (a * P h + 1) f := by
  by_contra hno
  have cons : ∀ k, k + 1 ≤ P h → f (1 + (k + 1) * a) ≠ f (1 + k * a) := by
    intro k hk he
    exact hno ⟨1 + k * a, 1 + (k + 1) * a, 1, by omega, by nlinarith, by nlinarith, le_rfl,
      by simp only [hP1]; ring, he.symm⟩
  have alt : ∀ k, 2 * k ≤ P h → f (1 + (2 * k) * a) = f 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have e1 := cons (2 * k) (by omega)
      have e2 := cons (2 * k + 1) (by omega)
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      exact (bool_alt _ _ _ e1 e2).trans (ih (by omega))
  obtain ⟨m, hm⟩ : ∃ m, P h = 2 * m := ⟨P h / 2, by omega⟩
  have hc := alt m (by omega)
  rw [← hm] at hc
  exact hno ⟨1, 1 + a * P h, h, le_rfl, by nlinarith, by omega, h1, rfl,
    by rw [show 1 + a * P h = 1 + P h * a by ring, hc]⟩

/-- Lower bound of Lemmas 2.2 and 2.3: colouring `n` by the parity of `⌊(n-1)/a⌋` leaves
`[1, a P(h)]` without a monochromatic pair at distance `a P(t)`. -/
theorem vdW2_lower {a : ℕ} {P : ℕ → ℕ} (hmono : Monotone P) (ha : 1 ≤ a) {h : ℕ}
    (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) :
    ¬ HasMonoDiff (fun z => a * P z) (a * P h) (fun n => decide (((n - 1) / a) % 2 = 0)) := by
  rintro ⟨u, v, t, hu, huv, hv, ht, he, hf⟩
  simp only at he
  by_cases hth : t < h
  · have hq : (v - 1) / a = (u - 1) / a + P t := by
      rw [show v - 1 = u - 1 + a * P t by omega, Nat.add_mul_div_left _ _ (by omega)]
    have hpt := hodd t ht hth
    simp only [hq] at hf
    have := decide_eq_decide.mp hf
    omega
  · have : P h ≤ P t := hmono (by omega)
    have : a * P h ≤ a * P t := Nat.mul_le_mul_left a this
    omega

/-- **Lemmas 2.2 and 2.3.** `W(a P(z), 2) = a P(h) + 1`; the case `a = 1` is Lemma 2.2. -/
theorem vdW2_eq {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) (ha : 1 ≤ a) {h : ℕ}
    (h2 : 2 ≤ h) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0) :
    vdW2 (fun z => a * P z) = a * P h + 1 := by
  have hpos : 0 < P h := by have : P 1 < P h := hmono (by omega); omega
  have hmem : a * P h + 1 ∈ {N | ∀ f : ℕ → Bool, HasMonoDiff (fun z => a * P z) N f} :=
    vdW2_upper hP1 ha (by omega) hev hpos
  unfold vdW2
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  intro M hM
  by_contra hlt
  push Not at hlt
  exact vdW2_lower hmono.monotone ha hodd (hasMonoDiff_mono (hM _) (by omega))

/-- **Theorem 3.1 in the paper's form (4):** `R₂ = a P(a+1) + W(a P(z), 2)` iff condition (5)
fails for every `j ≤ 2a`. -/
theorem rado2_eq_vdW_iff {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ}
    (h2 : 2 ≤ h) (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0)
    (h3 : P (a + 1) + P h ≤ P (2 * a + 1)) :
    rado2 a P = a * P (a + 1) + vdW2 (fun z => a * P z) ↔
      ∀ j, 1 ≤ j → j ≤ 2 * a → ∀ r, 0 < r → r + 1 < P h → r % 2 = 1 →
        P j + r ≠ P (a + 1) ∧ P (a + 1) + r ≠ P j := by
  rw [vdW2_eq hmono hP1 (by omega) h2 hodd hev, ← add_assoc]
  exact rado2_eq_iff hmono hP1 h2 hha hodd hev h3

/-- Gap shift: with strictly increasing gaps, `Δ_{n+k} ≥ Δ_n + k`. -/
theorem gap_shift {P : ℕ → ℕ} (hgap : ∀ n, 1 ≤ n → P (n + 1) + P (n + 1) < P (n + 2) + P n)
    (n : ℕ) (hn : 1 ≤ n) : ∀ k, P (n + 1) + k + P (n + k) ≤ P (n + k + 1) + P n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have g := hgap (n + k) (by omega)
    rw [show n + k + 2 = n + (k + 1) + 1 by ring, show n + k + 1 = n + (k + 1) by ring] at g
    rw [show n + k + 1 = n + (k + 1) by ring] at ih
    omega

/-- **Corollary 4.1.** If `P` has `P 1 = 1`, is strictly increasing and has strictly increasing
consecutive gaps, then the range condition (3) holds for every `a ≥ h ≥ 2`. -/
theorem range_of_gaps {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1)
    (hgap : ∀ n, 1 ≤ n → P (n + 1) + P (n + 1) < P (n + 2) + P n) {h : ℕ} (h2 : 2 ≤ h)
    (hha : h ≤ a) : P (a + 1) + P h ≤ P (2 * a + 1) := by
  have C : ∀ m, P (1 + m) + a * m + P (a + 1) ≤ P (a + 1 + m) + P 1 := by
    intro m
    induction m with
    | zero => simp; omega
    | succ m ih =>
      have s := gap_shift hgap (1 + m) (by omega) a
      rw [show 1 + m + a = a + 1 + m by ring, show a + 1 + m + 1 = a + 1 + (m + 1) by ring,
        show 1 + m + 1 = 1 + (m + 1) by ring] at s
      rw [mul_add, mul_one]
      omega
  have c := C (h - 1)
  rw [show 1 + (h - 1) = h by omega] at c
  have hle : P (a + 1 + (h - 1)) ≤ P (2 * a + 1) := hmono.monotone (by omega)
  have : 1 ≤ a * (h - 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  omega

/-- **Corollary 4.2.** If moreover `P(a+1) - P(a) ≥ P(h) - 2`, then
`R₂(x - y = a P(z)) = a P(a+1) + W(a P(z), 2)`. -/
theorem rado2_of_gaps {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1)
    (hgap : ∀ n, 1 ≤ n → P (n + 1) + P (n + 1) < P (n + 2) + P n) {h : ℕ} (h2 : 2 ≤ h)
    (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0)
    (hga : P a + P h ≤ P (a + 1) + 2) :
    rado2 a P = a * P (a + 1) + vdW2 (fun z => a * P z) := by
  refine (rado2_eq_vdW_iff hmono hP1 h2 hha hodd hev (range_of_gaps hmono hP1 hgap h2 hha)).2 ?_
  intro j hj1 hj r hr0 hr hrodd
  constructor
  · intro he
    have hja : j ≤ a := by
      by_contra hc
      have : P (a + 1) ≤ P j := hmono.monotone (by omega)
      omega
    have : P j ≤ P a := hmono.monotone hja
    omega
  · intro he
    have hja : a + 2 ≤ j := by
      by_contra hc
      have : P j ≤ P (a + 1) := hmono.monotone (by omega)
      omega
    have g := hgap a (by omega)
    have : P (a + 2) ≤ P j := hmono.monotone hja
    omega

/-- Triangular numbers `T z = z (z+1) / 2`. -/
theorem two_tri (z : ℕ) : 2 * (z * (z + 1) / 2) = z * (z + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self z)

/-- **Section 5.4, `s = 3` (triangular numbers).** For `a ≥ 3`,
`R₂(x - y = a z(z+1)/2) = a (a+1)(a+2)/2 + 6a + 1`. -/
theorem rado2_tri (a : ℕ) (ha : 3 ≤ a) :
    rado2 a (fun z => z * (z + 1) / 2) = a * ((a + 1) * (a + 2) / 2) + 6 * a + 1 := by
  set T : ℕ → ℕ := fun z => z * (z + 1) / 2 with hT
  have e : ∀ z, 2 * T z = z * (z + 1) := two_tri
  have hmono : StrictMono T := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    have h1 := e n; have h2 := e (n + 1)
    nlinarith
  have hP1 : T 1 = 1 := by decide
  have hgap : ∀ n, 1 ≤ n → T (n + 1) + T (n + 1) < T (n + 2) + T n := by
    intro n _
    have h0 := e n; have h1 := e (n + 1); have h2 := e (n + 2)
    nlinarith
  have hga : T a + T 3 ≤ T (a + 1) + 2 := by
    have h0 := e a; have h1 := e (a + 1); have h3 : T 3 = 6 := by decide
    nlinarith
  have key := rado2_of_gaps hmono hP1 hgap (h := 3) (by norm_num) ha
    (fun j hj1 hj3 => by
      interval_cases j <;> decide)
    (by decide) hga
  rw [key, vdW2_eq hmono hP1 (by omega) (h := 3) (by norm_num)
    (fun j hj1 hj3 => by interval_cases j <;> decide) (by decide)]
  have h3 : T 3 = 6 := by decide
  rw [h3]
  simp only [hT, show a + 1 + 1 = a + 2 by ring]
  ring

/-- Instances: `R₂(x - y = 3 T(z)) = 49`, `R₂(x - y = 4 T(z)) = 85` (both confirmed independently
by exhaustive search). -/
theorem rado2_tri_examples :
    rado2 3 (fun z => z * (z + 1) / 2) = 49 ∧ rado2 4 (fun z => z * (z + 1) / 2) = 85 := by
  exact ⟨rado2_tri 3 (by norm_num), rado2_tri 4 (by norm_num)⟩

end RadoLib

open KumthekarGasarch2026

theorem solution {a : ℕ} {P : ℕ → ℕ} (hmono : StrictMono P) (hP1 : P 1 = 1) {h : ℕ}
    (h2 : 2 ≤ h) (hha : h ≤ a) (hodd : ∀ j, 1 ≤ j → j < h → P j % 2 = 1) (hev : P h % 2 = 0)
    (h3 : P (a + 1) + P h ≤ P (2 * a + 1))
    (h5 : ∀ j, 1 ≤ j → j ≤ 2 * a → ∀ r, 0 < r → r + 1 < P h → r % 2 = 1 →
        P j + r ≠ P (a + 1) ∧ P (a + 1) + r ≠ P j) :
    ∃ f : ℕ → Bool, ¬ HasMonoSol a P (a * (P (a + 1) + P h)) f :=
  ⟨_, RadoLib.lower_bound hmono hP1 h2 hha hodd hev h3 h5⟩
