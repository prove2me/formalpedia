-- Prove2me | solution 1 for LefebvreVariations.rudin_squares_q3_q4_q5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:32:36.657227+00:00
-- url     : https://prove2.me/submissions/453f50fd-4f16-4516-816f-d7708f7893e8

import Mathlib
import Definitions.hex_2f.hex_ef.Def_RudinSquares_Defs


namespace RudinQ345

/-- `A², B², C², D²` is an arithmetic progression with common difference `δ`. -/
def P (δ : ℤ) : Prop :=
  ∃ A B C D : ℤ, B ^ 2 = A ^ 2 + δ ∧ C ^ 2 = A ^ 2 + 2 * δ ∧ D ^ 2 = A ^ 2 + 3 * δ

lemma sq_mod4 (x : ℤ) : (x ^ 2 % 4 = 0 ∧ x % 2 = 0) ∨ (x ^ 2 % 4 = 1 ∧ x % 2 = 1) := by
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
  · left; have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · right; have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

lemma sq_mod8 {t : ℤ} (h : t % 2 = 1) : t ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  have : t ^ 2 = 8 * m + 1 := by subst hk; linear_combination 4 * hm
  omega

/-- An odd integer that is a square up to sign. -/
def PM (e : ℤ) : Prop := e % 2 = 1 ∧ ∃ t : ℤ, e = t ^ 2 ∨ e = -t ^ 2

lemma pm_mod8 {e : ℤ} (h : PM e) : ∃ t : ℤ, t ^ 2 % 8 = 1 ∧ (e = t ^ 2 ∨ e = -t ^ 2) := by
  obtain ⟨he, t, ht⟩ := h
  refine ⟨t, ?_, ht⟩
  rcases sq_mod4 t with ⟨h1, _⟩ | ⟨_, h2⟩
  · exfalso; rcases ht with ht | ht <;> omega
  · exact sq_mod8 h2

/-- Four odd signed squares in arithmetic progression have equal signs. -/
lemma sign4 {e0 e1 e2 e3 d : ℤ} (h1 : e1 = e0 + d) (h2 : e2 = e0 + 2 * d) (h3 : e3 = e0 + 3 * d)
    (p0 : PM e0) (p1 : PM e1) (p2 : PM e2) (p3 : PM e3) : P d := by
  obtain ⟨t0, m0, q0⟩ := pm_mod8 p0
  obtain ⟨t1, m1, q1⟩ := pm_mod8 p1
  obtain ⟨t2, m2, q2⟩ := pm_mod8 p2
  obtain ⟨t3, m3, q3⟩ := pm_mod8 p3
  rcases q0 with q0 | q0 <;> rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;>
    rcases q3 with q3 | q3 <;>
    first
    | exact ⟨t0, t1, t2, t3, by linarith, by linarith, by linarith⟩
    | exact ⟨t3, t2, t1, t0, by linarith, by linarith, by linarith⟩
    | omega

lemma cop_lin {x y r s a1 b1 a2 b2 : ℤ} (hx : x % 2 = 1) (hrs : IsCoprime r s)
    (e1 : 4 * r = a1 * x + b1 * y) (e2 : 4 * s = a2 * x + b2 * y) : IsCoprime x y := by
  obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
  subst hk
  obtain ⟨α, β, h⟩ := hrs
  refine ⟨(2 * k + 1) - (k ^ 2 + k) * (α * a1 + β * a2), -(k ^ 2 + k) * (α * b1 + β * b2), ?_⟩
  linear_combination ((k ^ 2 + k) * α) * e1 + ((k ^ 2 + k) * β) * e2 + (-4 * (k ^ 2 + k)) * h

lemma pm_sq {a b c : ℤ} (h : IsCoprime a b) (e : a * b = c ^ 2 ∨ a * b = -c ^ 2) :
    ∃ t : ℤ, a = t ^ 2 ∨ a = -t ^ 2 := by
  rcases e with e | e
  · exact Int.sq_of_isCoprime h e
  · exact Int.sq_of_isCoprime h.neg_right (by rw [mul_neg, e, neg_neg])

lemma odd_of_mul_left {a b : ℤ} (h : (a * b) % 2 = 1) : a % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · exfalso
    have : (a * b) % 2 = 0 := by rw [Int.mul_emod, ha]; simp
    omega
  · exact ha

lemma odd_sq {X : ℤ} (h : X % 2 = 1) : X ^ 2 % 2 = 1 := by
  rcases sq_mod4 X with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega

lemma core {X Y r s : ℤ} (hX : X % 2 = 1) (hY : Y % 2 = 1) (hrs : IsCoprime r s)
    (h : ((s + 3 * r) * (s - r) = X ^ 2 ∧ (s - 3 * r) * (s + r) = Y ^ 2) ∨
      ((s + 3 * r) * (s - r) = -X ^ 2 ∧ (s - 3 * r) * (s + r) = -Y ^ 2)) : P (2 * r) := by
  have oX := odd_sq hX
  have oY := odd_sq hY
  have e1 : (s + 3 * r) * (s - r) = X ^ 2 ∨ (s + 3 * r) * (s - r) = -X ^ 2 := by tauto
  have e2 : (s - 3 * r) * (s + r) = Y ^ 2 ∨ (s - 3 * r) * (s + r) = -Y ^ 2 := by tauto
  have o1 : ((s + 3 * r) * (s - r)) % 2 = 1 := by rcases e1 with e | e <;> rw [e] <;> omega
  have o2 : ((s - 3 * r) * (s + r)) % 2 = 1 := by rcases e2 with e | e <;> rw [e] <;> omega
  have o1' : ((s - r) * (s + 3 * r)) % 2 = 1 := by rw [mul_comm]; exact o1
  have o2' : ((s + r) * (s - 3 * r)) % 2 = 1 := by rw [mul_comm]; exact o2
  have c1 : IsCoprime (s + 3 * r) (s - r) :=
    cop_lin (a1 := 1) (b1 := -1) (a2 := 1) (b2 := 3) (odd_of_mul_left o1) hrs (by ring) (by ring)
  have c2 : IsCoprime (s - 3 * r) (s + r) :=
    cop_lin (a1 := -1) (b1 := 1) (a2 := 1) (b2 := 3) (odd_of_mul_left o2) hrs (by ring) (by ring)
  have e1' : (s - r) * (s + 3 * r) = X ^ 2 ∨ (s - r) * (s + 3 * r) = -X ^ 2 := by
    rw [mul_comm]; exact e1
  have e2' : (s + r) * (s - 3 * r) = Y ^ 2 ∨ (s + r) * (s - 3 * r) = -Y ^ 2 := by
    rw [mul_comm]; exact e2
  exact sign4 (e0 := s - 3 * r) (e1 := s - r) (e2 := s + r) (e3 := s + 3 * r) (by ring) (by ring)
    (by ring) ⟨odd_of_mul_left o2, pm_sq c2 e2⟩ ⟨odd_of_mul_left o1', pm_sq c1.symm e1'⟩
    ⟨odd_of_mul_left o2', pm_sq c2.symm e2'⟩ ⟨odd_of_mul_left o1, pm_sq c1 e1⟩

lemma cop_primes {a b : ℤ} (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → False) :
    IsCoprime a b := by
  rw [Int.isCoprime_iff_nat_coprime]
  exact Nat.coprime_of_dvd fun k hk ha hb =>
    h k hk (Int.ofNat_dvd_left.mpr ha) (Int.ofNat_dvd_left.mpr hb)

lemma split3 {α β w : ℤ} (hα : 0 < α) (hβ : 0 < β) (hc : IsCoprime α β) (h : α * β = 3 * w ^ 2)
    (h3 : 3 ∣ α) : ∃ r s : ℤ, α = 3 * r ^ 2 ∧ β = s ^ 2 ∧ w = r * s ∧ IsCoprime r s := by
  obtain ⟨a', rfl⟩ := h3
  have e : a' * β = w ^ 2 := by linarith
  have hc' : IsCoprime a' β := hc.of_mul_left_right
  obtain ⟨ρ, hρ⟩ := Int.sq_of_isCoprime hc' e
  obtain ⟨σ, hσ⟩ := Int.sq_of_isCoprime hc'.symm (by rw [mul_comm]; exact e)
  have hρ' : a' = ρ ^ 2 := by
    rcases hρ with hρ | hρ
    · exact hρ
    · nlinarith [sq_nonneg ρ]
  have hσ' : β = σ ^ 2 := by
    rcases hσ with hσ | hσ
    · exact hσ
    · nlinarith [sq_nonneg σ]
  subst hρ' hσ'
  have hrs : IsCoprime ρ σ := (IsCoprime.pow_iff two_pos two_pos).mp hc'
  have hw : (w - ρ * σ) * (w + ρ * σ) = 0 := by linear_combination e.symm
  rcases mul_eq_zero.mp hw with hw | hw
  · exact ⟨ρ, σ, rfl, rfl, by linarith, hrs⟩
  · exact ⟨-ρ, σ, by ring, rfl, by linarith, hrs.neg_left⟩

lemma quart_cop {X Y M : ℤ} (hX : X % 2 = 1) (hY : Y % 2 = 1) (hc : IsCoprime X Y)
    (hne : X ^ 2 ≠ Y ^ 2) (hM : 0 ≤ M) (hq : X ^ 4 - X ^ 2 * Y ^ 2 + Y ^ 4 = M ^ 2) :
    ∃ d : ℤ, d ≠ 0 ∧ 3 * d ^ 2 < 4 * (X ^ 2 + Y ^ 2) ∧ P d := by
  obtain ⟨x, w, hxX, hxY, hx⟩ : ∃ x w : ℤ, X ^ 2 = x + 2 * w ∧ Y ^ 2 = x - 2 * w ∧ x % 2 = 1 := by
    obtain ⟨i, hi⟩ : ∃ i, X = 2 * i + 1 := ⟨X / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, Y = 2 * j + 1 := ⟨Y / 2, by omega⟩
    refine ⟨2 * (i ^ 2 + i + j ^ 2 + j) + 1, (i - j) * (i + j + 1), ?_, ?_, by omega⟩ <;>
      subst hi hj <;> ring
  have hw : w ≠ 0 := by rintro rfl; apply hne; rw [hxX, hxY]; ring
  have hM2 : M ^ 2 = x ^ 2 + 12 * w ^ 2 := by
    rw [← hq, show X ^ 4 = (X ^ 2) ^ 2 by ring, show Y ^ 4 = (Y ^ 2) ^ 2 by ring, hxX, hxY]; ring
  have hMo : M % 2 = 1 := by
    rcases sq_mod4 M with ⟨h1, _⟩ | ⟨_, h2⟩
    · rcases sq_mod4 x with ⟨_, h3⟩ | ⟨h3, _⟩
      · omega
      · have : (12 * w ^ 2) % 4 = 0 := by omega
        omega
    · exact h2
  have hxM : x ^ 2 < M ^ 2 := by have := pow_pos (abs_pos.mpr hw) 2; rw [sq_abs] at this; linarith
  have habs : |x| < |M| := sq_lt_sq.mp hxM
  rw [abs_of_nonneg hM] at habs
  obtain ⟨hl, hr⟩ := abs_lt.mp habs
  obtain ⟨α, β, hsum, hdiff, hα, hβ, hαβ⟩ : ∃ α β : ℤ, α + β = M ∧ α - β = x ∧ 0 < α ∧ 0 < β ∧
      α * β = 3 * w ^ 2 := by
    obtain ⟨μ, hμ⟩ : ∃ μ, M = 2 * μ + 1 := ⟨M / 2, by omega⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ, x = 2 * ξ + 1 := ⟨x / 2, by omega⟩
    refine ⟨μ + ξ + 1, μ - ξ, by omega, by omega, by omega, by omega, ?_⟩
    have : 4 * ((μ + ξ + 1) * (μ - ξ)) = 4 * (3 * w ^ 2) := by
      subst hμ hξ; linear_combination hM2
    linarith
  have hcxw : IsCoprime x w := by
    obtain ⟨u, v, h⟩ := IsCoprime.pow (m := 2) (n := 2) hc
    exact ⟨u + v, 2 * (u - v), by linear_combination h - u * hxX - v * hxY⟩
  have hcab : IsCoprime α β := by
    apply cop_primes
    intro p hp ha hb
    have hpx : (p : ℤ) ∣ x := by rw [← hdiff]; exact dvd_sub ha hb
    have hpw : (p : ℤ) ∣ w := by
      have hab : (p : ℤ) ∣ 3 * w ^ 2 := hαβ ▸ dvd_mul_of_dvd_left ha β
      rcases Int.Prime.dvd_mul' hp hab with h3 | h3
      · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
          (by exact_mod_cast Int.natCast_dvd_natCast.mp h3)
        subst hp3
        have h9 : (3 : ℤ) * 3 ∣ 3 * w ^ 2 := hαβ ▸ mul_dvd_mul ha hb
        have : (3 : ℤ) ∣ w ^ 2 := (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h9
        exact_mod_cast Int.Prime.dvd_pow' Nat.prime_three (by exact_mod_cast this)
      · exact Int.Prime.dvd_pow' hp h3
    have hu := hcxw.isUnit_of_dvd' hpx hpw
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
    exact hp.one_lt.ne' hu
  have h3 : (3 : ℤ) ∣ α * β := ⟨w ^ 2, hαβ⟩
  have hMle : M ≤ X ^ 2 + Y ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg X) (sq_nonneg Y), sq_nonneg X, sq_nonneg Y]
  rcases Int.prime_three.dvd_or_dvd h3 with h3 | h3
  · obtain ⟨r, s, rfl, rfl, rfl, hrs⟩ := split3 hα hβ hcab hαβ h3
    have hr : r ≠ 0 := by rintro rfl; simp at hw
    have hs : s ≠ 0 := by rintro rfl; simp at hw
    refine ⟨2 * -r, by simpa using hr, ?_, core hX hY hrs.neg_left (Or.inr ⟨?_, ?_⟩)⟩
    · have := pow_pos (abs_pos.mpr hs) 2; rw [sq_abs] at this; nlinarith
    · linear_combination hxX - hdiff
    · linear_combination hxY - hdiff
  · obtain ⟨r, s, rfl, rfl, rfl, hrs⟩ :=
      split3 hβ hα hcab.symm (by rw [mul_comm]; exact hαβ) h3
    have hr : r ≠ 0 := by rintro rfl; simp at hw
    have hs : s ≠ 0 := by rintro rfl; simp at hw
    refine ⟨2 * r, by simpa using hr, ?_, core hX hY hrs (Or.inl ⟨?_, ?_⟩)⟩
    · have := pow_pos (abs_pos.mpr hs) 2; rw [sq_abs] at this; nlinarith
    · linear_combination -hxX + hdiff
    · linear_combination -hxY + hdiff

lemma quart {X Y M : ℤ} (hX : X % 2 = 1) (hY : Y % 2 = 1) (hne : X ^ 2 ≠ Y ^ 2)
    (hq : X ^ 4 - X ^ 2 * Y ^ 2 + Y ^ 4 = M ^ 2) :
    ∃ d : ℤ, d ≠ 0 ∧ 3 * d ^ 2 < 4 * (X ^ 2 + Y ^ 2) ∧ P d := by
  have hX0 : X ≠ 0 := by rintro rfl; simp at hX
  obtain ⟨g, X', Y', hg0, hgcd, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left Y hX0)
  have hc : IsCoprime X' Y' := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hX' : X' % 2 = 1 := odd_of_mul_left hX
  have hY' : Y' % 2 = 1 := odd_of_mul_left hY
  have hne' : X' ^ 2 ≠ Y' ^ 2 := by intro h; apply hne; rw [mul_pow, mul_pow, h]
  have hg : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg0
  have hdvd : ((g : ℤ) ^ 2) ^ 2 ∣ M ^ 2 :=
    ⟨X' ^ 4 - X' ^ 2 * Y' ^ 2 + Y' ^ 4, by rw [← hq]; ring⟩
  obtain ⟨M1, hM1⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
  subst hM1
  have hg4 : ((g : ℤ) ^ 4) ≠ 0 := by positivity
  have hq' : X' ^ 4 - X' ^ 2 * Y' ^ 2 + Y' ^ 4 = |M1| ^ 2 := by
    rw [sq_abs]
    apply mul_left_cancel₀ hg4
    linear_combination hq
  obtain ⟨d, hd, hlt, hP⟩ := quart_cop hX' hY' hc hne' (abs_nonneg _) hq'
  refine ⟨d, hd, ?_, hP⟩
  have hg2 : (1 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hg2 (sq_nonneg X'), mul_le_mul_of_nonneg_left hg2 (sq_nonneg Y')]

lemma step {X Y Z W δ : ℤ} (hX : X % 2 = 1) (hY : Y % 2 = 1) (hZ : Z ≠ 0) (hW : W ≠ 0)
    (hZW : Z ^ 2 ≠ W ^ 2) (hδ0 : δ ≠ 0)
    (hrel : (X ^ 2 - Y ^ 2) * (Z ^ 2 - W ^ 2) = 2 * X * W * Z * Y) (hδ : δ = 2 * X * W * Z * Y) :
    ∃ d : ℤ, d ≠ 0 ∧ d ^ 2 < δ ^ 2 ∧ P d := by
  have hne : X ^ 2 ≠ Y ^ 2 := by
    intro h; apply hδ0; rw [hδ, ← hrel, h]; ring
  have hN : ((Y ^ 2 - X ^ 2) * W - X * Z * Y) ^ 2 = Z ^ 2 * (X ^ 4 - X ^ 2 * Y ^ 2 + Y ^ 4) := by
    linear_combination (Y ^ 2 - X ^ 2) * hrel
  obtain ⟨m, hm⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp (Dvd.intro _ hN.symm)
  have hq : X ^ 4 - X ^ 2 * Y ^ 2 + Y ^ 4 = m ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hZ)
    rw [← hN, hm]; ring
  obtain ⟨d, hd, hlt, hP⟩ := quart hX hY hne hq
  refine ⟨d, hd, ?_, hP⟩
  have hX1 : 1 ≤ X ^ 2 := by
    have : X ≠ 0 := by rintro rfl; simp at hX
    have := pow_pos (abs_pos.mpr this) 2; rw [sq_abs] at this; omega
  have hY1 : 1 ≤ Y ^ 2 := by
    have : Y ≠ 0 := by rintro rfl; simp at hY
    have := pow_pos (abs_pos.mpr this) 2; rw [sq_abs] at this; omega
  have hZ1 : 1 ≤ Z ^ 2 := by
    have := pow_pos (abs_pos.mpr hZ) 2; rw [sq_abs] at this; omega
  have hW1 : 1 ≤ W ^ 2 := by
    have := pow_pos (abs_pos.mpr hW) 2; rw [sq_abs] at this; omega
  have hZW2 : 2 ≤ Z ^ 2 * W ^ 2 := by
    rcases lt_or_gt_of_ne hZW with h | h <;> nlinarith
  have hXY : X ^ 2 + Y ^ 2 ≤ 2 * (X ^ 2 * Y ^ 2) := by nlinarith
  have hδ2 : δ ^ 2 = 4 * (X ^ 2 * Y ^ 2) * (Z ^ 2 * W ^ 2) := by rw [hδ]; ring
  have : 8 * (X ^ 2 * Y ^ 2) ≤ δ ^ 2 := by
    rw [hδ2]; nlinarith [mul_nonneg (sq_nonneg X) (sq_nonneg Y)]
  nlinarith

theorem noP : ∀ n : ℕ, ∀ δ : ℤ, δ.natAbs = n → δ ≠ 0 → ¬ P δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro δ hn hδ ⟨A, B, C, D, h1, h2, h3⟩
  have IH : ∀ δ' : ℤ, δ' ≠ 0 → δ' ^ 2 < δ ^ 2 → ¬ P δ' := fun δ' h0 hlt =>
    ih _ (hn ▸ Int.natAbs_lt_iff_sq_lt.mpr hlt) δ' rfl h0
  have hpar : (A % 2 = 0 ∧ B % 2 = 0 ∧ C % 2 = 0 ∧ D % 2 = 0) ∨
      (A % 2 = 1 ∧ B % 2 = 1 ∧ C % 2 = 1 ∧ D % 2 = 1) := by
    rcases sq_mod4 A with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases sq_mod4 B with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases sq_mod4 C with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases sq_mod4 D with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
      omega
  rcases hpar with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · obtain ⟨A', rfl⟩ : ∃ A', A = 2 * A' := ⟨A / 2, by omega⟩
    obtain ⟨B', rfl⟩ : ∃ B', B = 2 * B' := ⟨B / 2, by omega⟩
    obtain ⟨C', rfl⟩ : ∃ C', C = 2 * C' := ⟨C / 2, by omega⟩
    obtain ⟨D', rfl⟩ : ∃ D', D = 2 * D' := ⟨D / 2, by omega⟩
    have hδ' : δ = 4 * (B' ^ 2 - A' ^ 2) := by linear_combination -h1
    refine IH (B' ^ 2 - A' ^ 2) ?_ ?_ ⟨A', B', C', D', by ring, ?_, ?_⟩
    · rintro h; apply hδ; rw [hδ', h]; ring
    · have : B' ^ 2 - A' ^ 2 ≠ 0 := by rintro h; apply hδ; rw [hδ', h]; ring
      have := pow_pos (abs_pos.mpr this) 2; rw [sq_abs] at this
      rw [hδ']; nlinarith
    · linarith
    · linarith
  · obtain ⟨u, v, hA, hC⟩ : ∃ u v : ℤ, A = u - v ∧ C = u + v :=
      ⟨(A + C) / 2, (C - A) / 2, by omega, by omega⟩
    obtain ⟨p, q, hB, hD⟩ : ∃ p q : ℤ, B = q - p ∧ D = q + p :=
      ⟨(D - B) / 2, (D + B) / 2, by omega, by omega⟩
    subst hA hC hB hD
    have hB2 : (q - p) ^ 2 = u ^ 2 + v ^ 2 := by linarith
    have hδuv : δ = 2 * (u * v) := by linarith
    have hpq : p * q = u * v := by linarith
    have huv : u * v ≠ 0 := by rintro h; apply hδ; rw [hδuv, h]; ring
    obtain ⟨a, c, ⟨b, rfl⟩, ⟨e, rfl⟩, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Dvd.intro _ hpq)
    have ha0 : a ≠ 0 := by rintro rfl; simp at huv
    have hb0 : b ≠ 0 := by rintro rfl; simp at huv
    have hc0 : c ≠ 0 := by rintro rfl; simp at huv
    have he0 : e ≠ 0 := by rintro rfl; simp at huv
    have hq : q = b * e := by
      apply mul_left_cancel₀ (mul_ne_zero ha0 hc0)
      linear_combination hpq
    subst hq
    have hrel : (a ^ 2 - e ^ 2) * (c ^ 2 - b ^ 2) = 2 * a * b * c * e := by
      linear_combination hB2
    have hδ2 : δ = 2 * a * b * c * e := by rw [hδuv]; ring
    have hrhs : 2 * a * b * c * e ≠ 0 := hδ2 ▸ hδ
    have hpar2 : (a % 2 = 1 ∧ e % 2 = 1) ∨ (b % 2 = 1 ∧ c % 2 = 1) := by
      rcases Int.emod_two_eq_zero_or_one a with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one b with h2 | h2 <;>
      rcases Int.emod_two_eq_zero_or_one c with h3 | h3 <;>
      rcases Int.emod_two_eq_zero_or_one e with h4 | h4 <;>
      simp_all [Int.sub_emod, Int.add_emod, Int.mul_emod]
    rcases hpar2 with ⟨hao, heo⟩ | ⟨hbo, hco⟩
    · have hZW : c ^ 2 ≠ b ^ 2 := by intro h; apply hrhs; rw [← hrel, h]; ring
      obtain ⟨d, hd, hlt, hP⟩ := step hao heo hc0 hb0 hZW hδ hrel (by rw [hδ2])
      exact IH d hd hlt hP
    · have hZW : e ^ 2 ≠ a ^ 2 := by intro h; apply hrhs; rw [← hrel, h]; ring
      obtain ⟨d, hd, hlt, hP⟩ := step hbo hco he0 ha0 hZW hδ (by linear_combination hrel)
        (by rw [hδ2]; ring)
      exact IH d hd hlt hP

open RudinSquares

lemma no_four {q a : ℤ} (hq : q ≠ 0) (h0 : IsSq a) (h1 : IsSq (q + a)) (h2 : IsSq (2 * q + a))
    (h3 : IsSq (3 * q + a)) : False := by
  obtain ⟨A, hA⟩ := h0
  obtain ⟨B, hB⟩ := h1
  obtain ⟨C, hC⟩ := h2
  obtain ⟨D, hD⟩ := h3
  exact noP _ q rfl hq ⟨A, B, C, D, by nlinarith, by nlinarith, by nlinarith⟩

lemma SN_sub (N : ℕ) (q a : ℤ) : SN N q a ⊆ ↑(Finset.range N) := fun n hn => by
  simp only [SN, Set.mem_inter_iff, Set.mem_ofPred_eq] at hn
  simpa using hn.2

lemma ncard_le (N : ℕ) (q a : ℤ) : Qap N q a ≤ N :=
  (Set.ncard_le_ncard (SN_sub N q a) (Finset.finite_toSet _)).trans (by simp)

lemma all_of_ncard {N : ℕ} {q a : ℤ} (h : Qap N q a = N) : ∀ n < N, IsSq (q * n + a) := by
  have he := Set.eq_of_subset_of_ncard_le (SN_sub N q a) (by rw [Set.ncard_coe_finset, Finset.card_range]; exact h.ge)
    (Finset.finite_toSet _)
  intro n hn
  have : n ∈ SN N q a := he ▸ (by simpa using hn)
  exact this.1

lemma Q_eq {N c : ℕ} (hle : ∀ q a : ℤ, q ≠ 0 → Qap N q a ≤ c)
    (hw : ∃ q a : ℤ, q ≠ 0 ∧ Qap N q a = c) : Q N = c :=
  IsGreatest.csSup_eq ⟨hw, by rintro _ ⟨q, a, hq, rfl⟩; exact hle q a hq⟩

lemma not_sq {m : ℤ} (k0 : ℤ) (hk0 : 0 ≤ k0) (hlo : k0 ^ 2 < m) (hhi : m < (k0 + 1) ^ 2) :
    ¬ IsSq m := by
  rintro ⟨k, hk⟩
  have h1 : |k| ^ 2 = m := by rw [sq_abs, hk]; ring
  have h2 : k0 < |k| := by nlinarith [abs_nonneg k]
  have h3 : |k| < k0 + 1 := by nlinarith [abs_nonneg k]
  omega

lemma Qap_24_1 (N : ℕ) (hN : N = 3 ∨ N = 4) : Qap N 24 1 = 3 := by
  have : SN N 24 1 = ↑({0, 1, 2} : Finset ℕ) := by
    ext n
    simp only [SN, S, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hn⟩
      have : n < 4 := by omega
      interval_cases n
      · simp
      · simp
      · simp
      · exact absurd h (not_sq 8 (by norm_num) (by norm_num) (by norm_num))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨1, by norm_num⟩, by omega⟩
      · exact ⟨⟨5, by norm_num⟩, by omega⟩
      · exact ⟨⟨7, by norm_num⟩, by omega⟩
  rw [Qap, this, Set.ncard_coe_finset]; rfl

lemma Qap_120_49 : Qap 5 120 49 = 4 := by
  have : SN 5 120 49 = ↑({0, 1, 2, 4} : Finset ℕ) := by
    ext n
    simp only [SN, S, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hn⟩
      interval_cases n
      · simp
      · simp
      · simp
      · exact absurd h (not_sq 20 (by norm_num) (by norm_num) (by norm_num))
      · simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨7, by norm_num⟩, by omega⟩
      · exact ⟨⟨13, by norm_num⟩, by omega⟩
      · exact ⟨⟨17, by norm_num⟩, by omega⟩
      · exact ⟨⟨23, by norm_num⟩, by omega⟩
  rw [Qap, this, Set.ncard_coe_finset]; rfl

lemma Qap_lt {N : ℕ} (hN : 4 ≤ N) {q a : ℤ} (hq : q ≠ 0) : Qap N q a < N := by
  rcases lt_or_eq_of_le (ncard_le N q a) with h | h
  · exact h
  · exfalso
    have := all_of_ncard h
    have h0 := this 0 (by omega)
    have h1 := this 1 (by omega)
    have h2 := this 2 (by omega)
    have h3 := this 3 (by omega)
    push_cast at h0 h1 h2 h3
    rw [mul_zero, zero_add] at h0
    rw [mul_one] at h1
    rw [mul_comm] at h2 h3
    exact no_four hq h0 h1 h2 h3

end RudinQ345

open RudinQ345 in
theorem solution : RudinSquares.Q 3 = 3 ∧ RudinSquares.Q 4 = 3 ∧ RudinSquares.Q 5 = 4 := by
  refine ⟨Q_eq (fun q a _ => ncard_le 3 q a) ⟨24, 1, by norm_num, Qap_24_1 3 (by norm_num)⟩,
    Q_eq (fun q a hq => Nat.lt_succ_iff.mp (Qap_lt le_rfl hq))
      ⟨24, 1, by norm_num, Qap_24_1 4 (by norm_num)⟩,
    Q_eq (fun q a hq => Nat.lt_succ_iff.mp (Qap_lt (by norm_num) hq))
      ⟨120, 49, by norm_num, Qap_120_49⟩⟩
