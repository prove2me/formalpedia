-- Prove2me | solution 1 for TeleDriving.AsymIntermediate.appD2_step_ii
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:53:50.099039+00:00
-- url     : https://prove2.me/submissions/ee7db69c-9e48-4572-8d74-e044bf397670

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AsymIntermediate

lemma sign_pattern {D : Set ℝ} {G : ℝ → ℝ} (hG : StrictConcaveOn ℝ D G) {x y z : ℝ}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : x < y) (gx : G x = 0) (gy : G y = 0) :
    0 < G z ↔ x < z ∧ z < y := by
  have key := hG.2
  rcases lt_trichotomy z x with h | h | h
  · have n1 : y - z ≠ 0 := by intro h'; linarith
    have := key hz hy (ne_of_lt (h.trans hxy)) (a := (y-x)/(y-z)) (b := (x-z)/(y-z))
      (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
    have e : ((y-x)/(y-z)) • z + ((x-z)/(y-z)) • y = x := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e, gy, gx] at this
    simp only [smul_eq_mul, mul_zero, add_zero] at this
    have hp : 0 < (y-x)/(y-z) := by apply div_pos <;> linarith
    constructor
    · intro hh; nlinarith [mul_pos hp hh]
    · intro hh; exact absurd hh.1 (not_lt.2 h.le)
  · subst h; simp [gx]
  · rcases lt_trichotomy z y with h2 | h2 | h2
    · have n1 : y - x ≠ 0 := by intro h'; linarith
      have := key hx hy (ne_of_lt hxy) (a := (y-z)/(y-x)) (b := (z-x)/(y-x))
        (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
      have e : ((y-z)/(y-x)) • x + ((z-x)/(y-x)) • y = z := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e, gx, gy] at this
      simp only [smul_eq_mul, mul_zero, zero_add] at this
      exact ⟨fun _ => ⟨h, h2⟩, fun _ => by simpa using this⟩
    · subst h2; simp [gy]
    · have n1 : z - x ≠ 0 := by intro h'; linarith
      have := key hx hz (ne_of_lt (hxy.trans h2)) (a := (z-y)/(z-x)) (b := (y-x)/(z-x))
        (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
      have e : ((z-y)/(z-x)) • x + ((y-x)/(z-x)) • z = y := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e, gx, gy] at this
      simp only [smul_eq_mul, mul_zero, zero_add] at this
      have hp : 0 < (y-x)/(z-x) := by apply div_pos <;> linarith
      constructor
      · intro hh; nlinarith [mul_pos hp hh]
      · intro hh; exact absurd hh.2 (not_lt.2 h2.le)

noncomputable def Gf (c a : ℝ) (w : ℝ) : ℝ := c - a - w ^ 2 - a / w

lemma Gf_sc (c a : ℝ) (ha : 0 ≤ a) : StrictConcaveOn ℝ (Set.Ioi 0) (Gf c a) := by
  have h1 : StrictConvexOn ℝ (Set.Ioi 0) (fun w : ℝ => w ^ (2:ℤ)) :=
    strictConvexOn_zpow (by norm_num) (by norm_num)
  have h2 : ConvexOn ℝ (Set.Ioi 0) (fun w : ℝ => a • w ^ (-1:ℤ)) :=
    (convexOn_zpow (-1)).smul ha
  have h3 := (h1.add_convexOn h2).neg
  have h4 := h3.add_const (c - a)
  have e : Gf c a = (-((fun w : ℝ => w ^ (2:ℤ)) + fun w : ℝ => a • w ^ (-1:ℤ)) + fun _ => c - a) := by
    funext w
    simp only [Gf, Pi.add_apply, Pi.neg_apply, smul_eq_mul, zpow_neg, zpow_one]
    rw [div_eq_mul_inv]; norm_num; ring
  rw [e]; exact h4


lemma rho_cmp (s lam : ℝ) (m : ℕ) (hs : 0 < s) (hl : 0 < lam) (q : ℝ) (hq : 0 < q) (w : ℝ) (hw : 0 < w)
    (hw2 : w ^ 2 = (m : ℝ) + 1 - q) :
    (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔
        0 < Gf ((m : ℝ) + 1) (lam * s) w) ∧
    (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q = 1 ↔
        Gf ((m : ℝ) + 1) (lam * s) w = 0) := by
  have hsq : Real.sqrt ((m : ℝ) - q + 1) = w := by
    rw [show (m : ℝ) - q + 1 = w ^ 2 by linarith]
    exact Real.sqrt_sq hw.le
  have hr : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q
      = (lam * s + lam * s / w) / q := by
    unfold TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes
    rw [hsq]
    have : s / w + s ≠ 0 := by positivity
    field_simp
    ring
  have hG : Gf ((m : ℝ) + 1) (lam * s) w = q - (lam * s + lam * s / w) := by
    unfold Gf; linarith
  rw [hr, hG]
  constructor
  · rw [div_lt_one hq]; constructor <;> intro h <;> linarith
  · rw [div_eq_one_iff_eq hq.ne']; constructor <;> intro h <;> linarith

lemma rho_eq (s lam : ℝ) (m : ℕ) (hs : 0 < s) (hl : 0 < lam) (q : ℝ) (hq : 0 < q) (w : ℝ) (hw : 0 < w)
    (hw2 : w ^ 2 = (m : ℝ) + 1 - q) :
    TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q
      = (lam * s + lam * s / w) / q := by
  have hsq : Real.sqrt ((m : ℝ) - q + 1) = w := by
    rw [show (m : ℝ) - q + 1 = w ^ 2 by linarith]
    exact Real.sqrt_sq hw.le
  unfold TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes
  rw [hsq]
  have : s / w + s ≠ 0 := by positivity
  field_simp
  ring

set_option maxHeartbeats 2000000 in
lemma key (s lam alpha : ℝ) (m : ℕ) (hs : 0 < s) (hl : 0 < lam) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    (hA : 64 / (alpha - 1) ^ 3 ≤ lam * s) (hA2 : 8 / (alpha - 1) ≤ lam * s)
    (hm1 : (m : ℝ) ≤ alpha * (lam * s)) (hm2 : alpha * (lam * s) < (m : ℝ) + 1)
    (q1 q2 : ℝ) (h1 : lam * s ≤ q1) (h12 : q1 < q2) (h2 : q2 ≤ (m : ℝ))
    (r1 : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q1 = 1)
    (r2 : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q2 = 1) :
    0 ≤ ∏ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊,
        TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ∧
    ∏ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊,
        TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
      ≤ (1 - (alpha - 1) / 8) ^ ⌊(alpha - 1) * (lam * s) / 8⌋₊ := by
  set a := lam * s with ha
  set d := alpha - 1 with hd
  have hd0 : 0 < d := by linarith
  have hd1 : d < 1 := by linarith
  have ha0 : 0 < a := mul_pos hl hs
  have hA' : 64 ≤ a * d ^ 3 := by
    have := (div_le_iff₀ (by positivity : 0 < d ^ 3)).1 hA; linarith
  have hA2' : 8 ≤ a * d := by
    have := (div_le_iff₀ hd0).1 hA2; linarith
  have hq1 : 0 < q1 := by linarith
  have hq2 : 0 < q2 := by linarith
  have hw1p : 0 < Real.sqrt ((m : ℝ) + 1 - q1) := Real.sqrt_pos.2 (by linarith)
  have hw2p : 0 < Real.sqrt ((m : ℝ) + 1 - q2) := Real.sqrt_pos.2 (by linarith)
  have hw1s : Real.sqrt ((m : ℝ) + 1 - q1) ^ 2 = (m : ℝ) + 1 - q1 := Real.sq_sqrt (by linarith)
  have hw2s : Real.sqrt ((m : ℝ) + 1 - q2) ^ 2 = (m : ℝ) + 1 - q2 := Real.sq_sqrt (by linarith)
  have g1 := ((rho_cmp s lam m hs hl q1 hq1 _ hw1p hw1s).2).1 r1
  have g2 := ((rho_cmp s lam m hs hl q2 hq2 _ hw2p hw2s).2).1 r2
  have hxy : Real.sqrt ((m : ℝ) + 1 - q2) < Real.sqrt ((m : ℝ) + 1 - q1) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have sgn : ∀ z : ℝ, 0 < z → (0 < Gf ((m : ℝ) + 1) a z ↔
      Real.sqrt ((m : ℝ) + 1 - q2) < z ∧ z < Real.sqrt ((m : ℝ) + 1 - q1)) := fun z hz =>
    sign_pattern (Gf_sc ((m : ℝ) + 1) a ha0.le) (x := Real.sqrt ((m : ℝ) + 1 - q2))
      (y := Real.sqrt ((m : ℝ) + 1 - q1)) hw2p hw1p (show z ∈ Set.Ioi (0:ℝ) from hz) hxy g2 g1
  have rho_lt : ∀ q : ℝ, 0 < q → q < (m : ℝ) + 1 →
      (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔
        Real.sqrt ((m : ℝ) + 1 - q2) < Real.sqrt ((m : ℝ) + 1 - q) ∧
        Real.sqrt ((m : ℝ) + 1 - q) < Real.sqrt ((m : ℝ) + 1 - q1)) := by
    intro q hq hqm
    have hp : 0 < Real.sqrt ((m : ℝ) + 1 - q) := Real.sqrt_pos.2 (by linarith)
    have hs' : Real.sqrt ((m : ℝ) + 1 - q) ^ 2 = (m : ℝ) + 1 - q := Real.sq_sqrt (by linarith)
    rw [((rho_cmp s lam m hs hl q hq _ hp hs').1), sgn _ hp]
  have rho_pos : ∀ q : ℝ, 0 < q → q < (m : ℝ) + 1 →
      0 < TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q := by
    intro q hq hqm
    have hp : 0 < Real.sqrt ((m : ℝ) + 1 - q) := Real.sqrt_pos.2 (by linarith)
    have hs' : Real.sqrt ((m : ℝ) + 1 - q) ^ 2 = (m : ℝ) + 1 - q := Real.sq_sqrt (by linarith)
    rw [rho_eq s lam m hs hl q hq _ hp hs']
    positivity
  -- elements of S
  have hS : ∀ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊,
      0 < TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ≤ 1 := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk1 : q1 < (k : ℝ) := (Nat.floor_lt (by linarith)).1 hk.1
    have hk2 : (k : ℝ) ≤ q2 := (Nat.le_floor_iff (by linarith)).1 hk.2
    have hkp : 0 < (k : ℝ) := by linarith
    refine ⟨rho_pos _ hkp (by linarith), ?_⟩
    rcases hk2.lt_or_eq with h | h
    · have := (rho_lt (k : ℝ) hkp (by linarith)).2
        ⟨Real.sqrt_lt_sqrt (by linarith) (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith)⟩
      exact this.le
    · rw [h, r2]
  -- good set
  have hT : ∀ k ∈ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊,
      k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊ ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ≤ 1 - d / 8 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : a * (1 + d / 2) ≤ (k : ℝ) := (Nat.ceil_le).1 hk.1
    have hk2 : (k : ℝ) ≤ a * (1 + 3 * d / 4) := (Nat.le_floor_iff (by positivity)).1 hk.2
    have hkp : 0 < (k : ℝ) := by nlinarith
    have hmk : a * d / 4 < (m : ℝ) + 1 - k := by
      have : alpha * a = a + a * d := by rw [hd]; ring
      nlinarith
    have hp : 0 < Real.sqrt ((m : ℝ) + 1 - k) := Real.sqrt_pos.2 (by nlinarith)
    have hs' : Real.sqrt ((m : ℝ) + 1 - k) ^ 2 = (m : ℝ) + 1 - k := Real.sq_sqrt (by nlinarith)
    set w := Real.sqrt ((m : ℝ) + 1 - k) with hw
    have hw4 : 4 ≤ w * d := by
      have h16 : 16 ≤ (w * d) ^ 2 := by
        have e : (w * d) ^ 2 = ((m : ℝ) + 1 - k) * d ^ 2 := by rw [mul_pow, hs']
        rw [e]
        have : a * d / 4 * d ^ 2 ≤ ((m : ℝ) + 1 - k) * d ^ 2 :=
          mul_le_mul_of_nonneg_right hmk.le (by positivity)
        nlinarith
      by_contra h
      have h' : w * d < 4 := not_le.1 h
      have : (w * d) ^ 2 < 4 ^ 2 := pow_lt_pow_left₀ h' (mul_pos hp hd0).le (by norm_num)
      linarith
    have hwa : a / w ≤ a * d / 4 := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left hw4 ha0.le]
    have hrho : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
        ≤ 1 - d / 8 := by
      rw [rho_eq s lam m hs hl k hkp w hp hs', div_le_iff₀ hkp]
      nlinarith [mul_le_mul_of_nonneg_left hk2 hd0.le, mul_pos ha0 hd0, mul_pos ha0 hd0]
    refine ⟨?_, hrho⟩
    have hlt : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) < 1 := by
      linarith
    have := (rho_lt (k : ℝ) hkp (by linarith)).1 hlt
    rw [Real.sqrt_lt_sqrt_iff (by linarith)] at this
    rw [Real.sqrt_lt_sqrt_iff (by linarith)] at this
    rw [Finset.mem_Ioc]
    exact ⟨(Nat.floor_lt (by linarith)).2 (by linarith), (Nat.le_floor_iff (by linarith)).2 (by linarith)⟩
  have hsub : Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊ ⊆ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊ :=
    fun k hk => (hT k hk).1
  have hcard : ⌊d * a / 8⌋₊ ≤ (Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊).card := by
    rw [Nat.card_Icc]
    have e1 : ((⌊d * a / 8⌋₊ : ℕ) : ℝ) ≤ d * a / 8 := Nat.floor_le (by positivity)
    have e2 : ((⌈a * (1 + d / 2)⌉₊ : ℕ) : ℝ) < a * (1 + d / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have e3 : a * (1 + 3 * d / 4) < ((⌊a * (1 + 3 * d / 4)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have : ((⌊d * a / 8⌋₊ + ⌈a * (1 + d / 2)⌉₊ : ℕ) : ℝ) < ((⌊a * (1 + 3 * d / 4)⌋₊ + 1 + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have := Nat.cast_lt.1 this
    omega
  refine ⟨Finset.prod_nonneg fun k hk => (hS k hk).1.le, ?_⟩
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊ \ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊,
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ≤ 1 :=
    Finset.prod_le_one (fun k hk => (hS k (Finset.mem_sdiff.1 hk).1).1.le)
      (fun k hk => (hS k (Finset.mem_sdiff.1 hk).1).2)
  have h2 : ∏ k ∈ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊,
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
      ≤ (1 - d / 8) ^ ⌊d * a / 8⌋₊ := by
    calc _ ≤ ∏ k ∈ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊, (1 - d / 8) :=
          Finset.prod_le_prod (fun k hk => (hS k (hsub hk)).1.le) (fun k hk => (hT k hk).2)
      _ = (1 - d / 8) ^ (Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊).card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hcard
  have h3 : 0 ≤ ∏ k ∈ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊,
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) :=
    Finset.prod_nonneg fun k hk => (hS k (hsub hk)).1.le
  calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 h3
    _ = _ := one_mul _
    _ ≤ _ := h2

theorem main (s alpha : ℝ) (hs : 0 < s) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    (q1 q2 : ℝ → ℝ)
    (hq : ∀ᶠ lam in Filter.atTop,
      lam * s ≤ q1 lam ∧ q1 lam < q2 lam ∧ q2 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q1 lam) = 1 ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q2 lam) = 1) :
    Filter.Tendsto
      (fun lam : ℝ => ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ ⌊q2 lam⌋₊,
        TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ))
      Filter.atTop (nhds 0) := by
  have hd : 0 < alpha - 1 := by linarith
  have hc0 : 0 ≤ 1 - (alpha - 1) / 8 := by linarith
  have hc1 : 1 - (alpha - 1) / 8 < 1 := by linarith
  have hup : Filter.Tendsto (fun lam : ℝ => (1 - (alpha - 1) / 8) ^ ⌊(alpha - 1) * (lam * s) / 8⌋₊)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun lam : ℝ => (alpha - 1) * (lam * s) / 8) Filter.atTop Filter.atTop := by
      have : Filter.Tendsto (fun lam : ℝ => lam * s) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.atTop_mul_const hs
      exact (this.const_mul_atTop hd).atTop_div_const (by norm_num)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp (tendsto_nat_floor_atTop.comp h1)
  have hbig : ∀ᶠ lam : ℝ in Filter.atTop,
      max (64 / (alpha - 1) ^ 3) (8 / (alpha - 1)) ≤ lam * s ∧ 0 < lam := by
    have : Filter.Tendsto (fun lam : ℝ => lam * s) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const hs
    exact (this.eventually_ge_atTop _).and (Filter.eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hq, hbig] with lam h hb
    obtain ⟨h1, h12, h2, r1, r2⟩ := h
    have hm1 : ((TeleDriving.ScarceFleet.mLam alpha s lam : ℕ) : ℝ) ≤ alpha * (lam * s) := by
      unfold TeleDriving.ScarceFleet.mLam
      have := Nat.floor_le (show 0 ≤ alpha * lam * s by have := hb.2; positivity)
      linarith
    have hm2 : alpha * (lam * s) < ((TeleDriving.ScarceFleet.mLam alpha s lam : ℕ) : ℝ) + 1 := by
      unfold TeleDriving.ScarceFleet.mLam
      have := Nat.lt_floor_add_one (alpha * lam * s)
      linarith
    exact (key s lam alpha _ hs hb.2 ha1 ha2 (le_trans (le_max_left _ _) hb.1)
      (le_trans (le_max_right _ _) hb.1) hm1 hm2 _ _ h1 h12 h2 r1 r2).1
  · filter_upwards [hq, hbig] with lam h hb
    obtain ⟨h1, h12, h2, r1, r2⟩ := h
    have hm1 : ((TeleDriving.ScarceFleet.mLam alpha s lam : ℕ) : ℝ) ≤ alpha * (lam * s) := by
      unfold TeleDriving.ScarceFleet.mLam
      have := Nat.floor_le (show 0 ≤ alpha * lam * s by have := hb.2; positivity)
      linarith
    have hm2 : alpha * (lam * s) < ((TeleDriving.ScarceFleet.mLam alpha s lam : ℕ) : ℝ) + 1 := by
      unfold TeleDriving.ScarceFleet.mLam
      have := Nat.lt_floor_add_one (alpha * lam * s)
      linarith
    exact (key s lam alpha _ hs hb.2 ha1 ha2 (le_trans (le_max_left _ _) hb.1)
      (le_trans (le_max_right _ _) hb.1) hm1 hm2 _ _ h1 h12 h2 r1 r2).2

end TeleDriving.AsymIntermediate

theorem solution (s alpha : ℝ) (hs : 0 < s) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    (q1 q2 : ℝ → ℝ)
    (hq : ∀ᶠ lam in Filter.atTop,
      lam * s ≤ q1 lam ∧ q1 lam < q2 lam ∧ q2 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q1 lam) = 1 ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q2 lam) = 1) :
    Filter.Tendsto
      (fun lam : ℝ => ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ ⌊q2 lam⌋₊,
        TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ))
      Filter.atTop (nhds 0) :=
  TeleDriving.AsymIntermediate.main s alpha hs ha1 ha2 q1 q2 hq
