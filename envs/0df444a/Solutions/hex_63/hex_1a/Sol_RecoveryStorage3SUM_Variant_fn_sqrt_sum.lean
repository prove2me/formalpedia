-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.fn_sqrt_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:31:33.346195+00:00
-- url     : https://prove2.me/submissions/a0947819-10c8-40c0-ba5c-6da511cc27ae

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec
import Theorems.hex_a6.hex_de.Thm_RecoveryStorage3SUM_Variant_collision

set_option autoImplicit false

namespace RS3_F5s
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant

lemma iroot_pow_le (x v : ℕ) (hv : 0 < v) : iroot x v ^ v ≤ x := by
  unfold iroot
  exact Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (Nat.zero_le x)
    (by simp [Nat.pos_iff_ne_zero.mp hv])

lemma le_iroot (x v r : ℕ) (hv : 0 < v) (h : r ^ v ≤ x) : r ≤ iroot x v := by
  unfold iroot
  refine Nat.le_findGreatest (P := fun r => r ^ v ≤ x) ?_ h
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  · exact le_trans (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hv) r) h

lemma rootP_le (n u v : ℕ) (hv : 0 < v) :
    (rootP n u v : ℝ) ≤ (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) := by
  have h := iroot_pow_le (n ^ u) v hv
  have h' : ((rootP n u v : ℝ)) ^ v ≤ ((n : ℝ) ^ u) := by
    unfold rootP; exact_mod_cast h
  have hv' : v ≠ 0 := Nat.pos_iff_ne_zero.mp hv
  calc (rootP n u v : ℝ) = (((rootP n u v : ℝ)) ^ v) ^ ((v : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) hv').symm
    _ ≤ ((n : ℝ) ^ u) ^ ((v : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h' (by positivity)
    _ = (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]

lemma floor_le_rootP (n u v : ℕ) (hv : 0 < v) :
    ⌊(n : ℝ) ^ ((u : ℝ) / (v : ℝ))⌋₊ ≤ rootP n u v := by
  unfold rootP
  apply le_iroot _ _ _ hv
  have hv' : v ≠ 0 := Nat.pos_iff_ne_zero.mp hv
  have h1 : (⌊(n : ℝ) ^ ((u : ℝ) / (v : ℝ))⌋₊ : ℝ) ≤ (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) :=
    Nat.floor_le (by positivity)
  have h2 : ((⌊(n : ℝ) ^ ((u : ℝ) / (v : ℝ))⌋₊ : ℝ)) ^ v ≤ ((n : ℝ) ^ ((u : ℝ) / (v : ℝ))) ^ v :=
    pow_le_pow_left₀ (by positivity) h1 v
  have h3 : ((n : ℝ) ^ ((u : ℝ) / (v : ℝ))) ^ v = (n : ℝ) ^ u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [div_mul_cancel₀ _ (by exact_mod_cast hv'), Real.rpow_natCast]
  rw [h3] at h2
  exact_mod_cast h2

lemma max_one_rootP_ge (n u v : ℕ) (hv : 0 < v) :
    (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) / 2 ≤ ((max 1 (rootP n u v) : ℕ) : ℝ) := by
  set x := (n : ℝ) ^ ((u : ℝ) / (v : ℝ))
  have hfl := floor_le_rootP n u v hv
  have h1 : (⌊x⌋₊ : ℝ) ≤ ((max 1 (rootP n u v) : ℕ) : ℝ) := by
    exact_mod_cast le_trans hfl (le_max_right _ _)
  have h2 : (1 : ℝ) ≤ ((max 1 (rootP n u v) : ℕ) : ℝ) := by
    exact_mod_cast le_max_left _ _
  have h3 := Nat.sub_one_lt_floor x
  by_cases hx : x < 2
  · linarith
  · linarith

lemma lg_le_log (n : ℕ) : (lg n : ℝ) ≤ 3 * Real.log ((n : ℝ) + 2) := by
  have h1 := Real.natLog_le_logb (n + 2) 2
  have hl2 := Real.log_two_gt_d9
  have hN : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlN : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) hN
  have hl2p : 0 < Real.log 2 := by linarith
  unfold lg
  push_cast at h1 ⊢
  rw [Real.logb] at h1
  have h4 : Real.log ((n : ℝ) + 2) / Real.log 2 ≤ 3 / 2 * Real.log ((n : ℝ) + 2) := by
    rw [div_le_iff₀ hl2p]; nlinarith
  have h5 : (1 : ℝ) ≤ 3 / 2 * Real.log ((n : ℝ) + 2) := by nlinarith
  linarith

lemma log_le_lg (n : ℕ) : Real.log ((n : ℝ) + 2) ≤ (lg n : ℝ) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
  have h' : ((n : ℝ) + 2) < (2 : ℝ) ^ (lg n) := by
    unfold lg; exact_mod_cast h
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow] at this
  have hlg : (0 : ℝ) ≤ lg n := Nat.cast_nonneg _
  nlinarith

lemma one_le_lg (n : ℕ) : (1 : ℝ) ≤ (lg n : ℝ) := by
  unfold lg; push_cast; linarith [(Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)]


lemma param_bounds (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    (cfg.Rp n : ℝ) ≤ ((n : ℝ) + 2) ^ (3 / 2 + (cfg.a : ℝ) / cfg.c) * (lg n : ℝ) ^ 3 ∧
    (cfg.L n : ℝ) ≤ 6 * ((n : ℝ) + 2) ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) * (lg n : ℝ) ^ 2 ∧
    ((n : ℝ) + 2) ^ (2 * ((cfg.a : ℝ) / cfg.c)) / 6 ≤ (cfg.T n : ℝ) ∧
    0 ≤ (cfg.a : ℝ) / cfg.c ∧ (cfg.a : ℝ) / cfg.c ≤ 1 / 2 := by
  have hc' : (0 : ℝ) < cfg.c := by exact_mod_cast hc
  have hac' : 2 * (cfg.a : ℝ) ≤ cfg.c := by exact_mod_cast hac
  have hα0 : 0 ≤ (cfg.a : ℝ) / cfg.c := by positivity
  have hα1 : (cfg.a : ℝ) / cfg.c ≤ 1 / 2 := by
    rw [div_le_iff₀ hc']; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN : (n : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  refine ⟨?_, ?_, ?_, hα0, hα1⟩
  · unfold Cfg.Rp
    push_cast
    have h := rootP_le n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) (by omega)
    have he : ((3 * cfg.c + 2 * cfg.a : ℕ) : ℝ) / ((2 * cfg.c : ℕ) : ℝ) =
        3 / 2 + (cfg.a : ℝ) / cfg.c := by
      push_cast; field_simp
    rw [he] at h
    have h2 : (n : ℝ) ^ (3 / 2 + (cfg.a : ℝ) / cfg.c) ≤ ((n : ℝ) + 2) ^ (3 / 2 + (cfg.a : ℝ) / cfg.c) :=
      Real.rpow_le_rpow hn0 hnN (by linarith)
    have : (0 : ℝ) ≤ (lg n : ℝ) ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_right (le_trans h h2) this
  · unfold Cfg.L Cfg.tau
    push_cast
    have h := rootP_le n (cfg.c - 2 * cfg.a) (2 * cfg.c) (by omega)
    have he : ((cfg.c - 2 * cfg.a : ℕ) : ℝ) / ((2 * cfg.c : ℕ) : ℝ) = 1 / 2 - (cfg.a : ℝ) / cfg.c := by
      rw [Nat.cast_sub hac]; push_cast; field_simp
    rw [he] at h
    have h2 : (n : ℝ) ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) ≤ ((n : ℝ) + 2) ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) :=
      Real.rpow_le_rpow hn0 hnN (by linarith)
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) :=
      Real.one_le_rpow hN1 (by linarith)
    have hm : (max (1 : ℝ) (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c) : ℝ)) ≤
        ((n : ℝ) + 2) ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) := max_le h3 (le_trans h h2)
    have : (0 : ℝ) ≤ (lg n : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hm this
    linarith
  · unfold Cfg.T
    have h := max_one_rootP_ge n (2 * cfg.a) cfg.c hc
    have he : ((2 * cfg.a : ℕ) : ℝ) / ((cfg.c : ℕ) : ℝ) = 2 * ((cfg.a : ℝ) / cfg.c) := by
      push_cast; ring
    rw [he] at h
    have h3 : ((n : ℝ) + 2) / 3 ≤ (n : ℝ) := by linarith
    have h4 : (((n : ℝ) + 2) / 3) ^ (2 * ((cfg.a : ℝ) / cfg.c)) ≤ (n : ℝ) ^ (2 * ((cfg.a : ℝ) / cfg.c)) :=
      Real.rpow_le_rpow (by positivity) h3 (by linarith)
    rw [Real.div_rpow (by positivity) (by norm_num)] at h4
    have h5 : (3 : ℝ) ^ (2 * ((cfg.a : ℝ) / cfg.c)) ≤ 3 := by
      calc (3 : ℝ) ^ (2 * ((cfg.a : ℝ) / cfg.c)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 := Real.rpow_one 3
    have h6 : (0 : ℝ) < (3 : ℝ) ^ (2 * ((cfg.a : ℝ) / cfg.c)) := by positivity
    have h7 : ((n : ℝ) + 2) ^ (2 * ((cfg.a : ℝ) / cfg.c)) / 3 ≤
        ((n : ℝ) + 2) ^ (2 * ((cfg.a : ℝ) / cfg.c)) / (3 : ℝ) ^ (2 * ((cfg.a : ℝ) / cfg.c)) :=
      div_le_div_of_nonneg_left (by positivity) h6 h5
    linarith

/-- Per-structure bound from the collision count. -/
lemma term_le (X B R : Finset ℤ) (p : ℕ) (hp : 0 < p) (T : ℝ) (hT : 0 < T) :
    Real.sqrt (((2 * p : ℕ) : ℝ) ^ 3 * collisionProb (2 * p) (paddedMap X B R p) / T) ≤
      Real.sqrt (2 * (p : ℝ) * (((∑ r ∈ Finset.range p, (unmarkedClass X B R p r).card ^ 2 : ℕ) : ℝ)
        + 4 * p) / T) := by
  apply Real.sqrt_le_sqrt
  have hc := collision X B R p
  have hc' : (((Finset.range (2 * p) ×ˢ Finset.range (2 * p)).filter
        fun x => paddedMap X B R p x.1 = paddedMap X B R p x.2).card : ℝ) ≤
      ((∑ r ∈ Finset.range p, (unmarkedClass X B R p r).card ^ 2 : ℕ) : ℝ) + 4 * p := by
    exact_mod_cast hc
  unfold collisionProb
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply div_le_div_of_nonneg_right _ hT.le
  have h2 : ((2 * p : ℕ) : ℝ) ^ 3 *
      ((((Finset.range (2 * p) ×ˢ Finset.range (2 * p)).filter
        fun x => paddedMap X B R p x.1 = paddedMap X B R p x.2).card : ℝ) / ((2 * p : ℕ) : ℝ) ^ 2) =
      2 * p * (((Finset.range (2 * p) ×ˢ Finset.range (2 * p)).filter
        fun x => paddedMap X B R p x.1 = paddedMap X B R p x.2).card : ℝ) := by
    push_cast; field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left hc' (by positivity)

/-- Cauchy–Schwarz over the parts of one partition. -/
lemma parts_bound {A : Finset ℤ} {L : ℕ} (B R : Finset ℤ) (p : ℕ) (hp0 : 0 < p) (π : A → Fin L)
    (Tn θ : ℝ) (hTn : 0 < Tn) (hsl : (squaredLoad B R p π : ℝ) ≤ θ) :
    ∑ i : Fin L, Real.sqrt (((2 * p : ℕ) : ℝ) ^ 3 *
        collisionProb (2 * p) (paddedMap (part π i) B R p) / Tn) ≤
      Real.sqrt (2 * (p : ℝ) * (θ + 4 * p * (L : ℝ)) / Tn * (L : ℝ)) := by
  have h1 := fun i : Fin L => term_le (part π i) B R p hp0 Tn hTn
  refine le_trans (Finset.sum_le_sum fun i _ => h1 i) ?_
  have hf0 : ∀ i : Fin L, 0 ≤ 2 * (p : ℝ) * (((∑ r ∈ Finset.range p,
      (unmarkedClass (part π i) B R p r).card ^ 2 : ℕ) : ℝ) + 4 * p) / Tn := fun i => by positivity
  have h2 := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin L)) hf0 (fun _ => zero_le_one)
  simp only [Real.sqrt_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  refine le_trans h2 ?_
  rw [← Real.sqrt_mul' _ (Nat.cast_nonneg L)]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg L)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hTn.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (squaredLoad B R p π : ℝ) = ∑ i : Fin L, ((∑ r ∈ Finset.range p,
      (unmarkedClass (part π i) B R p r).card ^ 2 : ℕ) : ℝ) := by
    unfold squaredLoad load; push_cast; rfl
  rw [← this]
  nlinarith

/-- The arithmetic of the parameters. -/
lemma arith (N lgR α Rp Lr Th Tn p : ℝ) (hN : 0 < N) (hlg : 1 ≤ lgR) (hp : 0 ≤ p) (hLr : 0 ≤ Lr)
    (hRp : Rp ≤ N ^ (3 / 2 + α) * lgR ^ 3) (hL : Lr ≤ 6 * N ^ (1 / 2 - α) * lgR ^ 2)
    (hT : N ^ (2 * α) / 6 ≤ Tn) (hTn : 0 < Tn) (hθ : Th ≤ 2 * N ^ 2 * lgR ^ 5) (hpR : 2 * p ≤ 4 * Rp) :
    Real.sqrt (2 * p * (Th + 4 * p * Lr) / Tn * Lr) ≤ 85 * N ^ (2 - α) * lgR ^ 5 := by
  have hAB : N ^ (3 / 2 + α) * N ^ (1 / 2 - α) = N ^ 2 := by
    rw [← Real.rpow_add hN, show (3 / 2 + α) + (1 / 2 - α) = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hFE : (N ^ (2 - α)) ^ 2 * N ^ (2 * α) = N ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN,
      show (2 - α) * ((2 : ℕ) : ℝ) + 2 * α = ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hA0 : 0 ≤ N ^ (3 / 2 + α) := by positivity
  have hB0 : 0 ≤ N ^ (1 / 2 - α) := by positivity
  have hF0 : 0 ≤ N ^ (2 - α) := by positivity
  have hE0 : 0 ≤ N ^ (2 * α) := by positivity
  have hQ : 2 * p * Lr ≤ 24 * N ^ 2 * lgR ^ 5 := by
    calc 2 * p * Lr ≤ (4 * (N ^ (3 / 2 + α) * lgR ^ 3)) * (6 * N ^ (1 / 2 - α) * lgR ^ 2) := by
          apply mul_le_mul _ hL hLr (by positivity)
          linarith
      _ = 24 * (N ^ (3 / 2 + α) * N ^ (1 / 2 - α)) * lgR ^ 5 := by ring
      _ = 24 * N ^ 2 * lgR ^ 5 := by rw [hAB]
  have hQ0 : 0 ≤ 2 * p * Lr := by positivity
  have hfin : 2 * p * (Th + 4 * p * Lr) / Tn * Lr ≤ (85 * N ^ (2 - α) * lgR ^ 5) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hTn]
    have e1 : 2 * p * (Th + 4 * p * Lr) * Lr = (2 * p * Lr) * (Th + 2 * (2 * p * Lr)) := by ring
    rw [e1]
    have hX : Th + 2 * (2 * p * Lr) ≤ 50 * N ^ 2 * lgR ^ 5 := by linarith
    have hkey : (2 * p * Lr) * (Th + 2 * (2 * p * Lr)) ≤ 1200 * N ^ 4 * lgR ^ 10 := by
      rcases le_or_gt 0 (Th + 2 * (2 * p * Lr)) with hX0 | hX0
      · calc (2 * p * Lr) * (Th + 2 * (2 * p * Lr))
            ≤ (24 * N ^ 2 * lgR ^ 5) * (50 * N ^ 2 * lgR ^ 5) :=
              mul_le_mul hQ hX hX0 (by positivity)
          _ = 1200 * N ^ 4 * lgR ^ 10 := by ring
      · have : (2 * p * Lr) * (Th + 2 * (2 * p * Lr)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hQ0 hX0.le
        have : (0 : ℝ) ≤ 1200 * N ^ 4 * lgR ^ 10 := by positivity
        linarith
    calc (2 * p * Lr) * (Th + 2 * (2 * p * Lr)) ≤ 1200 * N ^ 4 * lgR ^ 10 := hkey
      _ ≤ 7225 * N ^ 4 * lgR ^ 10 / 6 := by
          have : (0 : ℝ) ≤ N ^ 4 * lgR ^ 10 := by positivity
          nlinarith
      _ = 7225 * ((N ^ (2 - α)) ^ 2 * N ^ (2 * α)) * lgR ^ 10 / 6 := by rw [hFE]
      _ = (85 * N ^ (2 - α) * lgR ^ 5) ^ 2 * (N ^ (2 * α) / 6) := by ring
      _ ≤ (85 * N ^ (2 - α) * lgR ^ 5) ^ 2 * Tn := mul_le_mul_of_nonneg_left hT (by positivity)
  calc _ ≤ Real.sqrt ((85 * N ^ (2 - α) * lgR ^ 5) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = 85 * N ^ (2 - α) * lgR ^ 5 := Real.sqrt_sq (by positivity)

lemma jk_bound (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n)
    {A : Finset ℤ} (B R : Finset ℤ) (x : ℕ × (Fin (cfg.K n) → A → Fin (cfg.L n)))
    (hx : x ∈ passingAttemptsP A B R (cfg.Rp n) (theta n) (cfg.K n) (cfg.L n)) (k : Fin (cfg.K n)) :
    ∑ i : Fin (cfg.L n), Real.sqrt (((2 * x.1 : ℕ) : ℝ) ^ 3 *
        collisionProb (2 * x.1) (gMap B R x k i) / (cfg.T n : ℝ)) ≤
      85 * ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg n : ℝ) ^ 5 := by
  obtain ⟨hRp, hL, hT, _, _⟩ := param_bounds cfg hc hac n hn
  unfold passingAttemptsP attemptSpaceP at hx
  simp only [Finset.mem_filter, Finset.mem_product] at hx
  obtain ⟨⟨hprime, _⟩, hload⟩ := hx
  unfold primeSpaceP at hprime
  simp only [Finset.mem_filter, Finset.mem_Ico] at hprime
  obtain ⟨⟨_, hp2⟩, hpp⟩ := hprime
  have hTpos : (0 : ℝ) < (cfg.T n : ℝ) := by
    unfold Cfg.T; exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hsl : (squaredLoad B R x.1 (x.2 k) : ℝ) ≤ (theta n : ℝ) := by exact_mod_cast hload k
  have h1 := parts_bound B R x.1 hpp.pos (x.2 k) (cfg.T n : ℝ) (theta n : ℝ) hTpos hsl
  refine le_trans h1 ?_
  have hlg1 : (1 : ℝ) ≤ (lg n : ℝ) := one_le_lg n
  have hnN : (n : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hθ : (theta n : ℝ) ≤ 2 * ((n : ℝ) + 2) ^ 2 * (lg n : ℝ) ^ 5 := by
    unfold theta; push_cast
    have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnN 2
    have h2 : (lg n : ℝ) ^ 2 ≤ (lg n : ℝ) ^ 5 := pow_le_pow_right₀ hlg1 (by norm_num)
    have : (0 : ℝ) ≤ (lg n : ℝ) ^ 2 := by positivity
    have : (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by positivity
    calc 2 * (n : ℝ) ^ 2 * (lg n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) + 2) ^ 2 * (lg n : ℝ) ^ 2 := by nlinarith
      _ ≤ 2 * ((n : ℝ) + 2) ^ 2 * (lg n : ℝ) ^ 5 := by nlinarith
  have hpR : 2 * (x.1 : ℝ) ≤ 4 * (cfg.Rp n : ℝ) := by
    have : (x.1 : ℝ) < 2 * (cfg.Rp n : ℝ) := by exact_mod_cast hp2
    linarith
  exact arith _ _ _ _ _ _ _ _ (by positivity) hlg1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hRp hL hT
    hTpos hθ hpR

lemma main_n (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n)
    {A : Finset ℤ} (B R : Finset ℤ) (runs : Fin (cfg.J n) → ℕ × (Fin (cfg.K n) → A → Fin (cfg.L n)))
    (hpass : ∀ j, runs j ∈ passingAttemptsP A B R (cfg.Rp n) (theta n) (cfg.K n) (cfg.L n)) :
    ∑ x : Fin (cfg.J n) × Fin (cfg.K n) × Fin (cfg.L n),
        Real.sqrt (((2 * (runs x.1).1 : ℕ) : ℝ) ^ 3 *
          collisionProb (2 * (runs x.1).1) (gMap B R (runs x.1) x.2.1 x.2.2) / (cfg.T n : ℝ)) ≤
      ((cfg.cJ * cfg.cK : ℕ) + 1 : ℝ) * 85 * 3 ^ 7 * ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
        Real.log ((n : ℝ) + 2) ^ 7 := by
  rw [Fintype.sum_prod_type]
  have hsum : ∀ j : Fin (cfg.J n), ∑ y : Fin (cfg.K n) × Fin (cfg.L n),
      Real.sqrt (((2 * (runs (j, y).1).1 : ℕ) : ℝ) ^ 3 *
        collisionProb (2 * (runs (j, y).1).1) (gMap B R (runs (j, y).1) (j, y).2.1 (j, y).2.2) /
          (cfg.T n : ℝ)) ≤ ∑ k : Fin (cfg.K n),
            85 * ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg n : ℝ) ^ 5 := by
    intro j
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun k _ => jk_bound cfg hc hac n hn B R (runs j) (hpass j) k
  refine le_trans (Finset.sum_le_sum fun j _ => hsum j) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Cfg.J Cfg.K
  push_cast
  have hlog := lg_le_log n
  have hlg1 : (1 : ℝ) ≤ (lg n : ℝ) := one_le_lg n
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlogp : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg hN1
  have hl7 : (lg n : ℝ) ^ 7 ≤ (3 * Real.log ((n : ℝ) + 2)) ^ 7 :=
    pow_le_pow_left₀ (by linarith) hlog 7
  have hF0 : 0 ≤ ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) := by positivity
  have hcc : (0 : ℝ) ≤ (cfg.cJ : ℝ) * cfg.cK := by positivity
  calc (cfg.cJ : ℝ) * (lg n : ℝ) * ((cfg.cK : ℝ) * (lg n : ℝ) *
        (85 * ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg n : ℝ) ^ 5))
      = ((cfg.cJ : ℝ) * cfg.cK) * 85 * ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg n : ℝ) ^ 7 := by
        ring
    _ ≤ ((cfg.cJ : ℝ) * cfg.cK + 1) * 85 * ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
          (3 * Real.log ((n : ℝ) + 2)) ^ 7 := by
        have : (0 : ℝ) ≤ (lg n : ℝ) ^ 7 := by positivity
        have h1 : ((cfg.cJ : ℝ) * cfg.cK) * 85 * ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) ≤
            ((cfg.cJ : ℝ) * cfg.cK + 1) * 85 * ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) := by
          nlinarith
        exact mul_le_mul h1 hl7 this (by positivity)
    _ = ((cfg.cJ : ℝ) * cfg.cK + 1) * 85 * 3 ^ 7 * ((n : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
          Real.log ((n : ℝ) + 2) ^ 7 := by ring

theorem main (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) :
    ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ (as bs : List ℤ), as.Nodup → bs.Nodup →
      bs.length = as.length → 1 ≤ as.length → ∀ (R : Finset ℤ)
      (runs : Fin (cfg.J as.length) →
        ℕ × (Fin (cfg.K as.length) → as.toFinset → Fin (cfg.L as.length))),
      (∀ j, runs j ∈ passingAttemptsP as.toFinset bs.toFinset R (cfg.Rp as.length)
        (theta as.length) (cfg.K as.length) (cfg.L as.length)) →
      ∑ x : Fin (cfg.J as.length) × Fin (cfg.K as.length) × Fin (cfg.L as.length),
          Real.sqrt (((2 * (runs x.1).1 : ℕ) : ℝ) ^ 3 *
            collisionProb (2 * (runs x.1).1) (gMap bs.toFinset R (runs x.1) x.2.1 x.2.2) /
              (cfg.T as.length : ℝ)) ≤
        C * ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
          Real.log ((as.length : ℝ) + 2) ^ e := by
  refine ⟨7, ((cfg.cJ * cfg.cK : ℕ) + 1 : ℝ) * 85 * 3 ^ 7, by positivity, ?_⟩
  intro as bs _ _ _ hn R runs hpass
  exact main_n cfg hc hac as.length hn bs.toFinset R runs hpass

end RS3_F5s

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant in
theorem solution (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) :
    ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ (as bs : List ℤ), as.Nodup → bs.Nodup →
      bs.length = as.length → 1 ≤ as.length → ∀ (R : Finset ℤ)
      (runs : Fin (cfg.J as.length) →
        ℕ × (Fin (cfg.K as.length) → as.toFinset → Fin (cfg.L as.length))),
      (∀ j, runs j ∈ passingAttemptsP as.toFinset bs.toFinset R (cfg.Rp as.length)
        (theta as.length) (cfg.K as.length) (cfg.L as.length)) →
      ∑ x : Fin (cfg.J as.length) × Fin (cfg.K as.length) × Fin (cfg.L as.length),
          Real.sqrt (((2 * (runs x.1).1 : ℕ) : ℝ) ^ 3 *
            collisionProb (2 * (runs x.1).1) (gMap bs.toFinset R (runs x.1) x.2.1 x.2.2) /
              (cfg.T as.length : ℝ)) ≤
        C * ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
          Real.log ((as.length : ℝ) + 2) ^ e :=
  RS3_F5s.main cfg hc hac
