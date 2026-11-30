-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.cost_ok
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:14.365885+00:00
-- url     : https://prove2.me/submissions/4e320afe-f8c9-441f-81e0-3b398e38b5bd

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR
import Theorems.hex_63.hex_1a.Thm_RecoveryStorage3SUM_Variant_fn_sqrt_sum
import Theorems.hex_0a.hex_1d.Thm_RecoveryStorage3SUM_FN_fn_param_bounds

set_option autoImplicit false

namespace RS3_PR7
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant RecoveryStorage3SUM.PR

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

lemma storedList_len (N T D : ℕ) (f dr : ℕ → ℕ) :
    (storedList N T D f dr).length = if rainbowRegime (params N T D f) then
      6 + (params N T D f).ell * ((params N T D f).t * 2) + (params N T D f).ell * ((params N T D f).m * 2)
      else 6 + N := by
  unfold storedList
  by_cases h : rainbowRegime (params N T D f)
  · simp only [h, if_true]
    simp [List.length_flatMap, tablePairs, List.length_mergeSort]
    ring
  · simp only [h, if_false]
    simp; ring

lemma lg_le (n : ℕ) : lg n ≤ n + 2 := by
  unfold lg
  have := Nat.log_lt_of_lt_pow (b := 2) (y := n + 2) (x := n + 2) (by omega) Nat.lt_two_pow_self
  omega

lemma ws_bound (D : ℕ) (hD : 1 ≤ D) : ∃ K' : ℝ, 0 < K' ∧ ∀ (N T : ℕ) (f dr : ℕ → ℕ), 1 ≤ N → 1 ≤ T →
    T ≤ N → IsSelfMap N f →
    ((storedList N T D f dr).length : ℝ) ≤ 6 + 2 * K' * (Real.log ((N : ℝ) + 2) ^ 2 *
      Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))) := by
  obtain ⟨K', hK', h⟩ := fn_param_bounds D hD
  refine ⟨K', hK', ?_⟩
  intro N T f dr h1 h2 h3 h4
  have h := h N T f h1 h2 h3 h4
  simp only at h
  obtain ⟨_, _, _, _, _, hr, hnr⟩ := h
  have hS0 : 0 ≤ Real.log ((N : ℝ) + 2) ^ 2 * Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) := by
    positivity
  rw [storedList_len]
  split_ifs with hreg
  · obtain ⟨_, _, _, _, _, _, hlm, _, _⟩ := hr hreg
    push_cast at hlm ⊢
    nlinarith
  · have := hnr hreg
    push_cast
    nlinarith

lemma selfmap (X B R : Finset ℤ) (p : ℕ) (hp : 0 < p) : IsSelfMap (2 * p) (paddedMap X B R p) := by
  intro x _
  have hres : ∀ z : ℤ, residue p z < p := by
    intro z
    unfold residue
    have h0 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have h1 : z % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
    omega
  unfold paddedMap
  have h1 : x % p < p := Nat.mod_lt _ hp
  split
  · split_ifs
    all_goals first
      | omega
      | exact lt_of_lt_of_le (hres _) (by omega : p ≤ 2 * p)
  · omega

lemma T_le_n (cfg : Cfg) (hac : 2 * cfg.a ≤ cfg.c) (hc : 0 < cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    cfg.T n ≤ n := by
  unfold Cfg.T
  refine max_le hn ?_
  have h := iroot_pow_le (n ^ (2 * cfg.a)) cfg.c hc
  have h2 : n ^ (2 * cfg.a) ≤ n ^ cfg.c := Nat.pow_le_pow_right hn hac
  unfold rootP
  exact (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hc)).mp (le_trans h h2)

lemma n_le_Rp (cfg : Cfg) (hc : 0 < cfg.c) (n : ℕ) (hn : 1 ≤ n) : n ≤ cfg.Rp n := by
  unfold Cfg.Rp rootP
  have h1 : n ≤ iroot (n ^ (3 * cfg.c + 2 * cfg.a)) (2 * cfg.c) :=
    le_iroot _ _ _ (by omega) (Nat.pow_le_pow_right hn (by omega))
  have h2 : 1 ≤ lg n ^ 3 := Nat.one_le_pow _ _ (Cfg.lg_pos n)
  nlinarith

lemma log_bound (cfg : Cfg) (n p : ℕ) (hp : p < 2 * cfg.Rp n) :
    Real.log (((2 * p : ℕ) : ℝ) + 2) ≤ ((3 * cfg.c + 2 * cfg.a + 6 : ℕ) : ℝ) * (lg n : ℝ) := by
  set u := 3 * cfg.c + 2 * cfg.a
  have hr : rootP n u (2 * cfg.c) ≤ (n + 2) ^ u := by
    unfold rootP iroot
    exact le_trans (Nat.findGreatest_le _) (Nat.pow_le_pow_left (by omega) u)
  have hl : lg n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (lg_le n) 3
  have hRp : cfg.Rp n ≤ (n + 2) ^ u * (n + 2) ^ 3 := by
    unfold Cfg.Rp; exact Nat.mul_le_mul hr hl
  have h8 : 8 ≤ (n + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hM : 1 ≤ (n + 2) ^ u * (n + 2) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnat : 2 * p + 2 ≤ (n + 2) ^ (u + 6) := by
    have e : (n + 2) ^ (u + 6) = ((n + 2) ^ u * (n + 2) ^ 3) * (n + 2) ^ 3 := by ring
    rw [e]; nlinarith
  have hreal : ((2 * p : ℕ) : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ (u + 6) := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  have h2 := log_le_lg n
  have hu : (0 : ℝ) ≤ ((u + 6 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc Real.log (((2 * p : ℕ) : ℝ) + 2) ≤ ((u + 6 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := hlog
    _ ≤ ((u + 6 : ℕ) : ℝ) * (lg n : ℝ) := mul_le_mul_of_nonneg_left h2 hu

lemma r1_pow (cfg : Cfg) (hc : 0 < cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    (max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c))) ^ (2 * cfg.c) ≤ n ^ (cfg.c - 2 * cfg.a) := by
  rcases le_total (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) 1 with h | h
  · rw [max_eq_left h, one_pow]; exact Nat.one_le_pow _ _ hn
  · rw [max_eq_right h]; exact iroot_pow_le _ _ (by omega)

lemma r1_le (cfg : Cfg) (hc : 0 < cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) ≤ n := by
  have h := r1_pow cfg hc n hn
  have h2 : n ^ (cfg.c - 2 * cfg.a) ≤ n ^ (2 * cfg.c) := Nat.pow_le_pow_right hn (by omega)
  exact (Nat.pow_le_pow_iff_left (by omega : 2 * cfg.c ≠ 0)).mp (le_trans h h2)

lemma r13 (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) * rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c)
      ≤ n ^ 2 := by
  have h1 := r1_pow cfg hc n hn
  have h3 : rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) ^ (2 * cfg.c) ≤
      n ^ (3 * cfg.c + 2 * cfg.a) := iroot_pow_le _ _ (by omega)
  have e : n ^ (cfg.c - 2 * cfg.a) * n ^ (3 * cfg.c + 2 * cfg.a) = (n ^ 2) ^ (2 * cfg.c) := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  refine (Nat.pow_le_pow_iff_left (by omega : 2 * cfg.c ≠ 0)).mp ?_
  rw [mul_pow, ← e]; exact Nat.mul_le_mul h1 h3

lemma r3_le (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) ≤ n ^ 2 :=
  le_trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)))
    (r13 cfg hc hac n hn)

lemma L_le (cfg : Cfg) (hc : 0 < cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    cfg.L n ≤ 6 * (n + 2) * lg n ^ 2 := by
  unfold Cfg.L Cfg.tau
  have := r1_le cfg hc n hn
  calc 6 * (max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) * lg n ^ 2)
      ≤ 6 * ((n + 2) * lg n ^ 2) := by gcongr; omega
    _ = 6 * (n + 2) * lg n ^ 2 := by ring

lemma Rp_le (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    cfg.Rp n ≤ n ^ 2 * lg n ^ 3 := by
  unfold Cfg.Rp
  have := r3_le cfg hc hac n hn
  gcongr

lemma LRp_le (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    cfg.L n * cfg.Rp n ≤ 6 * (n ^ 2 * lg n ^ 5) := by
  unfold Cfg.L Cfg.tau Cfg.Rp
  have := r13 cfg hc hac n hn
  calc 6 * (max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) * lg n ^ 2) *
        (rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) * lg n ^ 3)
      = 6 * ((max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) *
          rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c)) * lg n ^ 5) := by ring
    _ ≤ 6 * (n ^ 2 * lg n ^ 5) := by gcongr

lemma lgRp_le (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    lg (cfg.Rp n) ≤ 5 * lg n := by
  have hR := Rp_le cfg hc hac n hn
  have hl := lg_le n
  have h3 : lg n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left hl 3
  have h4 : n ^ 2 * lg n ^ 3 ≤ n ^ 2 * (n + 2) ^ 3 := Nat.mul_le_mul_left _ h3
  have h5 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h6 : n ^ 2 + 2 ≤ (n + 2) ^ 2 := by nlinarith
  have h7 : (n ^ 2 + 2) * (n + 2) ^ 3 ≤ (n + 2) ^ 2 * (n + 2) ^ 3 := Nat.mul_le_mul_right _ h6
  have h1 : cfg.Rp n + 2 ≤ (n + 2) ^ 5 := by
    have e : (n + 2) ^ 5 = (n + 2) ^ 2 * (n + 2) ^ 3 := by ring
    have e2 : (n ^ 2 + 2) * (n + 2) ^ 3 = n ^ 2 * (n + 2) ^ 3 + 2 * (n + 2) ^ 3 := by ring
    omega
  have h2 : (n + 2) ^ 5 < 2 ^ (5 * lg n) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) (n + 2)) (by norm_num)
  show Nat.log 2 (cfg.Rp n + 2) + 1 ≤ 5 * lg n
  have := Nat.log_lt_of_lt_pow (b := 2) (by omega) (lt_of_le_of_lt h1 h2)
  omega

lemma lpow (l k E : ℕ) (hl : 1 ≤ l) (hk : k ≤ E) : l ^ k ≤ l ^ E := Nat.pow_le_pow_right hl hk

def Mb (cfg : Cfg) : ℕ := 40 + cfg.cJ * cfg.cA * (7 * cfg.cK + 1) + cfg.cJ * (1 + 6 * cfg.cK)

lemma base_le (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    (n + 1) + (n + 1) ^ 2 + (n + 1) + (n + 1) ^ 2 * lg n + (cfg.Rp n + 1) * lg (cfg.Rp n) +
      (cfg.J n * cfg.NA n * (cfg.K n * ((n + 1) ^ 2 + cfg.L n) + 1) + cfg.L n * (2 * cfg.Rp n) + 1) +
      ((n + 1) + cfg.J n * (1 + cfg.K n * cfg.L n * (n + 1)) + 1) ≤
      Mb cfg * ((n + 2) ^ 2 * lg n ^ 8) := by
  set l := lg n with hl
  set P := (n + 2) ^ 2 with hP
  have hl1 : 1 ≤ l := Cfg.lg_pos n
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hn2 : n + 2 ≤ P := by rw [hP]; nlinarith
  have hn1 : (n + 1) ^ 2 ≤ P := Nat.pow_le_pow_left (by omega) 2
  have hnn : n ^ 2 ≤ P := Nat.pow_le_pow_left (by omega) 2
  set Z := P * l ^ 8 with hZ
  have hPZ : ∀ k, k ≤ 8 → P * l ^ k ≤ Z := fun k hk => Nat.mul_le_mul_left _ (lpow l k 8 hl1 hk)
  have hZ1 : P ≤ Z := by have := hPZ 0 (by norm_num); simpa using this
  have hL : cfg.L n ≤ 6 * (n + 2) * l ^ 2 := L_le cfg hc n hn
  have hR : cfg.Rp n ≤ n ^ 2 * l ^ 3 := Rp_le cfg hc hac n hn
  have hLR : cfg.L n * cfg.Rp n ≤ 6 * (n ^ 2 * l ^ 5) := LRp_le cfg hc hac n hn
  have hlR : lg (cfg.Rp n) ≤ 5 * l := lgRp_le cfg hc hac n hn
  have hJ : cfg.J n = cfg.cJ * l := rfl
  have hK : cfg.K n = cfg.cK * l := rfl
  have hNA : cfg.NA n = cfg.cA * l := rfl
  -- term 1
  have t1 : (n + 1) ^ 2 * l ≤ Z := le_trans (Nat.mul_le_mul_right _ hn1) (by simpa using hPZ 1 (by norm_num))
  -- term sieve
  have t2 : (cfg.Rp n + 1) * lg (cfg.Rp n) ≤ 10 * Z := by
    have a1 : n ^ 2 * l ^ 3 ≤ P * l ^ 3 := Nat.mul_le_mul_right _ hnn
    have a2 : 1 ≤ P * l ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc (cfg.Rp n + 1) * lg (cfg.Rp n) ≤ (2 * (P * l ^ 3)) * (5 * l) :=
          Nat.mul_le_mul (by omega) hlR
      _ = 10 * (P * l ^ 4) := by ring
      _ ≤ 10 * Z := Nat.mul_le_mul_left _ (hPZ 4 (by norm_num))
  -- attempts
  have t3 : cfg.J n * cfg.NA n * (cfg.K n * ((n + 1) ^ 2 + cfg.L n) + 1) ≤
      cfg.cJ * cfg.cA * (7 * cfg.cK + 1) * Z := by
    have a1 : (n + 1) ^ 2 ≤ P * l ^ 2 := le_trans hn1 (Nat.le_mul_of_pos_right _ (by positivity))
    have a2 : 6 * (n + 2) * l ^ 2 ≤ 6 * (P * l ^ 2) := by
      calc 6 * (n + 2) * l ^ 2 = 6 * ((n + 2) * l ^ 2) := by ring
        _ ≤ 6 * (P * l ^ 2) := by gcongr
    have a3 : (n + 1) ^ 2 + cfg.L n ≤ 7 * (P * l ^ 2) := by omega
    have a4 : 1 ≤ P * l ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have a5 : cfg.K n * ((n + 1) ^ 2 + cfg.L n) ≤ 7 * cfg.cK * (P * l ^ 3) := by
      rw [hK]
      calc cfg.cK * l * ((n + 1) ^ 2 + cfg.L n) ≤ cfg.cK * l * (7 * (P * l ^ 2)) := by gcongr
        _ = 7 * cfg.cK * (P * l ^ 3) := by ring
    have a6 : cfg.K n * ((n + 1) ^ 2 + cfg.L n) + 1 ≤ (7 * cfg.cK + 1) * (P * l ^ 3) := by
      have : (7 * cfg.cK + 1) * (P * l ^ 3) = 7 * cfg.cK * (P * l ^ 3) + P * l ^ 3 := by ring
      omega
    rw [hJ, hNA]
    calc cfg.cJ * l * (cfg.cA * l) * (cfg.K n * ((n + 1) ^ 2 + cfg.L n) + 1)
        ≤ cfg.cJ * l * (cfg.cA * l) * ((7 * cfg.cK + 1) * (P * l ^ 3)) := by gcongr
      _ = cfg.cJ * cfg.cA * (7 * cfg.cK + 1) * (P * l ^ 5) := by ring
      _ ≤ cfg.cJ * cfg.cA * (7 * cfg.cK + 1) * Z := Nat.mul_le_mul_left _ (hPZ 5 (by norm_num))
  have t4 : cfg.L n * (2 * cfg.Rp n) ≤ 12 * Z := by
    calc cfg.L n * (2 * cfg.Rp n) = 2 * (cfg.L n * cfg.Rp n) := by ring
      _ ≤ 2 * (6 * (n ^ 2 * l ^ 5)) := by gcongr
      _ ≤ 2 * (6 * (P * l ^ 5)) := by gcongr
      _ ≤ 12 * Z := by have := hPZ 5 (by norm_num); omega
  have t5 : cfg.J n * (1 + cfg.K n * cfg.L n * (n + 1)) ≤ cfg.cJ * (1 + 6 * cfg.cK) * Z := by
    have a1 : cfg.K n * cfg.L n * (n + 1) ≤ 6 * cfg.cK * (P * l ^ 3) := by
      rw [hK]
      calc cfg.cK * l * cfg.L n * (n + 1) ≤ cfg.cK * l * (6 * (n + 2) * l ^ 2) * (n + 2) := by
            gcongr; omega
        _ = 6 * cfg.cK * ((n + 2) * (n + 2) * l ^ 3) := by ring
        _ = 6 * cfg.cK * (P * l ^ 3) := by rw [hP]; ring
    have a4 : 1 ≤ P * l ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have a2 : 1 + cfg.K n * cfg.L n * (n + 1) ≤ (1 + 6 * cfg.cK) * (P * l ^ 3) := by
      have : (1 + 6 * cfg.cK) * (P * l ^ 3) = P * l ^ 3 + 6 * cfg.cK * (P * l ^ 3) := by ring
      omega
    rw [hJ]
    calc cfg.cJ * l * (1 + cfg.K n * cfg.L n * (n + 1))
        ≤ cfg.cJ * l * ((1 + 6 * cfg.cK) * (P * l ^ 3)) := by gcongr
      _ = cfg.cJ * (1 + 6 * cfg.cK) * (P * l ^ 4) := by ring
      _ ≤ cfg.cJ * (1 + 6 * cfg.cK) * Z := Nat.mul_le_mul_left _ (hPZ 4 (by norm_num))
  have hnP : n + 1 ≤ Z := by omega
  have e : Mb cfg * Z = 40 * Z + cfg.cJ * cfg.cA * (7 * cfg.cK + 1) * Z +
      cfg.cJ * (1 + 6 * cfg.cK) * Z := by unfold Mb; ring
  rw [e]
  omega

lemma coins_le (N T D : ℕ) (f : ℕ → ℕ) :
    numCoins (params N T D f) ≤ (storedList N T D f (fun _ => 0)).length := by
  rw [storedList_len]
  unfold numCoins blockLen
  split_ifs
  · nlinarith
  · omega

lemma fnx (D bg eg : ℕ) (Cg K' : ℝ) (hCg : 0 < Cg) (hK' : 0 < K')
    (hws : ∀ (N T : ℕ) (f dr : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
      ((storedList N T D f dr).length : ℝ) ≤ 6 + 2 * K' * (Real.log ((N : ℝ) + 2) ^ 2 *
        Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))))
    (n N T : ℕ) (f : ℕ → ℕ) (V : ℝ) (hN : 1 ≤ N) (hT : 1 ≤ T) (hTN : T ≤ N) (hf : IsSelfMap N f)
    (hlog : Real.log ((N : ℝ) + 2) ≤ V) :
    ((n + 1 + wordWidth bg N + 2 * gTP Cg eg N T f + numCoins (params N T D f) +
      (storedList N T D f (fun _ => 0)).length : ℕ) : ℝ) ≤
      ((n : ℝ) + 15 + 3 * bg) + (bg + 2 * Cg * V ^ eg) * (N : ℝ) +
        (2 * Cg ^ 2 * V ^ (2 * eg) + 4 * K' * V ^ 2) *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) := by
  set sq := Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hl0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hV0 : 0 ≤ V := le_trans hl0 hlog
  have hle : Real.log ((N : ℝ) + 2) ^ eg ≤ V ^ eg := pow_le_pow_left₀ hl0 hlog eg
  have hle2 : Real.log ((N : ℝ) + 2) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hl0 hlog 2
  have hw : (wordWidth bg N : ℝ) ≤ bg * ((N : ℝ) + 3) := by
    have h1 : Nat.log 2 (N + 2) ≤ N + 2 :=
      (Nat.log_lt_of_lt_pow (b := 2) (y := N + 2) (x := N + 2) (by omega) Nat.lt_two_pow_self).le
    have : wordWidth bg N ≤ bg * (N + 3) := by unfold wordWidth; exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have hc : (numCoins (params N T D f) : ℝ) ≤ ((storedList N T D f (fun _ => 0)).length : ℝ) := by
    exact_mod_cast coins_le N T D f
  have hs := hws N T f (fun _ => 0) hN hT hTN hf
  have hs' : ((storedList N T D f (fun _ => 0)).length : ℝ) ≤ 6 + 2 * K' * V ^ 2 * sq := by
    have h1 : Real.log ((N : ℝ) + 2) ^ 2 * sq ≤ V ^ 2 * sq := mul_le_mul_of_nonneg_right hle2 hsq0
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * K')
    linarith
  have hg : (gTP Cg eg N T f : ℝ) ≤ Cg * V ^ eg * N + Cg ^ 2 * V ^ (2 * eg) * sq + 1 := by
    unfold gTP gS
    rw [← hsq]
    have hx0 : 0 ≤ Cg * Real.log ((N : ℝ) + 2) ^ eg *
        ((N : ℝ) + Cg * Real.log ((N : ℝ) + 2) ^ eg * sq) := by positivity
    have h1 := Nat.ceil_lt_add_one hx0
    have h2 : Cg * Real.log ((N : ℝ) + 2) ^ eg * ((N : ℝ) + Cg * Real.log ((N : ℝ) + 2) ^ eg * sq) ≤
        Cg * V ^ eg * ((N : ℝ) + Cg * V ^ eg * sq) := by gcongr
    have e : Cg * V ^ eg * ((N : ℝ) + Cg * V ^ eg * sq) = Cg * V ^ eg * N + Cg ^ 2 * V ^ (2 * eg) * sq := by
      rw [pow_mul']; ring
    linarith
  push_cast
  linarith

lemma JKL1 (cfg : Cfg) (hc : 0 < cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    cfg.J n * cfg.K n * cfg.L n * (n + 2) ≤ 6 * cfg.cJ * cfg.cK * ((n + 2) ^ 2 * lg n ^ 4) := by
  have hL := L_le cfg hc n hn
  calc cfg.J n * cfg.K n * cfg.L n * (n + 2) ≤
      (cfg.cJ * lg n) * (cfg.cK * lg n) * (6 * (n + 2) * lg n ^ 2) * (n + 2) := by
        unfold Cfg.J Cfg.K; gcongr
    _ = 6 * cfg.cJ * cfg.cK * ((n + 2) ^ 2 * lg n ^ 4) := by ring

lemma JKL2 (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    cfg.J n * cfg.K n * cfg.L n * cfg.Rp n ≤ 6 * cfg.cJ * cfg.cK * ((n + 2) ^ 2 * lg n ^ 7) := by
  have hLR := LRp_le cfg hc hac n hn
  have h2 : n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc cfg.J n * cfg.K n * cfg.L n * cfg.Rp n = (cfg.cJ * lg n) * (cfg.cK * lg n) *
      (cfg.L n * cfg.Rp n) := by unfold Cfg.J Cfg.K; ring
    _ ≤ (cfg.cJ * lg n) * (cfg.cK * lg n) * (6 * ((n + 2) ^ 2 * lg n ^ 5)) := by
        exact Nat.mul_le_mul_left _ (le_trans hLR (by gcongr))
    _ = 6 * cfg.cJ * cfg.cK * ((n + 2) ^ 2 * lg n ^ 7) := by ring

noncomputable def Mf (cfg : Cfg) (bg eg : ℕ) (Cg K' Cf : ℝ) : ℝ :=
  6 * cfg.cJ * cfg.cK * (16 + 3 * bg) +
    24 * cfg.cJ * cfg.cK * (bg + 2 * Cg * ((3 * cfg.c + 2 * cfg.a + 6 : ℕ) : ℝ) ^ eg) +
    (2 * Cg ^ 2 * ((3 * cfg.c + 2 * cfg.a + 6 : ℕ) : ℝ) ^ (2 * eg) +
      4 * K' * ((3 * cfg.c + 2 * cfg.a + 6 : ℕ) : ℝ) ^ 2) * Cf

lemma Mf_nonneg (cfg : Cfg) (bg eg : ℕ) (Cg K' Cf : ℝ) (hCg : 0 < Cg) (hK' : 0 < K') (hCf : 0 < Cf) :
    0 ≤ Mf cfg bg eg Cg K' Cf := by unfold Mf; positivity

lemma arith (JKL n bg Rp Cg U l K' Cf SN Ssq cJ cK : ℝ) (eg ef : ℕ) (hJKL : 0 ≤ JKL) (hn : 0 ≤ n)
    (hb : 0 ≤ bg) (hCg : 0 < Cg) (hU : 0 ≤ U) (hl : 1 ≤ l) (hK' : 0 < K') (hCf : 0 < Cf)
    (hcJ : 0 ≤ cJ) (hcK : 0 ≤ cK)
    (hJ1 : JKL * (n + 2) ≤ 6 * cJ * cK * ((n + 2) ^ 2 * l ^ 4))
    (hJ2 : JKL * Rp ≤ 6 * cJ * cK * ((n + 2) ^ 2 * l ^ 7))
    (hNs : SN ≤ JKL * (4 * Rp)) (hsq : Ssq ≤ Cf * ((n + 2) ^ 2 * l ^ ef)) :
    JKL * (n + 15 + 3 * bg) + (bg + 2 * Cg * (U * l) ^ eg) * SN +
        (2 * Cg ^ 2 * (U * l) ^ (2 * eg) + 4 * K' * (U * l) ^ 2) * Ssq ≤
      (6 * cJ * cK * (16 + 3 * bg) + 24 * cJ * cK * (bg + 2 * Cg * U ^ eg) +
        (2 * Cg ^ 2 * U ^ (2 * eg) + 4 * K' * U ^ 2) * Cf) *
        ((n + 2) ^ 2 * l ^ (2 * eg + ef + 8)) := by
  set E := 2 * eg + ef + 8 with hE
  set P2 : ℝ := (n + 2) ^ 2 with hP2
  have hP0 : 0 ≤ P2 := by positivity
  have hpw : ∀ k, k ≤ E → l ^ k ≤ l ^ E := fun k hk => pow_le_pow_right₀ hl hk
  -- term 1
  have t1 : JKL * (n + 15 + 3 * bg) ≤ 6 * cJ * cK * (16 + 3 * bg) * (P2 * l ^ E) := by
    have a1 : n + 15 + 3 * bg ≤ (16 + 3 * bg) * (n + 2) := by nlinarith
    have a2 := mul_le_mul_of_nonneg_left a1 hJKL
    have a3 : (16 + 3 * bg) * (JKL * (n + 2)) ≤ (16 + 3 * bg) * (6 * cJ * cK * (P2 * l ^ 4)) :=
      mul_le_mul_of_nonneg_left hJ1 (by positivity)
    have a4 : P2 * l ^ 4 ≤ P2 * l ^ E := mul_le_mul_of_nonneg_left (hpw 4 (by omega)) hP0
    have a5 : (16 + 3 * bg) * (6 * cJ * cK) * (P2 * l ^ 4) ≤ (16 + 3 * bg) * (6 * cJ * cK) * (P2 * l ^ E) :=
      mul_le_mul_of_nonneg_left a4 (by positivity)
    have e1 : JKL * ((16 + 3 * bg) * (n + 2)) = (16 + 3 * bg) * (JKL * (n + 2)) := by ring
    have e2 : (16 + 3 * bg) * (6 * cJ * cK * (P2 * l ^ 4)) = (16 + 3 * bg) * (6 * cJ * cK) * (P2 * l ^ 4) := by ring
    have e3 : 6 * cJ * cK * (16 + 3 * bg) * (P2 * l ^ E) = (16 + 3 * bg) * (6 * cJ * cK) * (P2 * l ^ E) := by ring
    linarith
  -- term 2
  set bc : ℝ := bg + 2 * Cg * (U * l) ^ eg with hbc
  have hbc0 : 0 ≤ bc := by positivity
  have hbcle : bc ≤ (bg + 2 * Cg * U ^ eg) * l ^ eg := by
    have h1 : bg ≤ bg * l ^ eg := le_mul_of_one_le_right hb (one_le_pow₀ hl)
    have e : (bg + 2 * Cg * U ^ eg) * l ^ eg = bg * l ^ eg + 2 * Cg * (U * l) ^ eg := by
      rw [mul_pow]; ring
    rw [hbc, e]; linarith
  have t2 : bc * SN ≤ 24 * cJ * cK * (bg + 2 * Cg * U ^ eg) * (P2 * l ^ E) := by
    have a1 := mul_le_mul_of_nonneg_left hNs hbc0
    have a2 : bc * (JKL * (4 * Rp)) = 4 * bc * (JKL * Rp) := by ring
    have a3 : 4 * bc * (JKL * Rp) ≤ 4 * bc * (6 * cJ * cK * (P2 * l ^ 7)) :=
      mul_le_mul_of_nonneg_left hJ2 (by positivity)
    have a4 : 4 * bc * (6 * cJ * cK * (P2 * l ^ 7)) ≤
        4 * ((bg + 2 * Cg * U ^ eg) * l ^ eg) * (6 * cJ * cK * (P2 * l ^ 7)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have a5 : 4 * ((bg + 2 * Cg * U ^ eg) * l ^ eg) * (6 * cJ * cK * (P2 * l ^ 7)) =
        24 * cJ * cK * (bg + 2 * Cg * U ^ eg) * (P2 * l ^ (eg + 7)) := by ring
    have a6 : P2 * l ^ (eg + 7) ≤ P2 * l ^ E := mul_le_mul_of_nonneg_left (hpw _ (by omega)) hP0
    have a7 : 24 * cJ * cK * (bg + 2 * Cg * U ^ eg) * (P2 * l ^ (eg + 7)) ≤
        24 * cJ * cK * (bg + 2 * Cg * U ^ eg) * (P2 * l ^ E) :=
      mul_le_mul_of_nonneg_left a6 (by positivity)
    linarith
  -- term 3
  set W : ℝ := 2 * Cg ^ 2 * (U * l) ^ (2 * eg) + 4 * K' * (U * l) ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  set W0 : ℝ := 2 * Cg ^ 2 * U ^ (2 * eg) + 4 * K' * U ^ 2 with hW0d
  have hWle : W ≤ W0 * l ^ (2 * eg + 2) := by
    have h1 : l ^ (2 * eg) ≤ l ^ (2 * eg + 2) := pow_le_pow_right₀ hl (by omega)
    have h2 : l ^ 2 ≤ l ^ (2 * eg + 2) := pow_le_pow_right₀ hl (by omega)
    have h3 : 2 * Cg ^ 2 * U ^ (2 * eg) * l ^ (2 * eg) ≤ 2 * Cg ^ 2 * U ^ (2 * eg) * l ^ (2 * eg + 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 4 * K' * U ^ 2 * l ^ 2 ≤ 4 * K' * U ^ 2 * l ^ (2 * eg + 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e1 : W = 2 * Cg ^ 2 * U ^ (2 * eg) * l ^ (2 * eg) + 4 * K' * U ^ 2 * l ^ 2 := by
      rw [hW, mul_pow, mul_pow]; ring
    have e2 : W0 * l ^ (2 * eg + 2) =
        2 * Cg ^ 2 * U ^ (2 * eg) * l ^ (2 * eg + 2) + 4 * K' * U ^ 2 * l ^ (2 * eg + 2) := by
      rw [hW0d]; ring
    rw [e1, e2]; linarith
  have t3 : W * Ssq ≤ W0 * Cf * (P2 * l ^ E) := by
    have a1 := mul_le_mul_of_nonneg_left hsq hW0
    have a2 : W * (Cf * (P2 * l ^ ef)) ≤ (W0 * l ^ (2 * eg + 2)) * (Cf * (P2 * l ^ ef)) :=
      mul_le_mul_of_nonneg_right hWle (by positivity)
    have a3 : (W0 * l ^ (2 * eg + 2)) * (Cf * (P2 * l ^ ef)) =
        W0 * Cf * (P2 * l ^ (2 * eg + 2 + ef)) := by ring
    have a4 : P2 * l ^ (2 * eg + 2 + ef) ≤ P2 * l ^ E := mul_le_mul_of_nonneg_left (hpw _ (by omega)) hP0
    have a5 : W0 * Cf * (P2 * l ^ (2 * eg + 2 + ef)) ≤ W0 * Cf * (P2 * l ^ E) :=
      mul_le_mul_of_nonneg_left a4 (by positivity)
    linarith
  have e : (6 * cJ * cK * (16 + 3 * bg) + 24 * cJ * cK * (bg + 2 * Cg * U ^ eg) + W0 * Cf) *
      (P2 * l ^ E) = 6 * cJ * cK * (16 + 3 * bg) * (P2 * l ^ E) +
        24 * cJ * cK * (bg + 2 * Cg * U ^ eg) * (P2 * l ^ E) + W0 * Cf * (P2 * l ^ E) := by ring
  rw [e]
  linarith

lemma fn_sum (X : PCtx) (hc : 0 < X.cfg.c) (hac : 2 * X.cfg.a ≤ X.cfg.c) (ef : ℕ) (Cf : ℝ)
    (hCf : 0 < Cf)
    (hfs : ∀ (as bs : List ℤ), as.Nodup → bs.Nodup →
      bs.length = as.length → 1 ≤ as.length → ∀ (R : Finset ℤ)
      (runs : Fin (X.cfg.J as.length) →
        ℕ × (Fin (X.cfg.K as.length) → as.toFinset → Fin (X.cfg.L as.length))),
      (∀ j, runs j ∈ passingAttemptsP as.toFinset bs.toFinset R (X.cfg.Rp as.length)
        (theta as.length) (X.cfg.K as.length) (X.cfg.L as.length)) →
      ∑ x : Fin (X.cfg.J as.length) × Fin (X.cfg.K as.length) × Fin (X.cfg.L as.length),
          Real.sqrt (((2 * (runs x.1).1 : ℕ) : ℝ) ^ 3 *
            collisionProb (2 * (runs x.1).1) (gMap bs.toFinset R (runs x.1) x.2.1 x.2.2) /
              (X.cfg.T as.length : ℝ)) ≤
        Cf * ((as.length : ℝ) + 2) ^ (2 - (X.cfg.a : ℝ) / X.cfg.c) *
          Real.log ((as.length : ℝ) + 2) ^ ef)
    (K' : ℝ) (hK' : 0 < K')
    (hws : ∀ (N T : ℕ) (f dr : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
      ((storedList N T X.cfg.D f dr).length : ℝ) ≤ 6 + 2 * K' * (Real.log ((N : ℝ) + 2) ^ 2 *
        Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))))
    (hleg : LegalInput X.H X.kp X.n X.as X.bs) (hn : 1 ≤ X.n) (runsL : Fin X.J → AttL X.K)
    (hpass : ∀ j, X.runsOf runsL j ∈ passingAttemptsP X.as.toFinset X.bs.toFinset X.Rl.toFinset
      X.Rp (theta X.n) X.K X.L) :
    (∑ x, (X.fnOneSh runsL x : ℝ)) ≤ Mf X.cfg X.Gd.bg X.Gd.e X.Gd.C K' Cf *
      (((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ (2 * X.Gd.e + ef + 8)) := by
  have hT1 : 1 ≤ X.T := le_max_left _ _
  have hTn : X.T ≤ X.n := T_le_n X.cfg hac hc X.n hn
  have hnR : X.n ≤ X.Rp := n_le_Rp X.cfg hc X.n hn
  have hJ1 : ((X.J * X.K * X.L : ℕ) : ℝ) * ((X.n : ℝ) + 2) ≤
      6 * (X.cfg.cJ : ℝ) * X.cfg.cK * (((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ 4) := by
    have := JKL1 X.cfg hc X.n hn
    exact_mod_cast this
  have hJ2 : ((X.J * X.K * X.L : ℕ) : ℝ) * (X.Rp : ℝ) ≤
      6 * (X.cfg.cJ : ℝ) * X.cfg.cK * (((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ 7) := by
    have := JKL2 X.cfg hc hac X.n hn
    exact_mod_cast this
  have hp : ∀ j, X.Rp ≤ (runsL j).1 ∧ (runsL j).1 < 2 * X.Rp ∧ (runsL j).1.Prime := by
    intro j
    have hx := hpass j
    unfold passingAttemptsP attemptSpaceP at hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hprime, _⟩, _⟩ := hx
    unfold primeSpaceP at hprime
    simp only [Finset.mem_filter, Finset.mem_Ico] at hprime
    exact ⟨hprime.1.1, hprime.1.2, hprime.2⟩
  have hx : ∀ x, (X.fnOneSh runsL x : ℝ) ≤ ((X.n : ℝ) + 15 + 3 * X.Gd.bg) +
      ((X.Gd.bg : ℝ) + 2 * X.Gd.C * (((3 * X.cfg.c + 2 * X.cfg.a + 6 : ℕ) : ℝ) * (lg X.n : ℝ)) ^ X.Gd.e) *
        ((2 * (runsL x.1).1 : ℕ) : ℝ) +
      (2 * X.Gd.C ^ 2 * (((3 * X.cfg.c + 2 * X.cfg.a + 6 : ℕ) : ℝ) * (lg X.n : ℝ)) ^ (2 * X.Gd.e) +
        4 * K' * (((3 * X.cfg.c + 2 * X.cfg.a + 6 : ℕ) : ℝ) * (lg X.n : ℝ)) ^ 2) *
        Real.sqrt (((2 * (runsL x.1).1 : ℕ) : ℝ) ^ 3 *
          collisionProb (2 * (runsL x.1).1)
            (gMap X.bs.toFinset X.Rl.toFinset (X.runsOf runsL x.1) x.2.1 x.2.2) / (X.T : ℝ)) := by
    intro x
    obtain ⟨_, hp2, hpp⟩ := hp x.1
    have hlog := log_bound X.cfg X.n _ hp2
    exact fnx X.cfg.D X.Gd.bg X.Gd.e X.Gd.C K' X.Gd.hC hK' hws X.n (2 * (runsL x.1).1) X.T
      (gMap X.bs.toFinset X.Rl.toFinset (X.runsOf runsL x.1) x.2.1 x.2.2) _
      (by have := hpp.pos; omega) hT1 (by omega) (selfmap _ _ _ _ hpp.pos) hlog
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hx x
  have hcard : (Finset.univ : Finset (Fin X.J × Fin X.K × Fin X.L)).card = X.J * X.K * X.L := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have hNs : ∑ x : Fin X.J × Fin X.K × Fin X.L, ((2 * (runsL x.1).1 : ℕ) : ℝ) ≤
      ((X.J * X.K * X.L : ℕ) : ℝ) * (4 * (X.Rp : ℝ)) := by
    calc ∑ x : Fin X.J × Fin X.K × Fin X.L, ((2 * (runsL x.1).1 : ℕ) : ℝ) ≤
        ∑ x : Fin X.J × Fin X.K × Fin X.L, (4 * (X.Rp : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := (hp x.1).2.1
          have h2 : 2 * (runsL x.1).1 ≤ 4 * X.Rp := by omega
          exact_mod_cast h2
      _ = ((X.J * X.K * X.L : ℕ) : ℝ) * (4 * (X.Rp : ℝ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hsq := hfs X.as X.bs hleg.as_nodup hleg.bs_nodup hleg.bs_length hn X.Rl.toFinset
    (X.runsOf runsL) hpass
  have hn0 : (0 : ℝ) ≤ X.n := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ (X.n : ℝ) + 2 := by linarith
  have hsq' : ∑ x : Fin X.J × Fin X.K × Fin X.L, Real.sqrt (((2 * (runsL x.1).1 : ℕ) : ℝ) ^ 3 *
          collisionProb (2 * (runsL x.1).1)
            (gMap X.bs.toFinset X.Rl.toFinset (X.runsOf runsL x.1) x.2.1 x.2.2) / (X.T : ℝ)) ≤
      Cf * (((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ ef) := by
    refine le_trans hsq ?_
    have a1 : ((X.n : ℝ) + 2) ^ (2 - (X.cfg.a : ℝ) / X.cfg.c) ≤ ((X.n : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ (X.cfg.a : ℝ) / X.cfg.c := by positivity
      calc ((X.n : ℝ) + 2) ^ (2 - (X.cfg.a : ℝ) / X.cfg.c) ≤ ((X.n : ℝ) + 2) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = ((X.n : ℝ) + 2) ^ 2 := Real.rpow_two _
    have a2 : Real.log ((X.n : ℝ) + 2) ^ ef ≤ (lg X.n : ℝ) ^ ef :=
      pow_le_pow_left₀ (Real.log_nonneg hN1) (log_le_lg _) ef
    have a3 := mul_le_mul a1 a2 (pow_nonneg (Real.log_nonneg hN1) _) (by positivity)
    have a4 := mul_le_mul_of_nonneg_left a3 hCf.le
    calc Cf * ((X.as.length : ℝ) + 2) ^ (2 - (X.cfg.a : ℝ) / X.cfg.c) *
          Real.log ((X.as.length : ℝ) + 2) ^ ef
        = Cf * (((X.n : ℝ) + 2) ^ (2 - (X.cfg.a : ℝ) / X.cfg.c) * Real.log ((X.n : ℝ) + 2) ^ ef) := by
          ring
      _ ≤ _ := a4
  have hA := arith ((X.J * X.K * X.L : ℕ) : ℝ) (X.n : ℝ) (X.Gd.bg : ℝ) (X.Rp : ℝ) X.Gd.C
    ((3 * X.cfg.c + 2 * X.cfg.a + 6 : ℕ) : ℝ) (lg X.n : ℝ) K' Cf _ _ (X.cfg.cJ : ℝ) (X.cfg.cK : ℝ)
    X.Gd.e ef (Nat.cast_nonneg _) hn0 (Nat.cast_nonneg _) X.Gd.hC (Nat.cast_nonneg _) (one_le_lg _)
    hK' hCf (Nat.cast_nonneg _) (Nat.cast_nonneg _) hJ1 hJ2 hNs hsq'
  unfold Mf
  exact le_trans hsum hA

def baseE (cfg : Cfg) (n : ℕ) : ℕ :=
  (n + 1) + (n + 1) ^ 2 + (n + 1) + (n + 1) ^ 2 * lg n + (cfg.Rp n + 1) * lg (cfg.Rp n) +
    (cfg.J n * cfg.NA n * (cfg.K n * ((n + 1) ^ 2 + cfg.L n) + 1) + cfg.L n * (2 * cfg.Rp n) + 1) +
    ((n + 1) + cfg.J n * (1 + cfg.K n * cfg.L n * (n + 1)) + 1)

lemma shape_le (X : PCtx) (hc : 0 < X.cfg.c) (hac : 2 * X.cfg.a ≤ X.cfg.c) (ef : ℕ) (Cf : ℝ)
    (hCf : 0 < Cf)
    (hfs : ∀ (as bs : List ℤ), as.Nodup → bs.Nodup →
      bs.length = as.length → 1 ≤ as.length → ∀ (R : Finset ℤ)
      (runs : Fin (X.cfg.J as.length) →
        ℕ × (Fin (X.cfg.K as.length) → as.toFinset → Fin (X.cfg.L as.length))),
      (∀ j, runs j ∈ passingAttemptsP as.toFinset bs.toFinset R (X.cfg.Rp as.length)
        (theta as.length) (X.cfg.K as.length) (X.cfg.L as.length)) →
      ∑ x : Fin (X.cfg.J as.length) × Fin (X.cfg.K as.length) × Fin (X.cfg.L as.length),
          Real.sqrt (((2 * (runs x.1).1 : ℕ) : ℝ) ^ 3 *
            collisionProb (2 * (runs x.1).1) (gMap bs.toFinset R (runs x.1) x.2.1 x.2.2) /
              (X.cfg.T as.length : ℝ)) ≤
        Cf * ((as.length : ℝ) + 2) ^ (2 - (X.cfg.a : ℝ) / X.cfg.c) *
          Real.log ((as.length : ℝ) + 2) ^ ef)
    (K' : ℝ) (hK' : 0 < K')
    (hws : ∀ (N T : ℕ) (f dr : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
      ((storedList N T X.cfg.D f dr).length : ℝ) ≤ 6 + 2 * K' * (Real.log ((N : ℝ) + 2) ^ 2 *
        Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))))
    (hG : X.Good)
    (hpass : X.cfg.n0 < X.n → ∀ runsL, X.att.1 = some runsL → ∀ j,
        X.runsOf runsL j ∈ passingAttemptsP X.as.toFinset X.bs.toFinset X.Rl.toFinset X.Rp
          (theta X.n) X.K X.L) :
    (X.shapeAll : ℝ) ≤ ((Mb X.cfg : ℝ) + Mf X.cfg X.Gd.bg X.Gd.e X.Gd.C K' Cf + 2 * X.cfg.n0 + 2) *
      (((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ (2 * X.Gd.e + ef + 8)) := by
  have hMf := Mf_nonneg X.cfg X.Gd.bg X.Gd.e X.Gd.C K' Cf X.Gd.hC hK' hCf
  have hMb : (0 : ℝ) ≤ Mb X.cfg := Nat.cast_nonneg _
  have hn0r : (0 : ℝ) ≤ X.cfg.n0 := Nat.cast_nonneg _
  have hnr : (0 : ℝ) ≤ X.n := Nat.cast_nonneg _
  have hl1 : (1 : ℝ) ≤ (lg X.n : ℝ) := one_le_lg _
  have hP1 : (1 : ℝ) ≤ ((X.n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
  have hZ1 : (1 : ℝ) ≤ ((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ (2 * X.Gd.e + ef + 8) :=
    one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ hl1)
  have hZ8 : ((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ 8 ≤
      ((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ (2 * X.Gd.e + ef + 8) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by omega)) (by positivity)
  set Z := ((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ (2 * X.Gd.e + ef + 8) with hZ
  set Mt := (Mb X.cfg : ℝ) + Mf X.cfg X.Gd.bg X.Gd.e X.Gd.C K' Cf + 2 * X.cfg.n0 + 2 with hMt
  have hMtZ : Mt ≤ Mt * Z := le_mul_of_one_le_right (by positivity) hZ1
  by_cases hn0 : X.n ≤ X.cfg.n0
  · have e : X.shapeAll = X.sh0 + X.sh0 := by simp only [PCtx.shapeAll, if_pos hn0]
    rw [e]
    unfold PCtx.sh0
    push_cast
    have : (X.n : ℝ) ≤ X.cfg.n0 := by exact_mod_cast hn0
    linarith
  · have hn : 1 ≤ X.n := by omega
    have hb : ((baseE X.cfg X.n : ℕ) : ℝ) ≤ (Mb X.cfg : ℝ) * (((X.n : ℝ) + 2) ^ 2 * (lg X.n : ℝ) ^ 8) := by
      have := base_le X.cfg hc hac X.n hn
      unfold baseE
      exact_mod_cast this
    have hb' : ((baseE X.cfg X.n : ℕ) : ℝ) ≤ (Mb X.cfg : ℝ) * Z :=
      le_trans hb (mul_le_mul_of_nonneg_left hZ8 hMb)
    have hMfZ : 0 ≤ Mf X.cfg X.Gd.bg X.Gd.e X.Gd.C K' Cf * Z := by positivity
    have hn0Z : 0 ≤ (2 * (X.cfg.n0 : ℝ) + 2) * Z := by positivity
    have eMt : Mt * Z = (Mb X.cfg : ℝ) * Z + Mf X.cfg X.Gd.bg X.Gd.e X.Gd.C K' Cf * Z +
        (2 * (X.cfg.n0 : ℝ) + 2) * Z := by rw [hMt]; ring
    rcases hatt : X.att.1 with _ | r
    · have e : X.shapeAll ≤ baseE X.cfg X.n := by
        simp only [PCtx.shapeAll, if_neg hn0, hatt, PCtx.sh0, PCtx.shPar, PCtx.shMK, PCtx.shSv,
          PCtx.shAtt, baseE, PCtx.Rp, PCtx.J, PCtx.K, PCtx.L, PCtx.cfg, PCtx.n]
        omega
      have e' : (X.shapeAll : ℝ) ≤ ((baseE X.cfg X.n : ℕ) : ℝ) := by exact_mod_cast e
      linarith
    · have e : X.shapeAll = baseE X.cfg X.n + ∑ x, X.fnOneSh r x := by
        simp only [PCtx.shapeAll, if_neg hn0, hatt, PCtx.sh0, PCtx.shPar, PCtx.shMK, PCtx.shSv,
          PCtx.shAtt, PCtx.shFN, baseE]
        ring
      have e' : (X.shapeAll : ℝ) = ((baseE X.cfg X.n : ℕ) : ℝ) + ∑ x, (X.fnOneSh r x : ℝ) := by
        rw [e]; push_cast; rfl
      have hf := fn_sum X hc hac ef Cf hCf hfs K' hK' hws hG.1 hn r (hpass (by omega) r hatt)
      linarith

lemma final (n κ E sa : ℕ) (Mt : ℝ) (hMt : 0 ≤ Mt)
    (key : (sa : ℝ) ≤ Mt * (((n : ℝ) + 2) ^ 2 * (lg n : ℝ) ^ E)) :
    κ * sa + 101 ≤ softSteps (((κ : ℝ) * Mt + 101) * 3 ^ E) 2 E n := by
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hl1 : (1 : ℝ) ≤ (lg n : ℝ) := one_le_lg _
  have hP1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
  have hZ1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * (lg n : ℝ) ^ E :=
    one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ hl1)
  set Z := ((n : ℝ) + 2) ^ 2 * (lg n : ℝ) ^ E with hZ
  have hk : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h1 : ((κ * sa + 101 : ℕ) : ℝ) ≤ ((κ : ℝ) * Mt + 101) * Z := by
    push_cast
    have a := mul_le_mul_of_nonneg_left key hk
    nlinarith
  have hlog := lg_le_log n
  have h2 : Z ≤ 3 ^ E * (((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2) ^ E) := by
    have : (lg n : ℝ) ^ E ≤ (3 * Real.log ((n : ℝ) + 2)) ^ E := pow_le_pow_left₀ (by linarith) hlog E
    rw [mul_pow] at this
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 2)
    rw [hZ]; nlinarith
  have h3 : ((κ * sa + 101 : ℕ) : ℝ) ≤ softBound (((κ : ℝ) * Mt + 101) * 3 ^ E) 2 E n := by
    unfold softBound
    rw [Real.rpow_two]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (κ : ℝ) * Mt + 101)
    have e : ((κ : ℝ) * Mt + 101) * (3 ^ E * (((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2) ^ E)) =
        ((κ : ℝ) * Mt + 101) * 3 ^ E * ((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2) ^ E := by ring
    linarith
  have h4 := le_trans h3 (Nat.le_ceil _)
  unfold softSteps
  exact_mod_cast h4

theorem main (cfg : VCfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (_H _kp : ℕ) (Gd : Guest cfg.D) (b κ : ℕ) :
    ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ X : PCtx, X.S = ⟨cfg, Gd, b⟩ → X.Good →
      (X.cfg.n0 < X.n → ∀ runsL, X.att.1 = some runsL → ∀ j,
        X.runsOf runsL j ∈ passingAttemptsP X.as.toFinset X.bs.toFinset X.Rl.toFinset X.Rp
          (theta X.n) X.K X.L) →
      κ * X.shapeAll + 101 ≤ softSteps C 2 e X.n := by
  obtain ⟨ef, Cf, hCf, hfs⟩ := fn_sqrt_sum cfg hc hac
  obtain ⟨K', hK', hws⟩ := ws_bound cfg.D hD
  have hMf := Mf_nonneg cfg Gd.bg Gd.e Gd.C K' Cf Gd.hC hK' hCf
  have hMt : 0 ≤ (Mb cfg : ℝ) + Mf cfg Gd.bg Gd.e Gd.C K' Cf + 2 * cfg.n0 + 2 := by
    have : (0 : ℝ) ≤ Mb cfg := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ cfg.n0 := Nat.cast_nonneg _
    linarith
  refine ⟨2 * Gd.e + ef + 8, ((κ : ℝ) * ((Mb cfg : ℝ) + Mf cfg Gd.bg Gd.e Gd.C K' Cf + 2 * cfg.n0 + 2)
    + 101) * 3 ^ (2 * Gd.e + ef + 8), by positivity, ?_⟩
  intro X hS hG hpass
  obtain ⟨S, H', kp', as, bs, ω⟩ := X
  subst hS
  exact final _ κ _ _ _ hMt (shape_le _ hc hac ef Cf hCf hfs K' hK' hws hG hpass)

end RS3_PR7

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

theorem solution (cfg : VCfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (H kp : ℕ) (Gd : Guest cfg.D) (b κ : ℕ) :
    ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ X : PCtx, X.S = ⟨cfg, Gd, b⟩ → X.Good →
      (X.cfg.n0 < X.n → ∀ runsL, X.att.1 = some runsL → ∀ j,
        X.runsOf runsL j ∈ passingAttemptsP X.as.toFinset X.bs.toFinset X.Rl.toFinset X.Rp
          (theta X.n) X.K X.L) →
      κ * X.shapeAll + 101 ≤ softSteps C 2 e X.n :=
  RS3_PR7.main cfg hc hac hD H kp Gd b κ
