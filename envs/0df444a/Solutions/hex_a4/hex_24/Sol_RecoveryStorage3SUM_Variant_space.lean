-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.space
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:41.769245+00:00
-- url     : https://prove2.me/submissions/5b23e3e6-0831-4207-a2b8-267f7138a6d1

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec
import Theorems.hex_63.hex_1a.Thm_RecoveryStorage3SUM_Variant_fn_sqrt_sum
import Theorems.hex_0a.hex_1d.Thm_RecoveryStorage3SUM_FN_fn_param_bounds

set_option autoImplicit false

namespace RS3_F5p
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

lemma len_ok (cfg : Cfg) (as bs : List ℤ) {J K L : ℕ} (Rl : List ℤ)
    (runs : Fin J → ℕ × (Fin K → as.toFinset → Fin L)) (dr : Fin J × Fin K × Fin L → ℕ → ℕ) :
    (RecoveryStorage3SUM.Variant.storedWords cfg as bs (Stored.ok Rl runs dr : Stored as.toFinset J K L)).length =
      7 + bs.toFinset.card + Rl.length + ∑ j : Fin J, (1 +
        ∑ k : Fin K, ∑ i : Fin L, ((part ((runs j).2 k) i).card + 1) +
        ∑ k : Fin K, ∑ i : Fin L, ((storedList (2 * (runs j).1) (cfg.T as.length) cfg.D
              (gMap bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))).length + 1)) := by
  simp only [RecoveryStorage3SUM.Variant.storedWords, List.length_append, List.length_cons, List.length_flatMap,
    List.length_nil, Finset.length_sort, ← Fin.sum_univ_def]
  try simp only [Nat.zero_add]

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


lemma sum3 {J K L : ℕ} (g : Fin J × Fin K × Fin L → ℝ) :
    ∑ x, g x = ∑ j, ∑ k, ∑ i, g (j, k, i) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _

lemma ok_len (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (ef : ℕ) (Cf : ℝ) (hCf : 0 < Cf)
    (hfs : ∀ (as bs : List ℤ), as.Nodup → bs.Nodup →
      bs.length = as.length → 1 ≤ as.length → ∀ (R : Finset ℤ)
      (runs : Fin (cfg.J as.length) →
        ℕ × (Fin (cfg.K as.length) → as.toFinset → Fin (cfg.L as.length))),
      (∀ j, runs j ∈ passingAttemptsP as.toFinset bs.toFinset R (cfg.Rp as.length)
        (theta as.length) (cfg.K as.length) (cfg.L as.length)) →
      ∑ x : Fin (cfg.J as.length) × Fin (cfg.K as.length) × Fin (cfg.L as.length),
          Real.sqrt (((2 * (runs x.1).1 : ℕ) : ℝ) ^ 3 *
            collisionProb (2 * (runs x.1).1) (gMap bs.toFinset R (runs x.1) x.2.1 x.2.2) /
              (cfg.T as.length : ℝ)) ≤
        Cf * ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
          Real.log ((as.length : ℝ) + 2) ^ ef)
    (K' : ℝ) (hK' : 0 < K')
    (hws : ∀ (N T : ℕ) (f dr : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
      ((storedList N T cfg.D f dr).length : ℝ) ≤ 6 + 2 * K' * (Real.log ((N : ℝ) + 2) ^ 2 *
        Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))))
    (as bs : List ℤ) (has : as.Nodup) (hbs : bs.Nodup) (hlen : bs.length = as.length) (Rl : List ℤ)
    (runs : Fin (cfg.J as.length) → ℕ × (Fin (cfg.K as.length) → as.toFinset → Fin (cfg.L as.length)))
    (dr : Fin (cfg.J as.length) × Fin (cfg.K as.length) × Fin (cfg.L as.length) → ℕ → ℕ)
    (hwf : WFStored cfg as bs (Stored.ok Rl runs dr)) :
    ((RecoveryStorage3SUM.Variant.storedWords cfg as bs (Stored.ok Rl runs dr)).length : ℝ) ≤
      (9 + cfg.cJ + 24 * cfg.cJ * cfg.cK + 2 * K' * ((3 * cfg.c + 2 * cfg.a + 6 : ℕ) : ℝ) ^ 2 * Cf) *
        ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg as.length : ℝ) ^ (ef + 4) := by
  obtain ⟨hn0, hRl, _, _, hpass, _⟩ := hwf
  have hn : 1 ≤ as.length := by omega
  obtain ⟨_, hLB, _, hα0, hα1⟩ := param_bounds cfg hc hac as.length hn
  have hsq := hfs as bs has hbs hlen hn Rl.toFinset runs hpass
  rw [sum3] at hsq
  set U : ℝ := ((3 * cfg.c + 2 * cfg.a + 6 : ℕ) : ℝ) with hU
  set lgR : ℝ := (lg as.length : ℝ) with hlgR
  set N : ℝ := (as.length : ℝ) + 2 with hN
  set F : ℝ := N ^ (2 - (cfg.a : ℝ) / cfg.c) with hF
  set Q : ℝ := 2 * K' * U ^ 2 * lgR ^ 2 with hQ
  have hlg1 : 1 ≤ lgR := one_le_lg _
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hQ0 : 0 ≤ Q := by positivity
  have hT1 : 1 ≤ cfg.T as.length := le_max_left _ _
  have hTn := T_le_n cfg hac hc as.length hn
  have hnR := n_le_Rp cfg hc as.length hn
  have hW : ∀ j k i, ((storedList (2 * (runs j).1) (cfg.T as.length) cfg.D
      (gMap bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))).length : ℝ) ≤
      6 + Q * Real.sqrt (((2 * (runs j).1 : ℕ) : ℝ) ^ 3 *
            collisionProb (2 * (runs j).1) (gMap bs.toFinset Rl.toFinset (runs j) k i) /
              (cfg.T as.length : ℝ)) := by
    intro j k i
    have hx := hpass j
    unfold passingAttemptsP attemptSpaceP at hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hprime, _⟩, _⟩ := hx
    unfold primeSpaceP at hprime
    simp only [Finset.mem_filter, Finset.mem_Ico] at hprime
    obtain ⟨⟨hp1, hp2⟩, hpp⟩ := hprime
    have h := hws (2 * (runs j).1) (cfg.T as.length) (gMap bs.toFinset Rl.toFinset (runs j) k i)
      (dr (j, k, i)) (by have := hpp.pos; omega) hT1 (by omega)
      (selfmap _ _ _ _ hpp.pos)
    have hlog := log_bound cfg as.length (runs j).1 hp2
    have hlog0 : 0 ≤ Real.log (((2 * (runs j).1 : ℕ) : ℝ) + 2) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * (runs j).1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have hlog2 : Real.log (((2 * (runs j).1 : ℕ) : ℝ) + 2) ^ 2 ≤ U ^ 2 * lgR ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlog0 hlog 2
    set sq := Real.sqrt (((2 * (runs j).1 : ℕ) : ℝ) ^ 3 *
            collisionProb (2 * (runs j).1) (gMap bs.toFinset Rl.toFinset (runs j) k i) /
              (cfg.T as.length : ℝ))
    have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
    have : Real.log (((2 * (runs j).1 : ℕ) : ℝ) + 2) ^ 2 * sq ≤ U ^ 2 * lgR ^ 2 * sq :=
      mul_le_mul_of_nonneg_right hlog2 hsq0
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * K')
    rw [hQ]
    linarith
  have hcard : ∀ j k i, ((part ((runs j).2 k) i).card : ℝ) ≤ (as.length : ℝ) := by
    intro j k i
    have h1 : part ((runs j).2 k) i ⊆ as.toFinset := by
      intro a ha
      unfold part at ha
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha
      obtain ⟨x, _, rfl⟩ := ha
      exact x.2
    have := le_trans (Finset.card_le_card h1) (List.toFinset_card_le as)
    exact_mod_cast this
  have hB : (bs.toFinset.card : ℝ) ≤ (as.length : ℝ) := by
    have := List.toFinset_card_le bs; rw [hlen] at this; exact_mod_cast this
  have hR : (Rl.length : ℝ) ≤ (as.length : ℝ) := by
    rw [hRl]; unfold Cfg.s; exact_mod_cast min_le_right _ _
  set sqf : Fin (cfg.J as.length) × Fin (cfg.K as.length) × Fin (cfg.L as.length) → ℝ := fun x => Real.sqrt (((2 * (runs x.1).1 : ℕ) : ℝ) ^ 3 *
            collisionProb (2 * (runs x.1).1) (gMap bs.toFinset Rl.toFinset (runs x.1) x.2.1 x.2.2) /
              (cfg.T as.length : ℝ)) with hsqf
  have hin : ∀ j : Fin (cfg.J as.length), (1 + ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (((part ((runs j).2 k) i).card : ℝ) + 1) +
      ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (((storedList (2 * (runs j).1) (cfg.T as.length) cfg.D
              (gMap bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))).length : ℝ) + 1)) ≤
      1 + ((cfg.K as.length) : ℝ) * (cfg.L as.length) * ((as.length : ℝ) + 1) + 7 * (cfg.K as.length) * (cfg.L as.length) + Q * ∑ k, ∑ i, sqf (j, k, i) := by
    intro j
    have h1 : ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (((part ((runs j).2 k) i).card : ℝ) + 1) ≤
        ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), ((as.length : ℝ) + 1) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => by linarith [hcard j k i]
    have h2 : ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (((storedList (2 * (runs j).1) (cfg.T as.length) cfg.D
              (gMap bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))).length : ℝ) + 1) ≤
        ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (7 + Q * sqf (j, k, i)) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => by linarith [hW j k i]
    have e1 : ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), ((as.length : ℝ) + 1) =
        ((cfg.K as.length) : ℝ) * (cfg.L as.length) * ((as.length : ℝ) + 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have e2 : ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (7 + Q * sqf (j, k, i)) =
        7 * (cfg.K as.length) * (cfg.L as.length) + Q * ∑ k, ∑ i, sqf (j, k, i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.mul_sum]; ring
    linarith
  have hlenR : ((RecoveryStorage3SUM.Variant.storedWords cfg as bs (Stored.ok Rl runs dr)).length : ℝ) =
      7 + (bs.toFinset.card : ℝ) + (Rl.length : ℝ) + ∑ j : Fin (cfg.J as.length), (1 +
        ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (((part ((runs j).2 k) i).card : ℝ) + 1) +
        ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (((storedList (2 * (runs j).1) (cfg.T as.length) cfg.D
              (gMap bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))).length : ℝ) + 1)) := by
    rw [len_ok]; push_cast; ring
  rw [hlenR]
  have hsq' : ∑ j : Fin (cfg.J as.length), ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), sqf (j, k, i) ≤
      Cf * F * Real.log N ^ ef := hsq
  -- numeric facts
  have hN1 : 1 ≤ N := by rw [hN]; linarith [(Nat.cast_nonneg as.length : (0 : ℝ) ≤ _)]
  have hNpos : 0 < N := by linarith
  have hlogN : Real.log N ≤ lgR := log_le_lg _
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hNF : N ≤ F := by
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ F := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hBNF : N ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) * N ≤ F := by
    calc N ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) * N = N ^ (1 / 2 - (cfg.a : ℝ) / cfg.c + 1) := by
          rw [Real.rpow_add hNpos, Real.rpow_one]
      _ ≤ F := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hF0 : 0 ≤ F := by positivity
  have hB0 : 0 ≤ N ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) := by positivity
  set P4 := lgR ^ (ef + 4) with hP4
  have hP1 : 1 ≤ P4 := one_le_pow₀ hlg1
  have hlP : lgR ≤ P4 := by
    calc lgR = lgR ^ 1 := (pow_one _).symm
      _ ≤ P4 := pow_le_pow_right₀ hlg1 (by omega)
  have hl4P : lgR ^ 4 ≤ P4 := pow_le_pow_right₀ hlg1 (by omega)
  have hl2P : lgR ^ 2 * lgR ^ ef ≤ P4 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hlg1 (by omega)
  have hlogef : Real.log N ^ ef ≤ lgR ^ ef := pow_le_pow_left₀ hlogN0 hlogN ef
  have hJ : ((cfg.J as.length) : ℝ) = cfg.cJ * lgR := by simp only [Cfg.J]; push_cast; ring
  have hK : ((cfg.K as.length) : ℝ) = cfg.cK * lgR := by simp only [Cfg.K]; push_cast; ring
  have hL0 : (0 : ℝ) ≤ (cfg.L as.length) := Nat.cast_nonneg _
  have hLB' : ((cfg.L as.length) : ℝ) ≤ 6 * N ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) * lgR ^ 2 := hLB
  have hcJ : (0 : ℝ) ≤ cfg.cJ := Nat.cast_nonneg _
  have hcK : (0 : ℝ) ≤ cfg.cK := Nat.cast_nonneg _
  have hn0' : (0 : ℝ) ≤ as.length := Nat.cast_nonneg _
  -- term bounds
  have t1 : 7 + 2 * (as.length : ℝ) ≤ 4 * F * P4 := by
    have : 7 + 2 * (as.length : ℝ) ≤ 4 * N := by rw [hN]; linarith
    have h2 := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 4 * F)
    linarith
  have t2 : ((cfg.J as.length) : ℝ) ≤ cfg.cJ * F * P4 := by
    rw [hJ]
    have hF1 : 1 ≤ F := le_trans hN1 hNF
    have h3 := mul_le_mul_of_nonneg_right hF1 (by positivity : (0 : ℝ) ≤ P4)
    have : lgR ≤ F * P4 := by linarith
    have h4 := mul_le_mul_of_nonneg_left this hcJ
    linarith
  have t3 : ((cfg.J as.length) : ℝ) * ((cfg.K as.length) * (cfg.L as.length) * ((as.length : ℝ) + 1) + 7 * (cfg.K as.length) * (cfg.L as.length)) ≤ 24 * cfg.cJ * cfg.cK * F * P4 := by
    have e : ((cfg.J as.length) : ℝ) * ((cfg.K as.length) * (cfg.L as.length) * ((as.length : ℝ) + 1) + 7 * (cfg.K as.length) * (cfg.L as.length)) =
        (cfg.cJ * cfg.cK) * lgR ^ 2 * ((cfg.L as.length) * ((as.length : ℝ) + 8)) := by rw [hJ, hK]; ring
    rw [e]
    have hm : ((cfg.L as.length) : ℝ) * ((as.length : ℝ) + 8) ≤
        (6 * N ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) * lgR ^ 2) * (4 * N) := by
      apply mul_le_mul hLB' (by rw [hN]; linarith) (by linarith) (by positivity)
    have hm2 : (6 * N ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) * lgR ^ 2) * (4 * N) ≤ 24 * F * lgR ^ 2 := by
      have : (6 * N ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) * lgR ^ 2) * (4 * N) =
          24 * (N ^ (1 / 2 - (cfg.a : ℝ) / cfg.c) * N) * lgR ^ 2 := by ring
      rw [this]
      have : (0 : ℝ) ≤ lgR ^ 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_right hBNF this
      linarith
    have hcc : 0 ≤ (cfg.cJ : ℝ) * cfg.cK * lgR ^ 2 := by positivity
    calc (cfg.cJ * cfg.cK : ℝ) * lgR ^ 2 * ((cfg.L as.length) * ((as.length : ℝ) + 8))
        ≤ (cfg.cJ * cfg.cK : ℝ) * lgR ^ 2 * (24 * F * lgR ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans hm hm2) hcc
      _ = 24 * cfg.cJ * cfg.cK * F * lgR ^ 4 := by ring
      _ ≤ 24 * cfg.cJ * cfg.cK * F * P4 := by
          apply mul_le_mul_of_nonneg_left hl4P; positivity
  have t4 : Q * (∑ j : Fin (cfg.J as.length), ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), sqf (j, k, i)) ≤
      2 * K' * U ^ 2 * Cf * F * P4 := by
    calc Q * (∑ j : Fin (cfg.J as.length), ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), sqf (j, k, i)) ≤ Q * (Cf * F * Real.log N ^ ef) :=
          mul_le_mul_of_nonneg_left hsq' hQ0
      _ ≤ Q * (Cf * F * lgR ^ ef) := by
          apply mul_le_mul_of_nonneg_left _ hQ0
          apply mul_le_mul_of_nonneg_left hlogef; positivity
      _ = 2 * K' * U ^ 2 * Cf * F * (lgR ^ 2 * lgR ^ ef) := by rw [hQ]; ring
      _ ≤ 2 * K' * U ^ 2 * Cf * F * P4 := by
          apply mul_le_mul_of_nonneg_left hl2P; positivity
  have hFP : 0 ≤ F * P4 := by positivity
  have hsumj' : ∑ j : Fin (cfg.J as.length), (1 + ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (((part ((runs j).2 k) i).card : ℝ) + 1) +
      ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), (((storedList (2 * (runs j).1) (cfg.T as.length) cfg.D
              (gMap bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))).length : ℝ) + 1)) ≤
      ((cfg.J as.length) : ℝ) * 1 + ((cfg.J as.length) : ℝ) * (((cfg.K as.length) : ℝ) * (cfg.L as.length) *
        ((as.length : ℝ) + 1) + 7 * (cfg.K as.length) * (cfg.L as.length)) +
        Q * (∑ j : Fin (cfg.J as.length), ∑ k : Fin (cfg.K as.length), ∑ i : Fin (cfg.L as.length), sqf (j, k, i)) := by
    refine le_trans (Finset.sum_le_sum fun j _ => hin j) (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    ring
  linarith

theorem main (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D) (b : ℕ) :
    ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ (as bs : List ℤ), as.Nodup → bs.Nodup →
      bs.length = as.length → ∀ st, WFStored cfg as bs st →
        ((RecoveryStorage3SUM.Variant.storedWords cfg as bs st).length : ℝ) * (wordWidth b as.length : ℝ) ≤
          softBound C (2 - (cfg.a : ℝ) / cfg.c) e as.length := by
  obtain ⟨ef, Cf, hCf, hfs⟩ := fn_sqrt_sum cfg hc hac
  obtain ⟨K', hK', hws⟩ := ws_bound cfg.D hD
  have hM1 : 0 ≤ (9 + cfg.cJ + 24 * cfg.cJ * cfg.cK +
      2 * K' * ((3 * cfg.c + 2 * cfg.a + 6 : ℕ) : ℝ) ^ 2 * Cf : ℝ) := by positivity
  set M1 : ℝ := 9 + cfg.cJ + 24 * cfg.cJ * cfg.cK +
      2 * K' * ((3 * cfg.c + 2 * cfg.a + 6 : ℕ) : ℝ) ^ 2 * Cf with hM1def
  set M : ℝ := (b : ℝ) * (2 + 2 * cfg.n0) * (cfg.n0 + 3) + b + b * M1 + 1 with hMdef
  have hM0 : 0 < M := by positivity
  refine ⟨ef + 5, M * 3 ^ (ef + 5), by positivity, ?_⟩
  intro as bs has hbs hlen st hwf
  have hww : (wordWidth b as.length : ℝ) = b * (lg as.length : ℝ) := by
    unfold wordWidth lg; push_cast; ring
  have hc' : (0 : ℝ) < cfg.c := by exact_mod_cast hc
  have hac' : 2 * (cfg.a : ℝ) ≤ cfg.c := by exact_mod_cast hac
  have hα1 : (cfg.a : ℝ) / cfg.c ≤ 1 / 2 := by rw [div_le_iff₀ hc']; linarith
  have hN1 : (1 : ℝ) ≤ (as.length : ℝ) + 2 := by linarith [(Nat.cast_nonneg as.length : (0 : ℝ) ≤ _)]
  have hF1 : (1 : ℝ) ≤ ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) :=
    Real.one_le_rpow hN1 (by linarith)
  have hlg1 : (1 : ℝ) ≤ (lg as.length : ℝ) := one_le_lg _
  have hP1 : (1 : ℝ) ≤ (lg as.length : ℝ) ^ (ef + 5) := one_le_pow₀ hlg1
  have hlP : (lg as.length : ℝ) ≤ (lg as.length : ℝ) ^ (ef + 5) := by
    calc (lg as.length : ℝ) = (lg as.length : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hlg1 (by omega)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hFP1 : 1 ≤ ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg as.length : ℝ) ^ (ef + 5) := by
    nlinarith
  have key : ((RecoveryStorage3SUM.Variant.storedWords cfg as bs st).length : ℝ) *
      ((b : ℝ) * (lg as.length : ℝ)) ≤
      M * (((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg as.length : ℝ) ^ (ef + 5)) := by
    cases st with
    | brute =>
      have hb : as.length ≤ cfg.n0 := hwf
      have hl : (RecoveryStorage3SUM.Variant.storedWords cfg as bs
          (Stored.brute : Stored as.toFinset (cfg.J as.length) (cfg.K as.length) (cfg.L as.length))).length
          = 2 + as.length + bs.length := by
        simp only [RecoveryStorage3SUM.Variant.storedWords, List.length_append, List.length_cons,
          List.length_nil]
        try omega
      rw [hl]
      have h1 : ((2 + as.length + bs.length : ℕ) : ℝ) ≤ 2 + 2 * cfg.n0 := by
        have : 2 + as.length + bs.length ≤ 2 + 2 * cfg.n0 := by omega
        exact_mod_cast this
      have h2 : (lg as.length : ℝ) ≤ cfg.n0 + 3 := by
        have : lg as.length ≤ cfg.n0 + 3 := by have := lg_le as.length; omega
        exact_mod_cast this
      have h3 : ((2 + as.length + bs.length : ℕ) : ℝ) * ((b : ℝ) * (lg as.length : ℝ)) ≤
          (b : ℝ) * (2 + 2 * cfg.n0) * (cfg.n0 + 3) := by
        have e : ((2 + as.length + bs.length : ℕ) : ℝ) * ((b : ℝ) * (lg as.length : ℝ)) =
            (b : ℝ) * (((2 + as.length + bs.length : ℕ) : ℝ) * (lg as.length : ℝ)) := by ring
        rw [e, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hb0
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : (b : ℝ) * (2 + 2 * cfg.n0) * (cfg.n0 + 3) ≤ M := by
        have : (0 : ℝ) ≤ b * M1 := by positivity
        rw [hMdef]; linarith
      have h5 := mul_le_mul_of_nonneg_left hFP1 hM0.le
      linarith
    | fail =>
      have hl : (RecoveryStorage3SUM.Variant.storedWords cfg as bs
          (Stored.fail : Stored as.toFinset (cfg.J as.length) (cfg.K as.length) (cfg.L as.length))).length
          = 1 := rfl
      rw [hl]
      push_cast
      have h1 : (b : ℝ) * (lg as.length : ℝ) ≤ (b : ℝ) * ((as.length + 2 : ℝ) ^ (2 - (cfg.a : ℝ) / cfg.c) *
          (lg as.length : ℝ) ^ (ef + 5)) := by
        apply mul_le_mul_of_nonneg_left _ hb0
        have := mul_le_mul_of_nonneg_right hF1 (by positivity : (0 : ℝ) ≤ (lg as.length : ℝ) ^ (ef + 5))
        linarith
      have h2 : (b : ℝ) ≤ M := by
        have : (0 : ℝ) ≤ b * M1 := by positivity
        have : (0 : ℝ) ≤ (b : ℝ) * (2 + 2 * cfg.n0) * (cfg.n0 + 3) := by positivity
        rw [hMdef]; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤
        ((as.length + 2 : ℝ) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg as.length : ℝ) ^ (ef + 5)))
      linarith
    | ok Rl runs dr =>
      have h := ok_len cfg hc hac ef Cf hCf hfs K' hK' hws as bs has hbs hlen Rl runs dr hwf
      have h1 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (b : ℝ) * (lg as.length : ℝ))
      have e : M1 * ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg as.length : ℝ) ^ (ef + 4) *
          ((b : ℝ) * (lg as.length : ℝ)) = (b * M1) * (((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
            (lg as.length : ℝ) ^ (ef + 5)) := by ring
      rw [e] at h1
      have h2 : (b : ℝ) * M1 ≤ M := by
        have : (0 : ℝ) ≤ (b : ℝ) * (2 + 2 * cfg.n0) * (cfg.n0 + 3) := by positivity
        rw [hMdef]; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤
        (((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg as.length : ℝ) ^ (ef + 5)))
      linarith
  rw [hww]
  refine le_trans key ?_
  unfold softBound
  have hlog := lg_le_log as.length
  have hl5 : (lg as.length : ℝ) ^ (ef + 5) ≤ (3 * Real.log ((as.length : ℝ) + 2)) ^ (ef + 5) :=
    pow_le_pow_left₀ (by linarith) hlog _
  have hF0 : (0 : ℝ) ≤ ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) := by positivity
  calc M * (((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) * (lg as.length : ℝ) ^ (ef + 5))
      ≤ M * (((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
          (3 * Real.log ((as.length : ℝ) + 2)) ^ (ef + 5)) := by
        apply mul_le_mul_of_nonneg_left _ hM0.le
        exact mul_le_mul_of_nonneg_left hl5 hF0
    _ = M * 3 ^ (ef + 5) * ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
          Real.log ((as.length : ℝ) + 2) ^ (ef + 5) := by ring

end RS3_F5p

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant in
theorem solution (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D) (b : ℕ) :
    ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ (as bs : List ℤ), as.Nodup → bs.Nodup →
      bs.length = as.length → ∀ st, WFStored cfg as bs st →
        ((RecoveryStorage3SUM.Variant.storedWords cfg as bs st).length : ℝ) * (wordWidth b as.length : ℝ) ≤
          softBound C (2 - (cfg.a : ℝ) / cfg.c) e as.length :=
  RS3_F5p.main cfg hc hac hD b
