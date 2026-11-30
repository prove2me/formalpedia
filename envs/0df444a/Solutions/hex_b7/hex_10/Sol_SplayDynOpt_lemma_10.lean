-- Prove2me | solution 1 for SplayDynOpt.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-29T00:06:57.943275+00:00
-- url     : https://prove2.me/submissions/4b74e826-e38c-45f3-9397-936bd574075f

import Mathlib
import Definitions.hex_97.hex_3d.Def_SplayDynOpt_cpg

set_option autoImplicit false

open SplayDynOpt

namespace P2MHole01_fb3c21f3
theorem solution (a b : ℤ) (ha : (0 : ℤ) ≤ a) (hab : a ≤ b) : cpg a ≤ cpg b := by
  unfold cpg
  -- Goal: ⌈1 + Real.logb 2 (1 + (a : ℝ))⌉ ≤ ⌈1 + Real.logb 2 (1 + (b : ℝ))⌉
  -- It suffices: 1 + Real.logb 2 (1 + a) ≤ 1 + Real.logb 2 (1 + b)
  -- which follows from Real.logb 2 (1 + a) ≤ Real.logb 2 (1 + b),
  -- and since logb 2 x = log x / log 2 with log 2 > 0,
  -- from Real.log (1 + a) ≤ Real.log (1 + b), which follows from 0 < 1 + a ≤ 1 + b.
  have h1 : (0 : ℝ) < 1 + (a : ℝ) := by
    norm_cast
    linarith
  have h2 : (1 : ℝ) + (a : ℝ) ≤ (1 : ℝ) + (b : ℝ) := by
    norm_cast
    linarith
  have h3 : Real.log (1 + (a : ℝ)) ≤ Real.log (1 + (b : ℝ)) :=
    Real.log_le_log h1 h2
  have h4 : (0 : ℝ) < Real.log 2 := by
    exact Real.log_pos (by norm_num)
  have h5 : Real.logb 2 (1 + (a : ℝ)) ≤ Real.logb 2 (1 + (b : ℝ)) := by
    dsimp only [Real.logb]
    -- Goal: log (1 + a) / log 2 ≤ log (1 + b) / log 2
    -- Write division as multiplication by the inverse, then use h3.
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr h4.le)
  have h6 : (1 : ℝ) + Real.logb 2 (1 + (a : ℝ)) ≤ (1 : ℝ) + Real.logb 2 (1 + (b : ℝ)) :=
    add_le_add (by linarith) h5
  exact Int.ceil_mono h6
end P2MHole01_fb3c21f3

/-- **Monotonicity.** On non-negative arguments, `cpg` does not decrease. -/
theorem cpg_mono (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) : cpg a ≤ cpg b := by
  (first | exact P2MHole01_fb3c21f3.solution a b ha hab | (apply P2MHole01_fb3c21f3.solution <;> assumption))

namespace P2MHole02_ca0740ba
-- (n - 1) ≥ 0, hence (n - 1).toNat = n - 1
lemma h_n1_toNat (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) :
    (n - (1 : ℤ)).toNat = (n - (1 : ℤ)) := by
  rw [Int.toNat_of_nonneg (by nlinarith)]

-- real form of the same fact
lemma h_n1_toNat_real (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) :
    ((n - (1 : ℤ)).toNat : ℝ) = ((n - (1 : ℤ)) : ℝ) := by
  exact_mod_cast h_n1_toNat z n hz hn

-- (→) 1. cpg z ≤ n gives 1 + logb 2 (1 + z) ≤ n, hence logb 2 (1 + z) ≤ n - 1
lemma h_logb_le (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) (h : cpg z ≤ n) :
    Real.logb 2 (1 + (z : ℝ)) ≤ ((n - (1 : ℤ)) : ℝ) := by
  have h1 : (1 : ℝ) + Real.logb 2 (1 + (z : ℝ)) ≤ (n : ℝ) := by
    unfold cpg at h
    rw [Int.ceil_le] at h
    exact h
  have heq : ((n - (1 : ℤ)) : ℝ) = (n : ℝ) - 1 := by
    norm_num
  have hsub' : Real.logb 2 (1 + (z : ℝ)) ≤ (n : ℝ) - 1 := by linarith [h1]
  rw [heq]
  exact hsub'

-- (→) 2. hence log (1 + z) ≤ log 2 · (n - 1)
lemma h_log_le (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) (h : cpg z ≤ n) :
    Real.log (1 + (z : ℝ)) ≤ Real.log 2 * ((n - (1 : ℤ)) : ℝ) := by
  exact (div_le_iff₀' (Real.log_pos (show (1 : ℝ) < 2 by norm_num))).mp (h_logb_le z n hz hn h)

-- (→) 3. hence 1 + z ≤ 2 ^ (n - 1).toNat (as a real)
lemma h_1z_le (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) (h : cpg z ≤ n) :
    1 + (z : ℝ) ≤ (2 : ℝ) ^ (n - (1 : ℤ)).toNat := by
  have hlog : Real.log (1 + (z : ℝ)) ≤ Real.log 2 * ((n - (1 : ℤ)) : ℝ) := h_log_le z n hz hn h
  have hpos : 0 < 1 + (z : ℝ) := by
    have : 0 ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hk_nn : ((n - (1 : ℤ)).toNat : ℝ) = ((n - (1 : ℤ)) : ℝ) := h_n1_toNat_real z n hz hn
  have hlog_pow : Real.log ((2 : ℝ) ^ (n - (1 : ℤ)).toNat) = ((n - (1 : ℤ)).toNat : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have hlog2pow : Real.log (1 + (z : ℝ)) ≤ Real.log ((2 : ℝ) ^ (n - (1 : ℤ)).toNat) := by
    calc
      Real.log (1 + (z : ℝ)) ≤ Real.log 2 * ((n - (1 : ℤ)) : ℝ) := hlog
      _ = ((n - (1 : ℤ)) : ℝ) * Real.log 2 := by ring_nf
      _ = ((n - (1 : ℤ)).toNat : ℝ) * Real.log 2 := by rw [← hk_nn]
      _ = Real.log ((2 : ℝ) ^ (n - (1 : ℤ)).toNat) := by rw [← hlog_pow]
  have h2kpos : 0 < (2 : ℝ) ^ (n - (1 : ℤ)).toNat := by positivity
  have : Real.exp (Real.log (1 + (z : ℝ))) ≤ Real.exp (Real.log ((2 : ℝ) ^ (n - (1 : ℤ)).toNat)) := by
    apply Real.exp_le_exp.mpr
    exact hlog2pow
  rw [Real.exp_log hpos, Real.exp_log h2kpos] at this
  exact this

-- (→) 4. hence z ≤ 2 ^ (n - 1).toNat - 1 in ℤ
lemma h_z_le (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) (h : cpg z ≤ n) :
    z ≤ (2 : ℤ) ^ (n - (1 : ℤ)).toNat - (1 : ℤ) := by
  have h1z : 1 + (z : ℝ) ≤ (2 : ℝ) ^ (n - (1 : ℤ)).toNat := h_1z_le z n hz hn h
  have hz : (z : ℝ) ≤ (2 : ℝ) ^ (n - (1 : ℤ)).toNat - 1 := by linarith [h1z]
  let m := (2 : ℤ) ^ (n - (1 : ℤ)).toNat - (1 : ℤ)
  apply (Int.cast_le : (z : ℝ) ≤ (m : ℝ) ↔ z ≤ m).mp
  simpa [m, Int.cast_sub, Int.cast_pow, Real.rpow_natCast, Int.cast_one] using hz

-- (←) 1. z ≤ 2 ^ k - 1 gives 1 + z ≤ 2 ^ k (as a real)
lemma h_1z_le' (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) (h : z ≤ (2 : ℤ) ^ (n - (1 : ℤ)).toNat - (1 : ℤ)) :
    1 + (z : ℝ) ≤ (2 : ℝ) ^ (n - (1 : ℤ)).toNat := by
  have hzr : (z : ℝ) ≤ (2 : ℝ) ^ (n - (1 : ℤ)).toNat - 1 := by
    let m := (2 : ℤ) ^ (n - (1 : ℤ)).toNat - (1 : ℤ)
    have h0 := (Int.cast_le : (z : ℝ) ≤ (m : ℝ) ↔ z ≤ m).mpr h
    simpa [m, Int.cast_sub, Int.cast_pow, Real.rpow_natCast, Int.cast_one] using h0
  linarith [hzr]

-- (←) 2. hence log (1 + z) ≤ k · log 2 = log 2 · (n - 1)
lemma h_log_le' (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) (h : z ≤ (2 : ℤ) ^ (n - (1 : ℤ)).toNat - (1 : ℤ)) :
    Real.log (1 + (z : ℝ)) ≤ Real.log 2 * ((n - (1 : ℤ)) : ℝ) := by
  have h1z : 1 + (z : ℝ) ≤ (2 : ℝ) ^ (n - (1 : ℤ)).toNat := h_1z_le' z n hz hn h
  have hpos : 0 < 1 + (z : ℝ) := by
    have : 0 ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hlog : Real.log (1 + (z : ℝ)) ≤ Real.log ((2 : ℝ) ^ (n - (1 : ℤ)).toNat) := by
    apply Real.log_le_log hpos
    exact h1z
  have hpow : Real.log ((2 : ℝ) ^ (n - (1 : ℤ)).toNat) = ((n - (1 : ℤ)).toNat : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have hnn : ((n - (1 : ℤ)).toNat : ℝ) = ((n - (1 : ℤ)) : ℝ) := h_n1_toNat_real z n hz hn
  calc
    Real.log (1 + (z : ℝ)) ≤ Real.log ((2 : ℝ) ^ (n - (1 : ℤ)).toNat) := hlog
    _ = ((n - (1 : ℤ)).toNat : ℝ) * Real.log 2 := by rw [hpow]
    _ = ((n - (1 : ℤ)) : ℝ) * Real.log 2 := by rw [hnn]
    _ = Real.log 2 * ((n - (1 : ℤ)) : ℝ) := by ring_nf

-- (←) 3. hence logb 2 (1 + z) ≤ n - 1
lemma h_logb_le' (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) (h : z ≤ (2 : ℤ) ^ (n - (1 : ℤ)).toNat - (1 : ℤ)) :
    Real.logb 2 (1 + (z : ℝ)) ≤ ((n - (1 : ℤ)) : ℝ) := by
  exact (div_le_iff₀' (Real.log_pos (show (1 : ℝ) < 2 by norm_num))).mpr (h_log_le' z n hz hn h)

-- (←) 4. hence 1 + logb 2 (1 + z) ≤ n
lemma h_ceil (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) (h : z ≤ (2 : ℤ) ^ (n - (1 : ℤ)).toNat - (1 : ℤ)) :
    1 + Real.logb 2 (1 + (z : ℝ)) ≤ (n : ℝ) := by
  have hsub : Real.logb 2 (1 + (z : ℝ)) ≤ ((n - (1 : ℤ)) : ℝ) := h_logb_le' z n hz hn h
  have heq : ((n - (1 : ℤ)) : ℝ) = (n : ℝ) - 1 := by
    norm_num
  rw [heq] at hsub
  linarith

theorem solution (z n : ℤ) (hz : (0 : ℤ) ≤ z) (hn : (1 : ℤ) ≤ n) :
  cpg z ≤ n ↔ z ≤ (2 : ℤ) ^ (n - (1 : ℤ)).toNat - (1 : ℤ) := by
  constructor
  · intro h
    exact h_z_le z n hz hn h
  · intro h
    have h1 : 1 + Real.logb 2 (1 + (z : ℝ)) ≤ (n : ℝ) := h_ceil z n hz hn h
    unfold cpg
    rw [Int.ceil_le]
    exact h1
end P2MHole02_ca0740ba

-- riskiest
/-- **Threshold form.** For `z ≥ 0` and `n ≥ 1`, `cpg z ≤ n` exactly when
  `z ≤ 2^(n-1) - 1` (the top of the `n`-th power-of-2 interval of `1 + z`). -/
theorem cpg_le_iff (z n : ℤ) (hz : 0 ≤ z) (hn : 1 ≤ n) :
    cpg z ≤ n ↔ z ≤ (2 : ℤ) ^ (n - 1).toNat - 1 := by
  (first | exact P2MHole02_ca0740ba.solution z n hz hn | (apply P2MHole02_ca0740ba.solution <;> assumption))

/-- **The base value.** `cpg 1 = 2`. -/
theorem cpg_one : cpg 1 = 2 := by
  have h : Real.logb 2 (1 + (1 : ℝ)) = 1 := by norm_num [Real.logb, Real.log_rpow]
  simp [cpg, h]

/-- **Lemma 10 (on ranks).** Let `v, w` be two heap-children of `u` in the same lazy interval `I`
with interval gap `g`, with point gaps `x = rank w − rank u − g` and `y = rank v − rank u − g ≥ 0`,
and `rank v < rank w`. After the internal pairing, `w` joins the growing interval of `v`
(interval gap `0`), so its new point gap is `x' = rank w − rank v`. Then
`cpg(x') ≤ cpg(x)`, and if the pairing is good (`cpg(x) = cpg(y)`) then `cpg(x') ≤ cpg(x) − 1`.

Chmel, Haeupler, Hladík, Koucký, Roeyskoe, Rozhoň, Sladký, Tarjan, *Splay trees are almost
dynamically optimal*, arXiv:2607.18498 (version of 2026-11-02, sha256 6881e83c…), Lemma 10, p.20 (with Definitions 7–9, p.19).

**Formalization Note.** The lazy-interval objects of the lemma are unfolded into the integers
`ru, rv, rw` (ranks of the owner `u`, the winner `v` and the loser `w`) and `g` (the interval gap
of `I`). "Internal" is encoded by the common owner and interval gap; "different ranks, `w` the
loser" by `rv < rw`; `y ≥ 0` because `g` is the minimum gap of `I`. Ranks and gaps range over
all integers. -/
theorem solution :
    ∀ ru rv rw g : ℤ, 0 ≤ rv - ru - g → rv < rw →
      cpg (rw - rv) ≤ cpg (rw - ru - g) ∧
      (cpg (rw - ru - g) = cpg (rv - ru - g) → cpg (rw - rv) ≤ cpg (rw - ru - g) - 1) := by
  intro ru rv rw g hy hlt
  set x := rw - ru - g
  set y := rv - ru - g
  set xp := rw - rv
  have hxy : x = xp + y := by ring
  have hx1 : 1 ≤ xp := by linarith
  have hx0 : 0 ≤ xp := by linarith
  have hxl : xp ≤ x := by linarith [hxy, hy]
  have hx : 0 ≤ x := by linarith
  -- Part 1: the contracted point gap does not increase, by monotonicity on 0 ≤ xp ≤ x.
  have h1 : cpg (rw - rv) ≤ cpg (rw - ru - g) :=
    by simpa [xp, x] using cpg_mono xp x hx0 hxl
  -- Part 2: good pairing, cpg x = cpg y.
  have h2 : cpg (rw - ru - g) = cpg (rv - ru - g) → cpg (rw - rv) ≤ cpg (rw - ru - g) - 1 := by
    intro hgood
    set c := cpg x
    have hx1x : 1 ≤ x := by linarith [hx1, hxl]
    have hc2 : 2 ≤ c := by simpa [c] using le_trans (le_of_eq cpg_one.symm) (cpg_mono 1 x (by norm_num) hx1x)
    have hc1 : 1 ≤ c := by linarith
    have hcy : cpg y = c := by simpa [c, x, y] using hgood.symm
    have hny : ¬ cpg y ≤ c - 1 := by
      rw [hcy]
      intro h
      linarith
    have hsub : ((c - 1) - 1).toNat = (c - 2).toNat := by omega
    -- y sits at least at the bottom of the c-th power-of-2 interval: y ≥ 2^(c-2)
    have hy2 : (2 : ℤ) ^ (c - 2).toNat ≤ y := by
      have hiff : cpg y ≤ c - 1 ↔ y ≤ (2 : ℤ) ^ ((c - 1) - 1).toNat - 1 :=
        cpg_le_iff y (c - 1) hy (by linarith)
      have hn : ¬ y ≤ (2 : ℤ) ^ ((c - 1) - 1).toNat - 1 := mt hiff.mpr hny
      have hlt : (2 : ℤ) ^ ((c - 1) - 1).toNat - 1 < y := not_le.mp hn
      have hge : (2 : ℤ) ^ ((c - 1) - 1).toNat ≤ y := by linarith
      simpa [hsub] using hge
    -- x sits at most at the top of the (c-1)-st power-of-2 interval: x ≤ 2^(c-1) - 1
    have hx2 : x ≤ (2 : ℤ) ^ (c - 1).toNat - 1 :=
      (cpg_le_iff x c hx hc1).1 (by simp [c])
    -- the gap of w shrinks by at least the size of the lower half of the interval
    have hxp : xp = x - y := by linarith [hxy]
    have hpb : xp ≤ (2 : ℤ) ^ (c - 2).toNat - 1 := by
      have hexp : (c - 1).toNat = (c - 2).toNat + 1 := by omega
      have hpow : (2 : ℤ) ^ (c - 1).toNat = 2 * (2 : ℤ) ^ (c - 2).toNat := by
        rw [hexp, pow_succ']
      linarith [hpow, hx2, hy2, hxp]
    exact (cpg_le_iff xp (c - 1) hx0 (by linarith)).2 (by simpa [hsub] using hpb)
  exact ⟨h1, h2⟩
