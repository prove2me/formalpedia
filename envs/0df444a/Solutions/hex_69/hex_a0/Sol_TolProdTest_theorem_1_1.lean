-- Prove2me | solution 1 for TolProdTest.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:52:07.833191+00:00
-- url     : https://prove2.me/submissions/cfa20c53-bf23-43d7-8426-b70402cfd9fa
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_32.hex_a2.Def_TolProdTest_fprod
import Definitions.hex_e7.hex_87.Def_TolProdTest_acceptProbMixed
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow

import Theorems.hex_5d.hex_51.Thm_TolProdTest_theorem_3_8_copies
import Theorems.hex_bc.hex_95.Thm_TolProdTest_theorem_3_8_statistical
import Theorems.hex_74.hex_0c.Thm_TolProdTest_theorem_3_8_implementation

set_option autoImplicit false

open Matrix

open TolProdTest
namespace TolProdTest.T11

lemma protoK_pos {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) : 1 ≤ protoK a b := by
  have hx : 0 < a - b := by linarith
  have heta : 0 < protoEta a b := by unfold protoEta; linarith
  have hc : 0 < protoC a b := by unfold protoC; linarith
  have hq : (13 : ℝ) ≤ protoQ a b := by
    unfold protoQ
    exact_mod_cast le_max_left _ _
  have hR : (0 : ℝ) < protoR a b := by
    unfold protoR
    have : 0 < 4 * (protoQ a b : ℝ) / protoEta a b := by positivity
    exact_mod_cast Nat.ceil_pos.mpr this
  have hce : 1 ≤ protoC a b / protoEta a b := by
    rw [le_div_iff₀ heta]
    unfold protoC protoEta
    linarith
  have hlog : 0 < Real.log (8 * Real.exp 1 * (protoQ a b : ℝ) * protoC a b / protoEta a b) := by
    apply Real.log_pos
    have he : 1 < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have : 8 * Real.exp 1 * (protoQ a b : ℝ) * protoC a b / protoEta a b =
        8 * Real.exp 1 * (protoQ a b : ℝ) * (protoC a b / protoEta a b) := by ring
    rw [this]
    have h1 : 1 ≤ 8 * Real.exp 1 * (protoQ a b : ℝ) := by nlinarith
    nlinarith
  unfold protoK
  apply Nat.one_le_iff_ne_zero.mpr
  apply Nat.pos_iff_ne_zero.mp
  apply Nat.ceil_pos.mpr
  have : 0 < 8 * (protoQ a b : ℝ) * (protoR a b : ℝ) * protoC a b / protoEta a b := by
    have : (0 : ℝ) < protoQ a b := by linarith
    positivity
  positivity

end TolProdTest.T11

open TolProdTest.T11

/-- **Theorem 1.1 (Fully tolerant product-state tester)**, Bao, Helsen, Nguyen, *Fully tolerant product state testing and closest product state learning*, arXiv:2610.01979 (version of October 1st 2026, sha256 9e43ab25…), p.3: "There is an algorithm that solves Problem 1.1
with probability at least 1 − δ with sample complexity 2^{Õ((a−b)^{−5})} log(2/δ) and computational complexity
2^{Õ((a−b)^{−5})} n poly(log(2nd/δ))."

Problem 1.1 (p.2): "Let n ≥ 1, d ≥ 2, and let the unknown state ρ ∈ D((C^d)^{⊗n}). … Fix thresholds 1 ≥ a > b ≥ 0.
Promised that ρ satisfies either F_prod(ρ) ≥ a or F_prod(ρ) ≤ b, decide which is the case using copies of ρ. … the
algorithms are required to succeed with probability at least 1 − δ, where δ ∈ (0, 1/2) denotes the failure
probability."

There is an absolute constant `C > 0` such that for all `1 ≥ a > b ≥ 0`, `δ ∈ (0, 1/2)`, `n ≥ 1`, `d ≥ 2` there is a
circuit over `{H, S, T, X, CNOT}` on `N` encoded copies of `ρ` and `m` ancillas, fixed before `ρ`, with
`N ≤ 2^{C Δ^{−5} log(e/Δ)^C} log(2/δ)` and at most `2^{C Δ^{−5} log(e/Δ)^C} n log(2nd/δ)^C` gates (`Δ = a − b`),
that accepts every density operator with `F_prod(ρ) ≥ a` with probability at least `1 − δ` and every density
operator with `F_prod(ρ) ≤ b` with probability at most `δ`.

**Formalization Note** The paper names no computational model. An algorithm is a gate list over the published gate
set `ShiShallow.Instr` (`H, S, T, X, CNOT`), acting on `N` copies of `ρ` encoded qudit by qudit
(`Nat.clog 2 d` wires per qudit, little-endian, copy-major) and `m` ancillas in `|0⟩`; it answers "`F_prod(ρ) ≥ a`"
iff wire `out` reads `1` (`acceptProbMixed`); sample complexity is `N`, computational complexity the number of
gates; the circuit may depend on `(a, b, δ, n, d)` but not on `ρ`. `Õ` and `poly` are one absolute constant `C`,
chosen before `a, b, δ, n, d`; `log(e/Δ) ≥ 1` replaces `log(1/Δ)` so the polylogarithmic factor does not vanish at
`Δ = 1`. -/

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ a b δ : ℝ, 0 ≤ b → b < a → a ≤ 1 → 0 < δ → δ < 1 / 2 →
      ∀ n d : ℕ, 1 ≤ n → 2 ≤ d →
      ∃ (N m : ℕ) (out : Fin (N * n * qd d + m)) (gates : List (ShiShallow.Instr (N * n * qd d + m))),
        (N : ℝ) ≤ (2 : ℝ) ^ (C * (a - b) ^ (-5 : ℝ) * Real.log (Real.exp 1 / (a - b)) ^ C) *
            Real.log (2 / δ) ∧
        (gates.length : ℝ) ≤ (2 : ℝ) ^ (C * (a - b) ^ (-5 : ℝ) * Real.log (Real.exp 1 / (a - b)) ^ C) *
            n * Real.log (2 * n * d / δ) ^ C ∧
        ∀ ρ : Matrix (Config n d) (Config n d) ℂ, WildeQIT.IsDensityOperator ρ →
          (a ≤ fprod ρ → 1 - δ ≤ acceptProbMixed (ShadowTomography.UpperBound.tensorPow ρ N) gates out) ∧
          (fprod ρ ≤ b → acceptProbMixed (ShadowTomography.UpperBound.tensorPow ρ N) gates out ≤ δ) := by 
  obtain ⟨C₁, hC₁, hcop⟩ := TolProdTest.theorem_3_8_copies
  obtain ⟨C₂, hC₂, himpl⟩ := TolProdTest.theorem_3_8_implementation
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K₀ : ℝ := |Real.log (C₂ * 5 ^ C₂)| with hK₀
  set C : ℝ := 2 + C₂ + (K₀ + (2 + C₂) * C₁) / Real.log 2 with hCdef
  have hK₀0 : 0 ≤ K₀ := abs_nonneg _
  have hCl : K₀ + (2 + C₂) * C₁ ≤ Real.log 2 * C := by
    rw [hCdef, mul_add, mul_div_cancel₀ _ hl2.ne']
    have : 0 ≤ Real.log 2 * (2 + C₂) := by positivity
    linarith
  have hC2 : 2 + C₂ ≤ C := by
    rw [hCdef]
    have : 0 ≤ (K₀ + (2 + C₂) * C₁) / Real.log 2 := by positivity
    linarith
  refine ⟨C, by linarith, fun a b δ hb hab ha hδ hδ2 n d hn hd => ?_⟩
  obtain ⟨m, out, gates, hlen, hacc⟩ := himpl a b δ hb hab ha hδ hδ2 n d hn hd
  have hstat := fun ρ hρ => TolProdTest.theorem_3_8_statistical a b δ hb hab ha hδ hδ2 hn hd ρ hρ
  have hKT := hcop a b δ hb hab ha hδ hδ2
  refine ⟨protoT a b δ * protoK a b, m, out, gates, ?_, ?_, ?_⟩
  rotate_left 2
  · intro ρ hρ
    have h1 := hacc ρ hρ
    have h2 := hstat ρ hρ
    rw [abs_le] at h1
    constructor
    · intro hf
      have := h2.1 hf
      linarith [h1.1]
    · intro hf
      have := h2.2 hf
      linarith [h1.2]
  all_goals
    -- common real-analysis setup
    have hx : 0 < a - b := by linarith
    have hx1 : a - b ≤ 1 := by linarith
    set x := a - b with hxdef
    set L := Real.log (Real.exp 1 / x) with hLdef
    have hL1 : 1 ≤ L := by
      rw [hLdef, Real.log_div (Real.exp_pos 1).ne' hx.ne', Real.log_exp]
      have : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
      linarith
    have hx5 : 1 ≤ x ^ (-5 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by norm_num)
    set u := x ^ (-5 : ℝ) * L ^ 2 with hudef
    have hu1 : 1 ≤ u := by
      have : 1 ≤ L ^ 2 := one_le_pow₀ hL1
      exact one_le_mul_of_one_le_of_one_le hx5 this
    have hLC : L ^ 2 ≤ L ^ C := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
    have hG : Real.exp (Real.log 2 * C * u) ≤ (2 : ℝ) ^ (C * x ^ (-5 : ℝ) * L ^ C) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hCpos : 0 ≤ C := by linarith
      have : x ^ (-5 : ℝ) * L ^ 2 ≤ x ^ (-5 : ℝ) * L ^ C :=
        mul_le_mul_of_nonneg_left hLC (by linarith)
      have h2 : Real.log 2 * C * u ≤ Real.log 2 * C * (x ^ (-5 : ℝ) * L ^ C) :=
        mul_le_mul_of_nonneg_left (by rw [hudef]; exact this) (by positivity)
      calc Real.log 2 * C * u ≤ Real.log 2 * C * (x ^ (-5 : ℝ) * L ^ C) := h2
        _ = Real.log 2 * (C * x ^ (-5 : ℝ) * L ^ C) := by ring
    set E := Real.exp (C₁ * x ^ (-5 : ℝ) * L ^ 2) with hEdef
    have hEu : E = Real.exp (C₁ * u) := by rw [hEdef, hudef]; ring_nf
    have hE1 : 1 ≤ E := by rw [hEu]; exact Real.one_le_exp (by positivity)
    have hEG : E ≤ (2 : ℝ) ^ (C * x ^ (-5 : ℝ) * L ^ C) := by
      refine le_trans ?_ hG
      rw [hEu]
      apply Real.exp_le_exp.mpr
      have h1 : C₁ ≤ (2 + C₂) * C₁ := le_mul_of_one_le_left hC₁.le (by linarith)
      have : C₁ ≤ Real.log 2 * C := by linarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have hGpos : 0 < (2 : ℝ) ^ (C * x ^ (-5 : ℝ) * L ^ C) := by positivity
    have hlog2δ : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  · -- copies bound
    have h := hKT
    have hcast : ((protoT a b δ * protoK a b : ℕ) : ℝ) = ((protoK a b * protoT a b δ : ℕ) : ℝ) := by
      rw [mul_comm]
    rw [hcast]
    calc ((protoK a b * protoT a b δ : ℕ) : ℝ) ≤ E * Real.log (2 / δ) := h
      _ ≤ (2 : ℝ) ^ (C * x ^ (-5 : ℝ) * L ^ C) * Real.log (2 / δ) :=
          mul_le_mul_of_nonneg_right hEG hlog2δ
  · -- gate bound
    set Λ := Real.log (2 * n * d / δ) with hΛdef
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hnd : (2 : ℝ) ≤ n * d := by
      calc (2 : ℝ) = 1 * 2 := by norm_num
        _ ≤ (n : ℝ) * d := mul_le_mul hnr hdr (by norm_num) (by linarith)
    have h2n : (1 : ℝ) ≤ 2 * n := by linarith
    have h2d : (1 : ℝ) ≤ 2 * d := by linarith
    have hn2nd : (n : ℝ) ≤ 2 * n * d := by
      calc (n : ℝ) = n * 1 := by ring
        _ ≤ n * (2 * d) := mul_le_mul_of_nonneg_left h2d (by linarith)
        _ = 2 * n * d := by ring
    have hd2nd : (d : ℝ) ≤ 2 * n * d := by
      calc (d : ℝ) = 1 * d := by ring
        _ ≤ (2 * n) * d := mul_le_mul_of_nonneg_right h2n (by linarith)
    have h22nd : (2 : ℝ) ≤ 2 * n * d := by linarith
    have h8 : 8 ≤ 2 * (n : ℝ) * d / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have hΛ1 : 1 ≤ Λ := by
      rw [hΛdef]
      have : Real.exp 1 ≤ 2 * (n : ℝ) * d / δ := by
        have : Real.exp 1 < 8 := by
          have := Real.exp_one_lt_d9
          linarith
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 * n * d / δ) := Real.log_le_log (Real.exp_pos 1) this
    have hRHS0 : 0 ≤ (2 : ℝ) ^ (C * x ^ (-5 : ℝ) * L ^ C) * n * Λ ^ C := by positivity
    by_cases hT : protoT a b δ = 0
    · have hTr : (protoT a b δ : ℝ) = 0 := by exact_mod_cast hT
      have : (gates.length : ℝ) ≤ 0 := by
        have h := hlen
        rw [hTr, mul_zero, zero_mul] at h
        exact h
      linarith
    have hT1 : (1 : ℝ) ≤ protoT a b δ := by
      have : 1 ≤ protoT a b δ := Nat.one_le_iff_ne_zero.mpr hT
      exact_mod_cast this
    have hK1 : (1 : ℝ) ≤ protoK a b := by exact_mod_cast protoK_pos hb hab
    have hKTr : (protoK a b : ℝ) * protoT a b δ ≤ E * Λ := by
      have h := hKT
      push_cast at h
      have : Real.log (2 / δ) ≤ Λ := by
        rw [hΛdef]
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff_of_pos_right hδ]
        exact h22nd
      calc (protoK a b : ℝ) * protoT a b δ ≤ E * Real.log (2 / δ) := h
        _ ≤ E * Λ := mul_le_mul_of_nonneg_left this (by linarith)
    have hTb : (protoT a b δ : ℝ) ≤ E * Λ := by
      calc (protoT a b δ : ℝ) = 1 * protoT a b δ := (one_mul _).symm
        _ ≤ (protoK a b : ℝ) * protoT a b δ := mul_le_mul_of_nonneg_right hK1 (by linarith)
        _ ≤ E * Λ := hKTr
    have hKb : (protoK a b : ℝ) ≤ E * Λ := by
      calc (protoK a b : ℝ) = protoK a b * 1 := (mul_one _).symm
        _ ≤ (protoK a b : ℝ) * protoT a b δ := mul_le_mul_of_nonneg_left hT1 (by linarith)
        _ ≤ E * Λ := hKTr
    have hEΛ : Λ ≤ E * Λ := le_mul_of_one_le_left (by linarith) hE1
    have hlogd : Real.log d ≤ Λ := by
      rw [hΛdef]
      apply Real.log_le_log (by linarith)
      rw [le_div_iff₀ hδ]
      have : (d : ℝ) * δ ≤ d := by
        calc (d : ℝ) * δ ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = d := mul_one _
      linarith
    have hlognT : Real.log (n * (protoT a b δ : ℝ) / δ) ≤ 3 * E * Λ := by
      have hpos : 0 < (n : ℝ) * protoT a b δ / δ := by positivity
      have e1 : Real.log (n * (protoT a b δ : ℝ) / δ) = Real.log ((n : ℝ) / δ) + Real.log (protoT a b δ) := by
        rw [show (n : ℝ) * protoT a b δ / δ = (n / δ) * protoT a b δ by ring,
          Real.log_mul (by positivity) (by linarith)]
      have e2 : Real.log ((n : ℝ) / δ) ≤ Λ := by
        rw [hΛdef]
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff_of_pos_right hδ]
        exact hn2nd
      have e3 : Real.log (protoT a b δ) ≤ E * Λ := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < protoT a b δ by linarith)
        linarith
      rw [e1]
      linarith
    have hbase0 : 0 ≤ (protoK a b : ℝ) + Real.log d + Real.log (n * (protoT a b δ : ℝ) / δ) := by
      have h1 : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log (n * (protoT a b δ : ℝ) / δ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hδ]
        have : (1 : ℝ) ≤ n * protoT a b δ := one_le_mul_of_one_le_of_one_le hnr hT1
        linarith
      linarith
    have hbase : (protoK a b : ℝ) + Real.log d + Real.log (n * (protoT a b δ : ℝ) / δ) ≤
        5 * E * Λ := by linarith
    have hpow : ((protoK a b : ℝ) + Real.log d + Real.log (n * (protoT a b δ : ℝ) / δ)) ^ C₂ ≤
        (5 * E * Λ) ^ C₂ := Real.rpow_le_rpow hbase0 hbase hC₂.le
    have hsplit : (5 * E * Λ) ^ C₂ = 5 ^ C₂ * E ^ C₂ * Λ ^ C₂ := by
      rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num) (by linarith)]
    have hEC₂ : E ^ C₂ = Real.exp (C₂ * C₁ * u) := by
      rw [hEu, ← Real.exp_mul]
      ring_nf
    have hconst : C₂ * 5 ^ C₂ * (E * E ^ C₂) ≤ (2 : ℝ) ^ (C * x ^ (-5 : ℝ) * L ^ C) := by
      refine le_trans ?_ hG
      have hc0 : 0 < C₂ * 5 ^ C₂ := by positivity
      have hc : C₂ * 5 ^ C₂ ≤ Real.exp (K₀ * u) := by
        calc C₂ * 5 ^ C₂ = Real.exp (Real.log (C₂ * 5 ^ C₂)) := (Real.exp_log hc0).symm
          _ ≤ Real.exp (K₀ * u) := by
              apply Real.exp_le_exp.mpr
              have : Real.log (C₂ * 5 ^ C₂) ≤ K₀ := le_abs_self _
              have h2 : K₀ ≤ K₀ * u := le_mul_of_one_le_right hK₀0 hu1
              linarith
      rw [hEC₂, hEu, ← Real.exp_add]
      calc C₂ * 5 ^ C₂ * Real.exp (C₁ * u + C₂ * C₁ * u) ≤
          Real.exp (K₀ * u) * Real.exp (C₁ * u + C₂ * C₁ * u) :=
            mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
        _ = Real.exp (K₀ * u + (C₁ * u + C₂ * C₁ * u)) := by rw [← Real.exp_add]
        _ ≤ Real.exp (Real.log 2 * C * u) := by
            apply Real.exp_le_exp.mpr
            have e : (2 + C₂) * C₁ = 2 * C₁ + C₂ * C₁ := by ring
            have h3 : K₀ + C₁ + C₂ * C₁ ≤ Real.log 2 * C := by linarith
            have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ u by linarith)
            linarith
    have hΛpow : Λ * Λ ^ C₂ ≤ Λ ^ C := by
      calc Λ * Λ ^ C₂ = Λ ^ (1 + C₂) := by
            rw [Real.rpow_add (by linarith), Real.rpow_one]
        _ ≤ Λ ^ C := Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith)
    have hE0 : 0 ≤ E ^ C₂ := by positivity
    have hΛ0 : 0 ≤ Λ ^ C₂ := by positivity
    calc (gates.length : ℝ) ≤ C₂ * n * (protoT a b δ : ℝ) *
          ((protoK a b : ℝ) + Real.log d + Real.log (n * (protoT a b δ : ℝ) / δ)) ^ C₂ := hlen
      _ ≤ C₂ * n * (E * Λ) * (5 * E * Λ) ^ C₂ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hTb (by positivity)) hpow
            (by positivity) (by positivity)
      _ = (C₂ * 5 ^ C₂ * (E * E ^ C₂)) * n * (Λ * Λ ^ C₂) := by rw [hsplit]; ring
      _ ≤ (2 : ℝ) ^ (C * x ^ (-5 : ℝ) * L ^ C) * n * Λ ^ C := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hconst (by positivity)) hΛpow
            (by positivity) (by positivity)
