-- Prove2me | solution 1 for Young.Hybrid.smoothSum_le_pieces
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:36:30.725482+00:00
-- url     : https://prove2.me/submissions/ecbf0adf-ef00-4821-a8d7-07698e6873a1

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_68.hex_7b.Thm_Young_Hybrid_conj_mainConst
import Theorems.hex_6c.hex_69.Thm_Young_Hybrid_mainInf_eq
import Theorems.hex_12.hex_57.Thm_Young_Hybrid_shiftTotal_eq
import Theorems.hex_64.hex_a7.Thm_Young_Hybrid_smallPart_main_eq
import Theorems.hex_9b.hex_c0.Thm_Young_Hybrid_smoothSumInf_eq
import Theorems.hex_87.hex_7b.Thm_Young_Hybrid_smoothSumSmall_split
import Theorems.hex_f2.hex_4b.Thm_Young_Hybrid_smoothSum_le_sub
import Theorems.hex_09.hex_e5.Thm_Young_Hybrid_sum_offPlus_main_shift
import Theorems.hex_97.hex_1c.Thm_Young_Hybrid_sum_sInfTerm_eq
import Mathlib

/-!
# Theorem 1.6: the bound for one box

`S ≤ S_∞ − S_{≤Y}`, and `S_∞ − S_{≤Y}` is the diagonal of `S_∞`, minus the prefactor times the
main-term difference, plus `2 Re O₊′`, minus the shifted part of `S_{≤Y}`.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

/-- `S_∞ = diag + O + conj O` with `O = Σ_q w(q/Q) qk O₊(q)`. -/
theorem smoothSumInf_eq_diag_add (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ _ ↦ True) Q T N α : ℝ) : ℂ) =
      (∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x) +
      ((∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α) +
        conj (∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α)) := by
  rw [smoothSumInf_eq w hk hT α, map_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [sum_sInfTerm_eq, ← Complex.add_conj]
  simp only [map_mul, Complex.conj_ofReal, map_natCast]
  ring









end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- The bound `S ≤ ‖diag‖ + ‖c‖ ‖main difference‖ + 2 ‖O₊′‖ + ‖S′_{≤Y}‖`. -/
theorem solution (w : YWeight) {Q T N Y ε : ℝ} {k B J : ℕ} (hQ : 0 < Q) (hT : 0 < T)
    (hε : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hYQ : Y ≤ Q / 4) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B)
    (hB : 4 * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) / (k * Q) ≤ B) (hJ : ⌊N⌋₊ * ⌊N⌋₊ ≤ 2 ^ J) :
    let Minf := ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
              mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
            α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y
          else 0
    smoothSum w Q k T N α ≤
      ‖∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x‖ +
      ‖((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1‖ *
        ‖(∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v) - (Minf + conj Minf)‖ +
      2 * ‖1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t‖ +
      ‖smallPart w Q T N Y k α (shiftF w Q ε k)‖ := by
  intro Minf
  have hk0 : k ≠ 0 := by omega
  have h1 := smoothSum_le_sub w hQ hT hYQ α (k := k) (N := N)
  set Sinf := smoothSumP w (k := k) (fun _ _ ↦ True) Q T N α
  set Ssm := smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α
  have hinf := smoothSumInf_eq_diag_add w hk hT α (Q := Q) (N := N)
  rw [sum_offPlus_main_shift w hQ hε hε1 hk0 α hα hNB hB hJ, mainInf_eq, shiftTotal_eq w hQ hε hε1
    hk0 α] at hinf
  have hsm := smoothSumSmall_split w hk hQ hT hε hε1 α (Y := Y) (N := N)
  rw [smallPart_main_eq] at hsm
  set c := ((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1 with hc
  have hcc : conj c = c := conj_mainConst w Q k
  set dg := ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
    ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x
  set sh := 1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t
  set As := ∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
    aSmall Q Y k u v
  set sp := smallPart w Q T N Y k α (shiftF w Q ε k)
  have key : ((Sinf - Ssm : ℝ) : ℂ) = dg - c * (As - (Minf + conj Minf)) + (sh + conj sh) - sp := by
    push_cast
    rw [hinf, hsm, map_add, map_mul, hcc]
    ring
  have h2 : Sinf - Ssm ≤ ‖((Sinf - Ssm : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  rw [key] at h2
  refine h1.trans (h2.trans ?_)
  have e1 := norm_sub_le (dg - c * (As - (Minf + conj Minf)) + (sh + conj sh)) sp
  have e2 := norm_add_le (dg - c * (As - (Minf + conj Minf))) (sh + conj sh)
  have e3 := norm_sub_le dg (c * (As - (Minf + conj Minf)))
  have e4 := norm_add_le sh (conj sh)
  rw [RCLike.norm_conj] at e4
  rw [norm_mul] at e3
  linarith
