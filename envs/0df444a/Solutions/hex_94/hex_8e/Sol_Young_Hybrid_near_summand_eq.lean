-- Prove2me | solution 1 for Young.Hybrid.near_summand_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:16:00.742775+00:00
-- url     : https://prove2.me/submissions/aeac1f7e-22f1-46fa-a997-f02a77ef39f9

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
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_22.hex_b4.Thm_Young_Hybrid_charPart_delta_eq
import Theorems.hex_ff.hex_50.Thm_Young_Hybrid_charPart_eq_cross
import Theorems.hex_cf.hex_55.Thm_Young_Hybrid_indC_eq_orth
import Theorems.hex_14.hex_d1.Thm_Young_Hybrid_kernel_eq_fSep
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Mathlib

/-!
# The near pieces of `H_∞` in kernel form (blueprint, Prop. 5.5 Step 8)

Fix `d, j, r₀` (with `r₀` `kg`-smooth), the character `x = (c, χ)` and the `m₂`-range
`ω₀(2m₂/2^i)`. The `(u, v)`-summand of `H_∞` is then
`Σ_S ∏_S f_p(s) · κ(c) · 1[orth] A^S_uχ \bar{A'^S_vχ} ŵ_T(L) fSep(ptSep(M, V, m₁, m₂))` with
`M = 2^i/2`, `V = 2^j/2` and the `c`-weight
`κ(c) = 1[(c, kg) = 1, r₀c ≤ 4·2^j/(kQ)] φ(c)⁻¹ (Qk/2) (2/(kr₀cQ))^{s−1} ν_c(s) V^{s−1}`
(`near_summand_eq`).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

















end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The near summand in kernel form.** -/
theorem solution (w : YWeight) {Q T ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) {k g d r₀ : ℕ}
    (hk : k ≠ 0) (hg : g ≠ 0) (hr₀ : 0 < r₀) (hsm : ∀ p, p.Prime → p ∣ r₀ → p ∣ k * g)
    (A : ℕ × ℕ → ℂ) {N : ℝ} {u v : ℕ × ℕ} (hu : u ∈ pairs N) (hv : v ∈ pairs N)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) (i j : ℕ) (t : ℝ) :
    A u * conj (A v) *
        ((if v.1 * u.2 < u.1 * v.2 then
            wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
          (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
              Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) ∧
              ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
            indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀) *
              (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
              (omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) : ℂ) *
              ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
              lineInf (2 * (((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1
                (k * g * ((u.1 * v.2) * (v.1 * u.2))) t
          else 0)) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) =
      ∑ S ∈ (primeBox (k * g) N).powerset, (∏ p ∈ S, sepF (ε + t * I) p) *
        (kappaInf Q ε k g r₀ j t x.1 *
          (if orthCond (d * k * r₀) u v then
            twist (sepCoeff A (k * g) S (ε + t * I)) x u *
              conj (twist (sepCoeff' A (k * g) S (ε + t * I)) x v) * wHat w T (logRatio u v) *
              fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) (ε + t * I)
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)) := by
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  set s : ℂ := (ε : ℂ) + t * I with hsdef
  have hs : 0 < s.re := by simpa [hsdef] using hε
  have hkg : k * g ≠ 0 := mul_ne_zero hk hg
  have hm₁ : 0 < u.1 * v.2 := Nat.mul_pos hu1 hv2
  have hm₂ : 0 < v.1 * u.2 := Nat.mul_pos hv1 hu2
  have hprod : k * g * ((u.1 * v.2) * (v.1 * u.2)) = k * g * (u.1 * u.2 * v.1 * v.2) := by ring
  have hδ := charPart_delta_eq A hkg hu hv x hs
  have hker := kernel_eq_fSep s hm₁ hm₂ i j
  rw [hprod]
  unfold kappaInf
  by_cases hc : Nat.Coprime x.1 (k * g) ∧ ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)
  swap
  · -- both sides vanish
    rw [if_neg hc]
    have h0 : ¬ ((∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
        Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)) := fun h ↦
      hc ⟨Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) h.2.1, h.2.2⟩
    rw [if_neg h0]
    simp
  rw [if_pos hc]
  set m₁ : ℕ := u.1 * v.2 with hm₁def
  set m₂ : ℕ := v.1 * u.2 with hm₂def
  set D : ℕ := m₁ - m₂ with hDdef
  set δ := deltaFac x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) s with hδdef
  set Ωi : ℂ := (omega0 (2 * (m₂ : ℝ) / 2 ^ i) : ℂ) with hΩi
  set Ωj : ℂ := (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) with hΩj
  set φQ : ℂ := (x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ) with hφQ
  set ν := nuFac x.1 (ε + t * I) with hν
  set P2 : ℂ := (((2 / (k * r₀ * x.1 * Q) : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1)) with hP2
  set VV : ℂ := ((((2 : ℝ) ^ j / 2 : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1)) with hVV
  set fS := fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) (ε + t * I)
    (ptSep (2 ^ i / 2) (2 ^ j / 2) (m₁ : ℕ) (m₂ : ℕ)) with hfS
  set XX : ℂ := ((2 * ((D : ℝ) / (k * r₀ * x.1 * Q)) : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1) with hXX
  set Wh : ℂ := if m₂ < m₁ then wHat w T (Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)) else 0 with hWh
  -- factor out the character part
  have e1 : A u * conj (A v) *
      (Wh * (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
          Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) ∧
          ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
        indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) * Ωj * φQ *
          lineInf (2 * ((D : ℝ) / (k * r₀ * x.1 * Q))) ε x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) t
        else 0)) * Ωi =
      (if Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) then charPart A x u v * δ else 0) *
        (indC m₁ m₂ (d * k * r₀) * Wh * Ωj * φQ * XX * ν * Ωi) := by
    by_cases hcop : Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2))
    · rw [if_pos ⟨hsm, hcop, hc.2⟩, if_pos hcop]
      unfold lineInf
      rw [← charPart_eq_cross]
      simp only [hm₁def, hm₂def, hXX, hν, hδdef, hsdef]
      ring
    · rw [if_neg (fun h ↦ hcop h.2.1), if_neg hcop]
      ring
  rw [e1, hδ, if_pos hc.1, sum_mul]
  refine sum_congr rfl fun S _ ↦ ?_
  have hV : (0 : ℝ) < 2 ^ j / 2 := by positivity
  have hVV0 : VV ≠ 0 := by
    rw [hVV]
    exact Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast hV.ne'))
  by_cases hm : m₂ < m₁
  · have hD0 : (0 : ℝ) < D := by
      rw [hDdef, Nat.cast_pos]; omega
    have hsplit : XX = ((D : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1) * P2 := by
      rw [hXX, hP2, ← Complex.mul_cpow_ofReal_nonneg hD0.le (by positivity)]
      congr 1
      push_cast
      ring
    have hk' := hker
    rw [if_pos hm] at hk'
    rw [hWh, if_pos hm, hsplit]
    have hW : wHat w T (Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)) = wHat w T (logRatio u v) := rfl
    rw [hW, indC_eq_orth]
    split_ifs
    · simp only [hΩi, hΩj, hVV, hfS, hφQ, hP2, hν] at hk' ⊢
      linear_combination (∏ p ∈ S, sepF (↑ε + ↑t * I) p) *
        (twist (sepCoeff A (k * g) S (↑ε + ↑t * I)) x u *
          conj (twist (sepCoeff' A (k * g) S (↑ε + ↑t * I)) x v)) * wHat w T (logRatio u v) *
        ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
        (((2 / (k * r₀ * x.1 * Q) : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1)) *
        nuFac x.1 (ε + t * I) * hk'
    · ring
  · have hk' := hker
    rw [if_neg hm, mul_zero] at hk'
    have hf0 : fS = 0 := by
      rcases mul_eq_zero.1 hk'.symm with h | h
      · exact absurd h hVV0
      · exact h
    rw [hWh, if_neg hm, hf0]
    split_ifs <;> ring
