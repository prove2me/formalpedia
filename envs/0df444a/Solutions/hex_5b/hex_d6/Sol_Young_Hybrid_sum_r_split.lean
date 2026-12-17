-- Prove2me | solution 1 for Young.Hybrid.sum_r_split
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:27:17.408953+00:00
-- url     : https://prove2.me/submissions/8657162f-ef30-4e77-881c-696857ca5b32

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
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
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_1c.hex_ba.Thm_Young_Hybrid_omega0_eq_zero
import Theorems.hex_3f.hex_3f.Thm_Young_Hybrid_sum_omega0_eq_one
import Theorems.hex_13.hex_79.Thm_Young_Hybrid_sum_r_prim_eq
import Theorems.hex_b5.hex_b8.Thm_Young_Hybrid_tsum_dual_eq
import Theorems.hex_f9.hex_48.Thm_Young_Hybrid_w_eq_zero_of_notMem
import Mathlib

/-!
# The `r`-sum of `O₊`: dyadic split, conductor restriction and Mellin shift (Prop. 5.5, Steps 5–8)

For one pair `m₁ > m₂`, `D = m₁ − m₂ ≤ 2^J`, insert `1 = ∑_j ω₀(D/V_j)` with `V_j = 2^j/2`.
In the piece `j` only `D < 2V_j` occurs, so the `s`-series vanishes unless
`r₀ c ≤ 8V_j/(kQ)` (`tsum_dual_eq_zero`). With this restriction made *before* the analysis, the
Mellin shift (`tsum_dual_eq`) turns each piece into a residue term, which does not see `D`, and a
line integral on `Re s = ε` carrying `(2D/(k r₀ c Q))^{s−1}` (`sum_r_split`).
-/

open Finset ArithmeticFunction Complex
open scoped ComplexConjugate

namespace Young.Hybrid

/-- If `4a < 1`, the `s`-series with the dual weight at `X = 2a` vanishes. -/
theorem tsum_dual_eq_zero (w : YWeight) {a : ℝ} (ha : 0 < a) (h4a : 4 * a < 1) (c d : ℕ) :
    ∑' s : ℕ, zCoef c d s * ((wDual w).w (s / (2 * a)) : ℂ) = 0 := by
  have h0 : ∀ s : ℕ, zCoef c d s * ((wDual w).w (s / (2 * a)) : ℂ) = 0 := fun s ↦ by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have : (s : ℝ) / (2 * a) ∉ Set.Ioo (1 / 4 : ℝ) 2 := fun h ↦ by
        have h2 := h.2
        rw [div_lt_iff₀ (by positivity)] at h2
        linarith
      rw [w_eq_zero_of_notMem (wDual w) this]; simp
  simp [h0]



end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The `r`-sum of `O₊` for one pair, split and shifted.** For `m₂ < m₁`, `D = m₁ − m₂ ≤ 2^J`,
`d ∣ g`, `K = kg`, `M = m₁m₂`, `B ≥ 4D/(kQ)`, and `a = D/(k r₀ c Q)`:
`∑_{r ≤ B} φ(dkr)⁻¹ ∑_χ χ(m₁)\bar χ(m₂) W(r) = ∑_{j ≤ J+1} ∑_{r₀} ∑_{χ*}
  1[r₀ K-smooth, (c, KM) = 1, r₀c ≤ 4·2^j/(kQ)] 1[dkr₀] χ*(m₁)\bar χ*(m₂) ω₀(2D/2^j)
  φ(c)⁻¹ (Qk/2) [w̃^♯(1) P(1) ν_c(1) δ_{KM}(1) + (1/2π) ∫ w̃^♯(ε+iy) (2a)^{ε+iy−1} Z_{c,KM}(ε+iy) dy]`. -/
theorem solution (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {d k g B m₁ m₂ J : ℕ} (hd : d ∣ g) (hg : g ≠ 0) (hk : k ≠ 0) (hm : m₂ < m₁) (hm₂ : 0 < m₂)
    (hB : 4 * ((m₁ - m₂ : ℕ) : ℝ) / (k * Q) ≤ B) (hJ : ((m₁ - m₂ : ℕ) : ℝ) ≤ 2 ^ J) :
    ∑ r ∈ Icc 1 B, ((d * k * r).totient : ℂ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂)) *
        wInf w Q ((m₁ - m₂ : ℕ) : ℝ) k r =
      ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
        if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) ∧
            ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
          indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
            (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) *
            ((x.1.totient : ℂ)⁻¹ * (((Q * k / 2 : ℝ) : ℂ) *
              (mellinW (wDual w) 1 * (eProd 1 * nuFac x.1 1 * deltaFac x.1 (k * g * (m₁ * m₂)) 1) +
                1 / (2 * Real.pi) * ∫ y : ℝ, mellinW (wDual w) (ε + y * I) *
                  ((2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q)) : ℝ) : ℂ) ^ (ε + y * I - 1) *
                  zCont x.1 (k * g * (m₁ * m₂)) (ε + y * I))))
        else 0 := by
  set D : ℝ := ((m₁ - m₂ : ℕ) : ℝ) with hDdef
  have hD1 : (1 : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast (by omega : 1 ≤ m₁ - m₂)
  have hD : 0 < D := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hM0 : k * g * (m₁ * m₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hk hg) (mul_ne_zero (by omega) (by omega))
  -- insert the partition of unity
  have hpart : ∑ j ∈ range (J + 2), (omega0 (2 * D / 2 ^ j) : ℂ) = 1 := by
    exact_mod_cast sum_omega0_eq_one (by linarith) hJ
  conv_lhs => rw [← mul_one (∑ r ∈ Icc 1 B, _), ← hpart]
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_r_prim_eq w hQ hd hg hk hm hB, sum_mul]
  refine sum_congr rfl fun r₀ hr₀ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  have hr₀0 : r₀ ≠ 0 := by have := (mem_Icc.1 hr₀).1; omega
  have hx0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
  have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast Nat.pos_of_ne_zero hr₀0
  have hc' : (0 : ℝ) < x.1 := by exact_mod_cast Nat.pos_of_ne_zero hx0
  have ha : 0 < D / (k * r₀ * x.1 * Q) := by positivity
  by_cases h1 : (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂))
  · rw [if_pos h1]
    by_cases h2 : ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, tsum_dual_eq w ha hε hε1 hx0 hM0 Q k]
      generalize (∫ y : ℝ, mellinW (wDual w) (ε + y * I) *
        ((2 * (D / (k * r₀ * x.1 * Q)) : ℝ) : ℂ) ^ (ε + y * I - 1) *
          zCont x.1 (k * g * (m₁ * m₂)) (ε + y * I)) = Jt
      ring
    · rw [if_neg (fun h ↦ h2 h.2.2)]
      by_cases hω : omega0 (2 * D / 2 ^ j) = 0
      · rw [hω]; push_cast; ring
      · have hlt : 2 * D / 2 ^ j < 2 := by
          by_contra h; exact hω (omega0_eq_zero fun h' ↦ h h'.2)
        rw [div_lt_iff₀ (by positivity)] at hlt
        have h4a : 4 * (D / (k * r₀ * x.1 * Q)) < 1 := by
          push Not at h2
          push_cast at h2
          rw [div_lt_iff₀ (by positivity)] at h2
          rw [mul_div_assoc', div_lt_one (by positivity)]
          nlinarith
        rw [tsum_dual_eq_zero w ha h4a]
        ring
  · rw [if_neg h1, if_neg (fun h ↦ h1 ⟨h.1, h.2.1⟩), zero_mul]
