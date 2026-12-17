-- Prove2me | solution 1 for Young.Hybrid.tsum_dual_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:22:33.847904+00:00
-- url     : https://prove2.me/submissions/333a95e3-9585-4953-bdd2-71afedb4f523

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
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_09.hex_f7.Thm_Young_Hybrid_mellin_shift_zCont
import Mathlib

/-!
# Primitive reduction of the `r`-sum in `O₊` (blueprint, Prop. 5.5, Steps 6–7)

For one pair `m₁ > m₂` (with `D = m₁ − m₂`) the detected `r`-sum of `O₊` is
`∑_r φ(dkr)⁻¹ ∑_{χ mod dkr} χ(m₁) \bar χ(m₂) W(r)`, `W(r) = w(D/(krQ)) (D/kr) k`.

Write `K = kg`, `r = r₀ r₁` with `r₀ = r_K` `K`-smooth and `(r₁, K) = 1`. Then
* the character sum factors as `1[dkr₀] · 1[r₁]` (`charSum_split`), where
  `1[ℓ] = 1[(m₂, ℓ) = 1, m₁ ≡ m₂ (ℓ)]` (`indC`);
* `1[r₁]` is detected by the primitive characters `χ*` of conductor `c ∣ r₁` (`indC_eq_prim`);
* for fixed `r₀` and `χ*`, the sum over `r₁ = cs` is the `Z_{c, KM}` series with the dual
  weight, `M = m₁m₂` (`sum_r_eq_tsum`).

The result is `sum_r_prim_eq`.
-/

open Finset ArithmeticFunction
open scoped ComplexConjugate

namespace Young.Hybrid





theorem totient_ne_zero_complex {n : ℕ} (hn : n ≠ 0) : (n.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'



















end Young.Hybrid



open Finset ArithmeticFunction
open scoped ComplexConjugate
open Young
open Young.Hybrid

open Complex in
/-- **The Mellin shift for the `r₁`-series** (Lemma 5.1 with the dual weight). With `X = 2a`,
`(Qk/(4a))/φ(c) ∑_s zCoef_{c,d}(s) w^♯(s/X)` is
`φ(c)⁻¹ (Qk/2) [w̃^♯(1) P(1) ν_c(1) δ_d(1) + (1/2π) ∫ w̃^♯(ε+iy) X^{ε+iy-1} Z_{c,d}(ε+iy) dy]`.
The residue term does not depend on `a`, so it does not see `D`. -/
theorem solution (w : YWeight) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1) {c d : ℕ}
    (hc : c ≠ 0) (hd : d ≠ 0) (Q k : ℝ) :
    ((Q * k / (4 * a) : ℝ) : ℂ) / (c.totient : ℂ) *
        ∑' s : ℕ, zCoef c d s * (wDual w).w (s / (2 * a)) =
      (c.totient : ℂ)⁻¹ * (((Q * k / 2 : ℝ) : ℂ) *
        (mellinW (wDual w) 1 * (eProd 1 * nuFac c 1 * deltaFac c d 1) +
          1 / (2 * Real.pi) * ∫ y : ℝ, mellinW (wDual w) (ε + y * I) *
            ((2 * a : ℝ) : ℂ) ^ (ε + y * I - 1) * zCont c d (ε + y * I))) := by
  have hX : (0 : ℝ) < 2 * a := by positivity
  rw [(mellin_shift_zCont (wDual w) hX hε hε1 hc hd).tsum_eq]
  have hX0 : ((2 * a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hpt : ∀ y : ℝ, mellinW (wDual w) (ε + y * I) * ((2 * a : ℝ) : ℂ) ^ (ε + y * I - 1) *
      zCont c d (ε + y * I) = ((2 * a : ℝ) : ℂ)⁻¹ * (mellinW (wDual w) (ε + y * I) *
        ((2 * a : ℝ) : ℂ) ^ (ε + y * I) * zCont c d (ε + y * I)) := fun y ↦ by
    rw [Complex.cpow_sub _ _ hX0, Complex.cpow_one]
    field_simp
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hφ := totient_ne_zero_complex hc
  generalize (∫ y : ℝ, mellinW (wDual w) (ε + y * I) * ((2 * a : ℝ) : ℂ) ^ (ε + y * I) *
    zCont c d (ε + y * I)) = J
  push_cast
  field_simp
  ring
