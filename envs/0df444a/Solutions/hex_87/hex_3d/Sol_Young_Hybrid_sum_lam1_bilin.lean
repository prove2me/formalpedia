-- Prove2me | solution 1 for Young.Hybrid.sum_lam1_bilin
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:39.191311+00:00
-- url     : https://prove2.me/submissions/e28af049-1660-4417-a868-9790bad013a6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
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
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_0d.hex_7b.Thm_Young_Hybrid_lam1_mul_conj
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_5f.hex_60.Thm_Young_Hybrid_sum_char_mul_conj
import Mathlib

/-!
# Bilinear orthogonality (blueprint, Prop. 5.3, bounding the shifted integral)

Once the `δ`-factor is separated (`DeltaSep`), each piece of the shifted integral `S'_{≤Y}` is a
bilinear form `Σ_{x, y} 1[orth] A_x \bar{B_y} W(log(x₁y₂/(y₁x₂)))` with coefficients `A` and `B`
that depend on one pair each. This file turns such a form back into sums of `|Σ A λ|²`:

* `sum_lam1_bilin`: polarized orthogonality,
  `Σ_{ψ mod m} (Σ A λ_{ψ,t}) \bar{(Σ B λ_{ψ,t})} = φ(m) Σ_{x, y} 1[orth] A_x \bar B_y e^{itL}`.
* `norm_orth_bilin_le`: hence `φ(m) |Σ 1[orth] A \bar B e^{itL}| ≤ ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `integral_w_mul_le`: the weight `w(|t|/T)` lives on `T/4 < |t| < 2T`, which is covered by the
  three dyadic ranges of heights `T/2`, `T` and `2T`.
* `norm_orth_wHat_le`: the `t`-integrated form, `φ(m) |Σ 1[orth] A \bar B W| ≤ B_w Σ_{U} ∫_U G`
  with `G = ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `lam1_twist`: a primitive `χ` absorbed into the coefficients turns `λ_ψ` into `λ_{χψ}`, the
  form summed in `youngSum`.
* `norm_family_le`: summed over the primitive `χ` of modulus `q ∈ moduli R ℓ`, with weights
  `|κ_q| ≤ K`, the bilinear forms are at most `K B_w Σ_{U ∈ {T/2, T, 2T}} ½(Δ-form of A +
  Δ-form of A')` at `(R, ℓ, U, N)`. This is the Cauchy–Schwarz step of Prop. 5.3: no gcd
  parametrisation is needed.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid





























end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Polarized orthogonality**: `Σ_{ψ mod m} (Σ A λ_{ψ,t}) \bar{(Σ B λ_{ψ,t})}` is
`φ(m) Σ_{x, y} 1[orth] A_x \bar B_y e^{itL(x, y)}`. -/
theorem solution {m : ℕ} [NeZero m] (N t : ℝ) (A B : ℕ × ℕ → ℂ) :
    ∑ ψ : DirichletCharacter ℂ m, (∑ x ∈ pairs N, A x * lam1 ψ t x) *
        conj (∑ y ∈ pairs N, B y * lam1 ψ t y) =
      (m.totient : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then
          A x * conj (B y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)
        else 0 := by
  classical
  simp_rw [map_sum, sum_mul_sum, map_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  have e : ∀ ψ : DirichletCharacter ℂ m,
      A x * lam1 ψ t x * (conj (B y) * conj (lam1 ψ t y)) =
        (A x * conj (B y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)) *
          (ψ (x.1 * y.2 : ℕ) * conj (ψ (y.1 * x.2 : ℕ))) := by
    intro ψ
    have := lam1_mul_conj ψ t hx1 hx2 hy1 hy2
    calc A x * lam1 ψ t x * (conj (B y) * conj (lam1 ψ t y))
        = A x * conj (B y) * (lam1 ψ t x * conj (lam1 ψ t y)) := by ring
      _ = _ := by rw [this, logRatio]; ring
  simp_rw [e]
  rw [← mul_sum, sum_char_mul_conj (m := m) (x.1 * y.2) (y.1 * x.2)]
  unfold orthCond
  split_ifs <;> ring
