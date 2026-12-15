-- Prove2me | solution 1 for Young.Hybrid.youngBound_of_mul_prime_Q
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:50:17.935517+00:00
-- url     : https://prove2.me/submissions/6262617a-2357-4123-9908-0cf605d7aa1c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_a4.hex_fb.Thm_Young_Hybrid_betaNormSq_nonneg
import Theorems.hex_1d.hex_d1.Thm_Young_Hybrid_card_primitive_prime_ge
import Theorems.hex_26.hex_37.Thm_Young_Hybrid_continuous_lamK
import Theorems.hex_59.hex_65.Thm_Young_Hybrid_dualBound_of_genBound
import Theorems.hex_62.hex_eb.Thm_Young_Hybrid_exists_youngBound
import Theorems.hex_53.hex_e7.Thm_Young_Hybrid_genBound_of_dualBound
import Theorems.hex_e9.hex_d5.Thm_Young_Hybrid_sum_not_dvd_le
import Theorems.hex_46.hex_b9.Thm_Young_Hybrid_sum_sum_filter_dvd_le
import Theorems.hex_cf.hex_0a.Thm_Young_Hybrid_sum_sum_pairs_dvd_le
import Theorems.hex_b7.hex_92.Thm_Young_Hybrid_youngBound_iff
import Theorems.hex_3f.hex_e1.Thm_Young_Hybrid_youngBound_youngNorm
import Theorems.hex_58.hex_56.Thm_Young_Hybrid_youngNorm_le_of_self
import Theorems.hex_a0.hex_0f.Thm_Young_Hybrid_youngNorm_nonneg
import Mathlib

/-!
# Monotonicity of `Δ` in `Q` (Young's Lemma 2.2)

If `Ps` is a set of primes `p ≥ P > 2`, none dividing `k`, with
`|Ps| log P ≥ 2 (log N + 2 log Q)`, and `Δ(Qp, k, T, N) ≤ D` for every `p ∈ Ps`, then
`Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime_Q`).

The proof is Young's, in the dual form: average over `p ∈ Ps`; the pairs with `p ∣ ab` and the
moduli with `p ∣ q` are rare and cost at most `Δ(Q, k, T, N)/2`; for the rest, fix one primitive
`ψ` mod `p`.  Multiplying by `ψ(a) \bar ψ(b)` (of modulus `1` when `p ∤ ab`) turns `λ_{χθ}` into
`λ_{(χψ)θ}`, and `(q, χ) ↦ (qp, χψ)` maps the family at level `Q` injectively into the family at
level `Qp` (`isPrimitive_prodChar`, `prodChar_injective_left`).  Unlike Young, we need only one
`ψ` for each `p`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {k : ℕ} {Θ : ThetaSel}

/-! ### Generalities on the family -/













/-! ### Twisting by `ψ` mod `p` -/















/-! ### The argument -/





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ} {Θ : ThetaSel}

/-- **Young's Lemma 2.2** (monotonicity in `Q`), in the form used by the bootstrap. -/
theorem solution {Q T N P D : ℝ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (hP : 2 < P) (Ps : Finset ℕ) (hne : Ps.Nonempty) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpk : ∀ p ∈ Ps, ¬ p ∣ k) (hpP : ∀ p ∈ Ps, P ≤ p)
    (hcard : 2 * (Real.log N + 2 * Real.log Q) ≤ Ps.card * Real.log P) (hD : 0 ≤ D)
    (hb : ∀ p ∈ Ps, YoungBound Θ (Q * p) k T N D) : YoungBound Θ Q k T N (4 * D) := by
  have h0 := exists_youngBound (Θ := Θ) hQ hk hT hN
  set Δ₀ := youngNorm Θ Q k T N with hΔ₀
  have hΔ0 : 0 ≤ Δ₀ := youngNorm_nonneg h0
  have hΔ := youngBound_youngNorm h0
  have hP1 : 1 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos hP1
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hc : (1 : ℝ) ≤ Ps.card := by exact_mod_cast hne.card_pos
  have hψ : ∀ p ∈ Ps, ∃ ψ : DirichletCharacter ℂ p, ψ.IsPrimitive := by
    intro p hp
    classical
    have h3 : (3 : ℝ) ≤ p := by
      have : (2 : ℝ) < p := by linarith [hpP p hp]
      have : 2 < p := by exact_mod_cast this
      exact_mod_cast this
    have := card_primitive_prime_ge (hprime p hp)
    have hpos : (0 : ℝ) < ((univ : Finset (DirichletCharacter ℂ p)).filter
        (·.IsPrimitive)).card := by linarith
    obtain ⟨ψ, hψ⟩ := card_pos.1 (by exact_mod_cast hpos)
    exact ⟨ψ, (mem_filter.1 hψ).2⟩
  have hdual0 : DualBound (moduli Q k) k T N (lamK Θ k) Δ₀ :=
    dualBound_of_genBound (continuous_lamK Θ k) hΔ0 (youngBound_iff.1 hΔ)
  have key : YoungBound Θ Q k T N (Δ₀ / 2 + 2 * D) := by
    refine youngBound_iff.2 (genBound_of_dualBound (continuous_lamK Θ k) (by positivity) ?_)
    intro β hβ
    set B := dualVec (moduli Q k) k T (lamK Θ k) β
    set A := betaNormSq (moduli Q k) k T β
    have hA0 : 0 ≤ A := betaNormSq_nonneg _ _ _
    set T0 := ∑ x ∈ pairs N, ‖B x‖ ^ 2
    have hT0 : T0 ≤ Δ₀ * A := hdual0 β hβ
    have hper : ∀ p ∈ Ps, ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), ‖B x‖ ^ 2 ≤
        2 * D * A + 2 * Δ₀ * betaNormSq ((moduli Q k).filter (fun q ↦ p ∣ q)) k T β := by
      intro p hp
      obtain ⟨ψ, hψp⟩ := hψ p hp
      exact sum_not_dvd_le (hprime p hp) (hpk p hp) hψp hD hΔ0 (hb p hp) hΔ β hβ
    have hsplit : (Ps.card : ℝ) * T0 = ∑ p ∈ Ps,
        (∑ x ∈ (pairs N).filter (fun x ↦ p ∣ x.1 * x.2), ‖B x‖ ^ 2 +
          ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), ‖B x‖ ^ 2) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p _ ↦ (sum_filter_add_sum_filter_not _ _ _).symm
    have hA1 := sum_sum_pairs_dvd_le hP1 Ps hprime hpP (fun x ↦ ‖B x‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (N := N)
    have hA2 : ∑ p ∈ Ps, betaNormSq ((moduli Q k).filter (fun q ↦ p ∣ q)) k T β ≤
        Real.log Q / Real.log P * A :=
      sum_sum_filter_dvd_le hP1 Ps hprime hpP _ fun q ↦
        sum_nonneg fun χ _ ↦ sum_nonneg fun θ _ ↦ setIntegral_nonneg_of_ae_restrict
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hB := sum_le_sum hper
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hB
    rw [sum_add_distrib] at hsplit
    have hmain : (Ps.card : ℝ) * T0 ≤ Real.log N / Real.log P * T0 +
        (Ps.card * (2 * D * A) + 2 * Δ₀ * (Real.log Q / Real.log P * A)) := by
      have := mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ 2 * Δ₀)
      linarith
    have h3 : (Ps.card * Real.log P) * T0 ≤
        Real.log N * T0 + (Ps.card * Real.log P) * (2 * D * A) +
          2 * Real.log Q * (Δ₀ * A) := by
      have e1 : Real.log N / Real.log P * T0 * Real.log P = Real.log N * T0 := by field_simp
      have e2 : Δ₀ * (Real.log Q / Real.log P * A) * Real.log P = Real.log Q * (Δ₀ * A) := by
        field_simp
      have := mul_le_mul_of_nonneg_right hmain hlogP.le
      nlinarith
    have hcL : 0 < Ps.card * Real.log P := by positivity
    have h4 : Real.log N * T0 ≤ Real.log N * (Δ₀ * A) := mul_le_mul_of_nonneg_left hT0 hlogN
    have h5 : (Real.log N + 2 * Real.log Q) * (Δ₀ * A) ≤
        (Ps.card * Real.log P) * (Δ₀ / 2 * A) := by
      have : 0 ≤ Δ₀ * A := mul_nonneg hΔ0 hA0
      nlinarith
    have h6 : (Ps.card * Real.log P) * T0 ≤ (Ps.card * Real.log P) * ((Δ₀ / 2 + 2 * D) * A) := by
      nlinarith
    exact le_of_mul_le_mul_left h6 hcL
  have := youngNorm_le_of_self h0 (by positivity : 0 ≤ 2 * D) key
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at this
