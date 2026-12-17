-- Prove2me | solution 1 for Young.Hybrid.sum_powerset_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:10:12.789677+00:00
-- url     : https://prove2.me/submissions/eb0b2def-7473-437f-81cb-af0174e01448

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
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_f4.hex_98.Thm_Young_Hybrid_norm_deltaLoc_inv_le
import Theorems.hex_04.hex_09.Thm_Young_Hybrid_pow_card_primeFactors_le
import Theorems.hex_bb.hex_2a.Thm_Young_Hybrid_two_rpow_neg_lt_one
import Mathlib

/-!
# The separated shifted integrand (blueprint, Prop. 5.3)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` carries
`1[(c, kg) = 1] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁)\bar χ(y₂)} δ_{kg}^{(c)}(s)`, `g = x₁x₂y₁y₂`.

* `charPart_delta_eq`: this is `1[(c, k) = 1] Σ_{S} ∏_{p ∈ S} f_p(s) · A^S_x χ \bar{A'^S_y χ}`,
  with `S` running over the subsets of a fixed finite set of primes (`primeBox k N`),
  `A^S_x = 1[S ⊆ P(kx₁x₂)] α_x δ_{kx₁x₂}(s)` (`sepCoeff`) and `A'^S` the same with `\bar δ`.
  The coprimality `(c, g) = 1` is automatic, since otherwise a character value vanishes, and on
  it `δ^{(c)} = δ^{(1)}`.
* `sum_sepCoeff_le`: `Σ_S |∏_S f_p| Σ_x |A^S_x|² ≪ (kN)^{3ε} Σ |α|²` on `Re s ≥ ε`, and the
  same for `A'^S`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid





















theorem norm_sepF_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : ε ≤ s.re) :
    ‖sepF s p‖ ≤ 1 + 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  have := norm_deltaLoc_inv_le hε (c := 1) hp hs
  have h2 := norm_sub_le ((deltaLoc 1 s p)⁻¹) 1
  rw [norm_one] at h2
  unfold sepF
  linarith





end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- `Σ_{S ⊆ box} 1[S ⊆ P] |∏_S f_p| ≪ a^ε` for `P = P(a)`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (box : Finset ℕ) (a : ℕ), a ≠ 0 → a.primeFactors ⊆ box → ∀ s : ℂ,
      ε ≤ s.re →
      ∑ S ∈ box.powerset, (if S ⊆ a.primeFactors then ‖∏ p ∈ S, sepF s p‖ else 0) ≤
        K * (a : ℝ) ^ ε := by
  set B := 2 + 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹
  have h1 := two_rpow_neg_lt_one hε
  have hB : 1 ≤ B := by
    have : 0 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := inv_nonneg.2 (by linarith)
    linarith
  obtain ⟨K, hK, hKb⟩ := pow_card_primeFactors_le hB hε
  refine ⟨K, hK, fun box a ha hbox s hs ↦ ?_⟩
  rw [← sum_filter]
  have hfil : box.powerset.filter (fun S ↦ S ⊆ a.primeFactors) = a.primeFactors.powerset := by
    ext S
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hbox, h⟩⟩
  rw [hfil]
  calc ∑ S ∈ a.primeFactors.powerset, ‖∏ p ∈ S, sepF s p‖
      = ∑ S ∈ a.primeFactors.powerset, ∏ p ∈ S, ‖sepF s p‖ :=
        sum_congr rfl fun S _ ↦ norm_prod _ _
    _ = ∏ p ∈ a.primeFactors, (1 + ‖sepF s p‖) := (prod_one_add _).symm
    _ ≤ ∏ p ∈ a.primeFactors, B := by
        refine prod_le_prod (fun _ _ ↦ by positivity) fun p hp ↦ ?_
        have := norm_sepF_le hε (Nat.prime_of_mem_primeFactors hp) hs
        linarith
    _ = B ^ a.primeFactors.card := prod_const B
    _ ≤ K * (a : ℝ) ^ ε := hKb a ha
