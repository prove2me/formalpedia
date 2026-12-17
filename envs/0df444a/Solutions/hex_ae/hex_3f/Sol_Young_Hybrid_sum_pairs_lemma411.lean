-- Prove2me | solution 1 for Young.Hybrid.sum_pairs_lemma411
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:09:21.657491+00:00
-- url     : https://prove2.me/submissions/f338fd43-5339-4ce3-9ef1-90e94a4f9551

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_8c.hex_8f.Thm_Young_Hybrid_coprime_outer_R
import Theorems.hex_93.hex_59.Thm_Young_Hybrid_coprime_outer_R_prime
import Theorems.hex_17.hex_b7.Thm_Young_Hybrid_pair_step
import Theorems.hex_b7.hex_cc.Thm_Young_Hybrid_qM_ne_zero
import Theorems.hex_be.hex_30.Thm_Young_Hybrid_qP_ne_zero
import Theorems.hex_66.hex_a4.Thm_Young_Hybrid_qR_ne_zero
import Theorems.hex_35.hex_27.Thm_Young_Hybrid_sum_pairs_split
import Mathlib

/-!
# Lemma 4.11: re-indexing pairs of characters of varying moduli (Theorem 1.5, stage C)

For moduli `q₁, q₂` with outer tuple `o = (q₁⁺, q₁⁻, q₂⁺, q₂⁻, R)` (Definition 4.10, `QSplit`)
we have `qᵢ = aᵢ Xᵢ` with `X₁ = (q₁⁺q₁⁻) R`. A character mod `q₁` splits (CRT) as
`χ₁' ζ₁ ν₁` with `χ₁'` mod `a₁`, `ζ₁` mod `q₁⁺q₁⁻` and `ν₁` mod `R`. The pair `(ν₁, ν₂)` of
characters mod `R` is then decomposed by the conductor `r'` of `ν₁⁻¹ν₂` (`pairAvgD`), and so is the
pair `(θ₁, θ₂)` of characters mod `k`.

`sum_pairs_lemma411` is the resulting identity for an arbitrary kernel `F`.
-/

open Finset DirichletCharacter

namespace Young.Hybrid















end Young.Hybrid



open Finset DirichletCharacter
open Young
open Young.Hybrid

open scoped Classical in
/-- **Lemma 4.11** (re-indexing form), for an arbitrary kernel `F`. -/
theorem solution (k : ℕ) (hk : k ≠ 0) (𝒬 : Finset ℕ) (h0 : 0 ∉ 𝒬)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ) :
    ∑ q₁ ∈ 𝒬, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
      ∑ q₂ ∈ 𝒬, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
        F q₁ χ₁ θ₁ q₂ χ₂ θ₂ =
    ∑ o ∈ (𝒬 ×ˢ 𝒬).image (fun x ↦ outer x.1 x.2),
      ∑ x ∈ (Icc 1 (𝒬.sup id) ×ˢ Icc 1 (𝒬.sup id)).filter (validInner 𝒬 𝒬 o),
        ∑ χ₁' : DirichletCharacter ℂ x.1, ∑ ζ₁ : DirichletCharacter ℂ (o.1 * o.2.1),
          ∑ χ₂' : DirichletCharacter ℂ x.2, ∑ ζ₂ : DirichletCharacter ℂ (o.2.2.1 * o.2.2.2.1),
            ∑ r' ∈ o.2.2.2.2.divisors.attach, pairAvgD o.2.2.2.2 (fun ν₁ ν₂ ↦
              ∑ k' ∈ k.divisors.attach, pairAvgD k (fun θ₁ θ₂ ↦
                F (x.1 * oX₁ o) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
                  (x.2 * oX₂ o) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂) k' k'.2) r' r'.2 := by
  -- bring the moduli outside
  have e1 : ∀ q₁ ∈ 𝒬, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
      ∑ q₂ ∈ 𝒬, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
        F q₁ χ₁ θ₁ q₂ χ₂ θ₂ =
      ∑ q₂ ∈ 𝒬, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ χ₂ : DirichletCharacter ℂ q₂,
        ∑ θ₁ : DirichletCharacter ℂ k, ∑ θ₂ : DirichletCharacter ℂ k, F q₁ χ₁ θ₁ q₂ χ₂ θ₂ := by
    intro q₁ _
    calc _ = ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ q₂ ∈ 𝒬, ∑ θ₁ : DirichletCharacter ℂ k,
          ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k, F q₁ χ₁ θ₁ q₂ χ₂ θ₂ :=
          sum_congr rfl fun χ₁ _ ↦ sum_comm
      _ = ∑ q₂ ∈ 𝒬, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
          ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k, F q₁ χ₁ θ₁ q₂ χ₂ θ₂ :=
          sum_comm
      _ = _ := sum_congr rfl fun q₂ _ ↦ sum_congr rfl fun χ₁ _ ↦ sum_comm
  rw [sum_congr rfl e1, sum_pairs_split 𝒬 𝒬 h0 h0]
  refine sum_congr rfl fun o ho ↦ ?_
  obtain ⟨⟨q₁, q₂⟩, -, rfl⟩ := mem_image.1 ho
  refine sum_congr rfl fun x hx ↦ ?_
  rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hx
  obtain ⟨⟨⟨hx₁, -⟩, ⟨hx₂, -⟩⟩, -, -, hc₁, hc₂, -⟩ := hx
  have hX₁ : Nat.Coprime x.1 (qP q₁ q₂ * qM q₁ q₂ * qR q₁ q₂) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hc₁
  have hX₂ : Nat.Coprime x.2 (qP q₂ q₁ * qM q₂ q₁ * qR q₁ q₂) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hc₂
  exact pair_step k hk (by omega) (by omega) (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _))
    (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _) hX₁
    hX₂ (coprime_outer_R q₁ q₂) (coprime_outer_R_prime q₁ q₂) F
