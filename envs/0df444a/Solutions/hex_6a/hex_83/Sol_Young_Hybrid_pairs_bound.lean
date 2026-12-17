-- Prove2me | solution 1 for Young.Hybrid.pairs_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:14:15.285822+00:00
-- url     : https://prove2.me/submissions/dd77f8c9-4a52-4b69-a367-6341cf4194a5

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
import Definitions.hex_76.hex_73.Def_Young_Hybrid_Glue411
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_13.hex_74.Thm_Young_Hybrid_cfgN1_nonneg
import Theorems.hex_44.hex_28.Thm_Young_Hybrid_cfgN2_nonneg
import Theorems.hex_b3.hex_ff.Thm_Young_Hybrid_config_bound
import Theorems.hex_db.hex_83.Thm_Young_Hybrid_pull2
import Theorems.hex_66.hex_a4.Thm_Young_Hybrid_qR_ne_zero
import Theorems.hex_ae.hex_3f.Thm_Young_Hybrid_sum_pairs_lemma411
import Mathlib

/-!
# One outer tuple of Lemma 4.11 (Theorem 1.5, stage E2)

After `sum_pairs_lemma411`, an outer tuple contributes
`Σ_x Σ_{χ₁', ζ₁, χ₂', ζ₂} Σ_{r'} pairAvg_R(ν ↦ Σ_{k'} pairAvg_k(θ ↦ F))`.
`config_bound`: if every twisted bilinear form of the configuration `(r', k', γ, γ_k)` is bounded by
`B(r', k')` times the side norms, the contribution of the outer tuple is at most
`Σ_{r', k'} τ(r') τ(k') B(r', k') (Σ_{ν, θ} N₁)^{1/2} (Σ_{ν, θ} N₂)^{1/2}`.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

section linear

variable {R : ℕ} [NeZero R]

theorem pairAvg_add (H H' : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ}
    (hr : r' ∣ R) :
    pairAvg (fun ν₁ ν₂ ↦ H ν₁ ν₂ + H' ν₁ ν₂) r' hr = pairAvg H r' hr + pairAvg H' r' hr := by
  unfold pairAvg
  simp only [mul_add, sum_add_distrib]

theorem pairAvg_zero {r' : ℕ} (hr : r' ∣ R) :
    pairAvg (fun _ _ : DirichletCharacter ℂ R ↦ (0 : ℂ)) r' hr = 0 := by
  unfold pairAvg; simp



theorem pairAvg_sum {α : Type*} (s : Finset α)
    (H : α → DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ} (hr : r' ∣ R) :
    pairAvg (fun ν₁ ν₂ ↦ ∑ i ∈ s, H i ν₁ ν₂) r' hr = ∑ i ∈ s, pairAvg (H i) r' hr := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pairAvg_zero hr
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [pairAvg_add, ih]

theorem pairAvgD_sum {α : Type*} (s : Finset α)
    (H : α → DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) (r' : ℕ)
    (hr : r' ∈ R.divisors) :
    pairAvgD R (fun ν₁ ν₂ ↦ ∑ i ∈ s, H i ν₁ ν₂) r' hr = ∑ i ∈ s, pairAvgD R (H i) r' hr := by
  unfold pairAvgD
  exact pairAvg_sum s H _







end linear



section pairs

variable {k : ℕ}



















end pairs

end Young.Hybrid



open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {k : ℕ}

open scoped Classical in
/-- **All pairs, by outer tuples.** -/
theorem solution (hk : k ≠ 0) (Qs : Finset ℕ) (h0 : 0 ∉ Qs)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
    (Bc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2), CfgBound Qs o F nrm (Bc o)) :
    ‖∑ q₁ ∈ Qs, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
      ∑ q₂ ∈ Qs, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
        F q₁ χ₁ θ₁ q₂ χ₂ θ₂‖ ≤
      ∑ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2), ∑ r' ∈ o.2.2.2.2.divisors,
        ∑ k' ∈ k.divisors, (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc o r' k' *
          Real.sqrt (∑ ν, ∑ θ, cfgN₁ Qs o nrm ν θ) * Real.sqrt (∑ ν, ∑ θ, cfgN₂ Qs o nrm ν θ) := by
  haveI : NeZero k := ⟨hk⟩
  rw [sum_pairs_lemma411 k hk Qs h0 F]
  refine (norm_sum_le _ _).trans (sum_le_sum fun o ho ↦ ?_)
  obtain ⟨⟨q₁, q₂⟩, hq, rfl⟩ := mem_image.1 ho
  haveI : NeZero (outer q₁ q₂).2.2.2.2 := ⟨qR_ne_zero q₁ q₂⟩
  -- move the inner sums inside the averages
  have e : (∑ x ∈ (Icc 1 (Qs.sup id) ×ˢ Icc 1 (Qs.sup id)).filter (validInner Qs Qs (outer q₁ q₂)),
      ∑ χ₁' : DirichletCharacter ℂ x.1,
        ∑ ζ₁ : DirichletCharacter ℂ ((outer q₁ q₂).1 * (outer q₁ q₂).2.1),
          ∑ χ₂' : DirichletCharacter ℂ x.2,
            ∑ ζ₂ : DirichletCharacter ℂ ((outer q₁ q₂).2.2.1 * (outer q₁ q₂).2.2.2.1),
              ∑ r' ∈ (outer q₁ q₂).2.2.2.2.divisors.attach,
                pairAvgD (outer q₁ q₂).2.2.2.2 (fun ν₁ ν₂ ↦
                  ∑ k' ∈ k.divisors.attach, pairAvgD k (fun θ₁ θ₂ ↦
                    F (x.1 * oX₁ (outer q₁ q₂)) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
                      (x.2 * oX₂ (outer q₁ q₂)) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂) k' k'.2)
                  r' r'.2) =
      ∑ r' ∈ (outer q₁ q₂).2.2.2.2.divisors.attach, pairAvgD (outer q₁ q₂).2.2.2.2
        (fun ν₁ ν₂ ↦ ∑ k' ∈ k.divisors.attach, pairAvgD k
          (fun θ₁ θ₂ ↦ cfgH Qs (outer q₁ q₂) F ν₁ θ₁ ν₂ θ₂) k' k'.2) r' r'.2 := by
    unfold cfgH validSet
    simp only [pairAvgD_sum]
    refine (sum_congr rfl fun x _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
      sum_congr rfl fun c _ ↦ pull2 _ _ _ _).trans ?_
    refine (sum_congr rfl fun x _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
      pull2 _ _ _ _).trans ?_
    refine (sum_congr rfl fun x _ ↦ sum_congr rfl fun a _ ↦ pull2 _ _ _ _).trans ?_
    refine (sum_congr rfl fun x _ ↦ pull2 _ _ _ _).trans ?_
    exact pull2 _ _ _ _
  rw [e]
  have hB' := hB _ ho
  refine (config_bound (cfgH Qs (outer q₁ q₂) F) (cfgN₁ Qs (outer q₁ q₂) nrm)
    (cfgN₂ Qs (outer q₁ q₂) nrm) (cfgN1_nonneg _ _ _) (cfgN2_nonneg _ _ _) (Bc (outer q₁ q₂))
    (fun r' hr k' hk ↦ (hB' r' hr k' hk).1) fun r' hr k' hk ↦ (hB' r' hr k' hk).2).trans ?_
  exact le_rfl
