-- Prove2me | solution 1 for Young.Hybrid.config_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:58:43.872692+00:00
-- url     : https://prove2.me/submissions/69cde999-755b-4718-9384-4e337ac4df6b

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
import Theorems.hex_a6.hex_25.Thm_Young_Hybrid_norm_pairAvgX_le
import Theorems.hex_7b.hex_86.Thm_Young_Hybrid_pairAvgX_congr
import Theorems.hex_8c.hex_0f.Thm_Young_Hybrid_pairAvg_eq_X
import Theorems.hex_f5.hex_7c.Thm_Young_Hybrid_sum_norm_cPrim_le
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



theorem pairAvgX_sum {r' : ℕ} [NeZero r'] {α : Type*} (t : Finset α)
    (H : α → DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ) :
    pairAvgX (fun γ ψ₁ ψ₂ ↦ ∑ i ∈ t, H i γ ψ₁ ψ₂) = ∑ i ∈ t, pairAvgX (H i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [pairAvgX]
  | insert a t ha ih =>
    simp only [sum_insert ha]
    rw [← ih]
    unfold pairAvgX
    simp only [mul_add, sum_add_distrib]

theorem pairAvgX_const_mul {r' : ℕ} [NeZero r'] (c : ℂ)
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ) :
    pairAvgX (fun γ ψ₁ ψ₂ ↦ c * H γ ψ₁ ψ₂) = c * pairAvgX H := by
  unfold pairAvgX
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun γ _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun ψ₁ _ ↦
    sum_congr rfl fun ψ₂ _ ↦ by ring

end linear



section pairs

variable {k : ℕ}



















end pairs

end Young.Hybrid



open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **The bound for one outer tuple**, for a kernel `H(ν₁, θ₁, ν₂, θ₂)` (the sum over the inner
data already carried out). For each `(r', k')`, `H` may be replaced by a configuration kernel
`G(γ, ψ₁, ψ₂, γ_k, φ₁, φ₂)` that agrees with it when `ψ̄₁ψ₂` and `φ̄₁φ₂` are primitive. -/
theorem solution {R k : ℕ} [NeZero R] [NeZero k]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ k → DirichletCharacter ℂ R →
      DirichletCharacter ℂ k → ℂ)
    (N₁ N₂ : DirichletCharacter ℂ R → DirichletCharacter ℂ k → ℝ) (hN₁ : ∀ ν θ, 0 ≤ N₁ ν θ)
    (hN₂ : ∀ ν θ, 0 ≤ N₂ ν θ) (Bc : ℕ → ℕ → ℝ)
    (hB0 : ∀ r' ∈ R.divisors, ∀ k' ∈ k.divisors, 0 ≤ Bc r' k')
    (hH : ∀ r' (hr : r' ∈ R.divisors) k' (hk : k' ∈ k.divisors),
      haveI : NeZero r' := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
      haveI : NeZero k' := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
      ∃ G : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' →
          DirichletCharacter ℂ k → DirichletCharacter ℂ k' → DirichletCharacter ℂ k' → ℂ,
        (∀ γ ψ₁ ψ₂ γk φ₁ φ₂, (ψ₁⁻¹ * ψ₂).IsPrimitive → (φ₁⁻¹ * φ₂).IsPrimitive →
          H (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₁)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₁)
            (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₂)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₂) = G γ ψ₁ ψ₂ γk φ₁ φ₂) ∧
      ∀ (γ : DirichletCharacter ℂ R) (γk : DirichletCharacter ℂ k)
        (w₁ w₂ : DirichletCharacter ℂ r' → ℂ) (v₁ v₂ : DirichletCharacter ℂ k' → ℂ),
        (∀ ψ, ‖w₁ ψ‖ ≤ 1) → (∀ ψ, ‖w₂ ψ‖ ≤ 1) → (∀ φ, ‖v₁ φ‖ ≤ 1) → (∀ φ, ‖v₂ φ‖ ≤ 1) →
        ‖∑ φ₁, ∑ φ₂, conj (v₁ φ₁) * v₂ φ₂ * ∑ ψ₁, ∑ ψ₂, conj (w₁ ψ₁) * w₂ ψ₂ *
          G γ ψ₁ ψ₂ γk φ₁ φ₂‖ ≤
        Bc r' k' *
          Real.sqrt (∑ φ, ∑ ψ, N₁ (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ)) *
          Real.sqrt (∑ φ, ∑ ψ, N₂ (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ))) :
    ‖∑ r' ∈ R.divisors.attach, pairAvgD R (fun ν₁ ν₂ ↦ ∑ k' ∈ k.divisors.attach,
        pairAvgD k (fun θ₁ θ₂ ↦ H ν₁ θ₁ ν₂ θ₂) k' k'.2) r' r'.2‖ ≤
      ∑ r' ∈ R.divisors, ∑ k' ∈ k.divisors, (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc r' k' *
        Real.sqrt (∑ ν, ∑ θ, N₁ ν θ) * Real.sqrt (∑ ν, ∑ θ, N₂ ν θ) := by
  rw [← sum_attach R.divisors]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r' _ ↦ ?_)
  rw [← sum_attach k.divisors]
  rw [pairAvgD_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k' _ ↦ ?_)
  obtain ⟨r', hr⟩ := r'
  obtain ⟨k', hk⟩ := k'
  have hr' := Nat.dvd_of_mem_divisors hr
  have hk' := Nat.dvd_of_mem_divisors hk
  haveI : NeZero r' := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
  haveI : NeZero k' := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
  have hB := hB0 r' hr k' hk
  obtain ⟨G, hG, hGb⟩ := hH r' hr k' hk
  have hτr : (∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) ≤ (#r'.divisors : ℝ) := sum_norm_cPrim_le r'
  have hτk : (∑ u : (ZMod k')ˣ, ‖cPrim k' u‖) ≤ (#k'.divisors : ℝ) := sum_norm_cPrim_le k'
  have hCk : 0 ≤ ∑ u : (ZMod k')ˣ, ‖cPrim k' u‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hCr : 0 ≤ ∑ u : (ZMod r')ˣ, ‖cPrim r' u‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  -- rewrite through the configuration kernel
  have e : pairAvgD R (fun ν₁ ν₂ ↦ pairAvgD k (fun θ₁ θ₂ ↦ H ν₁ θ₁ ν₂ θ₂) k' hk) r' hr =
      pairAvgX (fun γ ψ₁ ψ₂ ↦ pairAvgX (fun γk φ₁ φ₂ ↦ G γ ψ₁ ψ₂ γk φ₁ φ₂)) := by
    simp only [pairAvgD, pairAvg_eq_X]
    refine pairAvgX_congr fun γ ψ₁ ψ₂ hψ ↦ pairAvgX_congr fun γk φ₁ φ₂ hφ ↦ ?_
    exact hG γ ψ₁ ψ₂ γk φ₁ φ₂ hψ hφ
  rw [e]
  set n₁ : DirichletCharacter ℂ R → ℝ := fun ν ↦ Real.sqrt (∑ θ, N₁ ν θ)
  set n₂ : DirichletCharacter ℂ R → ℝ := fun ν ↦ Real.sqrt (∑ θ, N₂ ν θ)
  have outer := norm_pairAvgX_le hr' (fun γ ψ₁ ψ₂ ↦ pairAvgX (fun γk φ₁ φ₂ ↦ G γ ψ₁ ψ₂ γk φ₁ φ₂))
    n₁ n₂ (B := (∑ u : (ZMod k')ˣ, ‖cPrim k' u‖) * Bc r' k') (by positivity) ?_
  · refine outer.trans ?_
    have e1 : ∑ ν, n₁ ν ^ 2 = ∑ ν, ∑ θ, N₁ ν θ := by
      simp only [n₁, Real.sq_sqrt (sum_nonneg fun θ _ ↦ hN₁ _ θ)]
    have e2 : ∑ ν, n₂ ν ^ 2 = ∑ ν, ∑ θ, N₂ ν θ := by
      simp only [n₂, Real.sq_sqrt (sum_nonneg fun θ _ ↦ hN₂ _ θ)]
    rw [e1, e2]
    have s1 := Real.sqrt_nonneg (∑ ν, ∑ θ, N₁ ν θ)
    have s2 := Real.sqrt_nonneg (∑ ν, ∑ θ, N₂ ν θ)
    have := mul_le_mul hτr hτk hCk (by positivity)
    calc (∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) * ((∑ u : (ZMod k')ˣ, ‖cPrim k' u‖) * Bc r' k') *
          Real.sqrt (∑ ν, ∑ θ, N₁ ν θ) * Real.sqrt (∑ ν, ∑ θ, N₂ ν θ)
        = ((∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) * (∑ u : (ZMod k')ˣ, ‖cPrim k' u‖)) *
          (Bc r' k' * Real.sqrt (∑ ν, ∑ θ, N₁ ν θ) * Real.sqrt (∑ ν, ∑ θ, N₂ ν θ)) := by ring
      _ ≤ ((#r'.divisors : ℝ) * (#k'.divisors : ℝ)) *
          (Bc r' k' * Real.sqrt (∑ ν, ∑ θ, N₁ ν θ) * Real.sqrt (∑ ν, ∑ θ, N₂ ν θ)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  · intro γ w₁ w₂ hw₁ hw₂
    have tw : ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
        conj (w₁ ψ₁) * w₂ ψ₂ * pairAvgX (fun γk φ₁ φ₂ ↦ G γ ψ₁ ψ₂ γk φ₁ φ₂) =
        pairAvgX (fun γk φ₁ φ₂ ↦ ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
          conj (w₁ ψ₁) * w₂ ψ₂ * G γ ψ₁ ψ₂ γk φ₁ φ₂) := by
      rw [pairAvgX_sum]
      refine sum_congr rfl fun ψ₁ _ ↦ ?_
      rw [pairAvgX_sum]
      refine sum_congr rfl fun ψ₂ _ ↦ ?_
      rw [pairAvgX_const_mul]
    rw [tw]
    set n₁' : DirichletCharacter ℂ k → ℝ := fun θ ↦
      Real.sqrt (∑ ψ, N₁ (γ * changeLevel hr' ψ) θ)
    set n₂' : DirichletCharacter ℂ k → ℝ := fun θ ↦
      Real.sqrt (∑ ψ, N₂ (γ * changeLevel hr' ψ) θ)
    have inner := norm_pairAvgX_le hk' (fun γk φ₁ φ₂ ↦ ∑ ψ₁ : DirichletCharacter ℂ r',
      ∑ ψ₂ : DirichletCharacter ℂ r', conj (w₁ ψ₁) * w₂ ψ₂ * G γ ψ₁ ψ₂ γk φ₁ φ₂) n₁' n₂' hB ?_
    · refine inner.trans (le_of_eq ?_)
      have e1 : ∑ θ, n₁' θ ^ 2 = ∑ ψ, n₁ (γ * changeLevel hr' ψ) ^ 2 := by
        simp only [n₁', n₁, Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₁ _ _)]
        exact sum_comm
      have e2 : ∑ θ, n₂' θ ^ 2 = ∑ ψ, n₂ (γ * changeLevel hr' ψ) ^ 2 := by
        simp only [n₂', n₂, Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₂ _ _)]
        exact sum_comm
      rw [e1, e2]
    · intro γk v₁ v₂ hv₁ hv₂
      have := hGb γ γk w₁ w₂ v₁ v₂ hw₁ hw₂ hv₁ hv₂
      have e1 : ∑ φ, n₁' (γk * changeLevel hk' φ) ^ 2 = ∑ φ, ∑ ψ,
          N₁ (γ * changeLevel hr' ψ) (γk * changeLevel hk' φ) := by
        simp only [n₁', Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₁ _ _)]
      have e2 : ∑ φ, n₂' (γk * changeLevel hk' φ) ^ 2 = ∑ φ, ∑ ψ,
          N₂ (γ * changeLevel hr' ψ) (γk * changeLevel hk' φ) := by
        simp only [n₂', Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₂ _ _)]
      rw [e1, e2]
      exact this
