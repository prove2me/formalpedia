-- Prove2me | solution 1 for Young.Hybrid.trunc_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:33:02.624677+00:00
-- url     : https://prove2.me/submissions/5bced36e-a912-493e-897b-b95888de4a33

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_8d.hex_5f.Def_Young_Hybrid_E1Fam
import Definitions.hex_67.hex_68.Def_Young_Hybrid_E2Fam
import Definitions.hex_54.hex_ab.Def_Young_Hybrid_E2Help
import Definitions.hex_d3.hex_4e.Def_Young_Hybrid_E2Int
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_55.hex_fd.Def_Young_Hybrid_STrunc
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2c.hex_b4.Def_Young_Hybrid_Tail
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_fb.hex_b8.Thm_Young_Hybrid_lgw_pos
import Theorems.hex_50.hex_07.Thm_Young_Hybrid_one_le_lgw
import Theorems.hex_42.hex_eb.Thm_Young_Hybrid_summable_lgw_pairs
import Mathlib

/-!
# Truncating the dual quadratic form (Theorem 1.5, stage E2)

* `bilForm_base'`: `bilForm` of `Σ_c f(j₁, j₂, c) \bar Λ₁ Λ₂` (weights depending on the indices).
* `SideSieve.split`: a side sieve for a family from side sieves for the two halves of a split
  (used for the parity split).
* `trunc_le`: `Σ_{(a,b) ∈ pairs N} |A(a,b)|² ≤ S_∞ - S_{≤Y}`, where
  `S_∞ = Σ_{m,n ≥ 1} w(mn/N) |A(m,n)|²` and `S_{≤Y} = Σ_{(a,b) coprime, ab ≤ Y} Σ_{g ≥ 1}
  w(g²ab/N) |A(ga, gb)|²`, for `Y < N/2` (`w ≥ 1` on `[1/2, 1]`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}







theorem summable_sInfTermA {A : ℕ × ℕ → ℂ} {R : ℝ} (hA : ∀ p, ‖A p‖ ≤ R) {N : ℝ} (hN : 0 < N) :
    Summable (sInfTermA A N) := by
  have h0 : ∀ i, 0 ≤ sInfTermA A N i := by
    intro i
    unfold sInfTermA
    have := lgw_pos (((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) / N)
    positivity
  refine Summable.of_nonneg_of_le h0 (fun i ↦ ?_) ((summable_lgw_pairs hN).mul_right (R ^ 2))
  unfold sInfTermA
  have := lgw_pos (((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) / N)
  gcongr
  exact hA _



end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}

/-- **`S ≤ S_∞ − S_{≤Y}`.** -/
theorem solution (A : ℕ × ℕ → ℂ) {R : ℝ} (hA : ∀ p, ‖A p‖ ≤ R) {N Y : ℝ} (hN : 0 < N)
    (hY : Y < N / 2) (Pset : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ Pset, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ Y) :
    ∑ p ∈ pairs N, ‖A p‖ ^ 2 ≤ ∑' i, sInfTermA A N i -
      ∑ p ∈ Pset, ∑' j : ℕ, sInfTermA A N ((j + 1) * p.1 - 1, (j + 1) * p.2 - 1) := by
  set f := sInfTermA A N
  have hf := summable_sInfTermA hA hN
  have hf0 : ∀ i, 0 ≤ f i := fun i ↦ by
    simp only [f, sInfTermA]
    have := lgw_pos (((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) / N); positivity
  set e : (pairs N) ⊕ (Pset × ℕ) → ℕ × ℕ := fun s ↦ match s with
    | .inl p => (p.1.1 - 1, p.1.2 - 1)
    | .inr x => ((x.2 + 1) * x.1.1.1 - 1, (x.2 + 1) * x.1.1.2 - 1)
  have hpN : ∀ p ∈ pairs N, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
      N / 2 < ((p.1 * p.2 : ℕ) : ℝ) := by
    intro p hp
    simp only [pairs, mem_filter, mem_product, mem_Icc] at hp
    exact ⟨by omega, by omega, hp.2.1, hp.2.2.1⟩
  have key : ∀ {a b a' b' g : ℕ}, Nat.Coprime a b → Nat.Coprime a' b' → 0 < a' → 0 < b' →
      a = g * a' → b = g * b' → g = 1 := by
    intro a b a' b' g h h' ha hb e1 e2
    subst e1 e2
    have := Nat.Coprime.coprime_mul_right (Nat.Coprime.coprime_mul_right_right h)
    rw [Nat.coprime_self] at this
    exact this
  have he : Function.Injective e := by
    rintro (⟨p, hp⟩ | ⟨⟨p, hp⟩, j⟩) (⟨p', hp'⟩ | ⟨⟨p', hp'⟩, j'⟩) h <;>
      simp only [e, Prod.mk.injEq] at h
    · obtain ⟨a1, a2, -⟩ := hpN p hp
      obtain ⟨b1, b2, -⟩ := hpN p' hp'
      have : p = p' := Prod.ext (by omega) (by omega)
      subst this; rfl
    · exfalso
      obtain ⟨a1, a2, ac, aN⟩ := hpN p hp
      obtain ⟨b1, b2, bc, bY⟩ := hP p' hp'
      have h1 : p.1 = (j' + 1) * p'.1 := by
        have : 0 < (j' + 1) * p'.1 := by positivity
        omega
      have h2 : p.2 = (j' + 1) * p'.2 := by
        have : 0 < (j' + 1) * p'.2 := by positivity
        omega
      have hg := key ac bc b1 b2 h1 h2
      rw [hg, one_mul] at h1 h2
      rw [h1, h2] at aN
      linarith
    · exfalso
      obtain ⟨a1, a2, ac, aN⟩ := hpN p' hp'
      obtain ⟨b1, b2, bc, bY⟩ := hP p hp
      have h1 : p'.1 = (j + 1) * p.1 := by
        have : 0 < (j + 1) * p.1 := by positivity
        omega
      have h2 : p'.2 = (j + 1) * p.2 := by
        have : 0 < (j + 1) * p.2 := by positivity
        omega
      have hg := key ac bc b1 b2 h1 h2
      rw [hg, one_mul] at h1 h2
      rw [h1, h2] at aN
      linarith
    · obtain ⟨a1, a2, ac, -⟩ := hP p hp
      obtain ⟨b1, b2, bc, -⟩ := hP p' hp'
      have h1 : (j + 1) * p.1 = (j' + 1) * p'.1 := by
        have : 0 < (j + 1) * p.1 := by positivity
        have : 0 < (j' + 1) * p'.1 := by positivity
        omega
      have h2 : (j + 1) * p.2 = (j' + 1) * p'.2 := by
        have : 0 < (j + 1) * p.2 := by positivity
        have : 0 < (j' + 1) * p'.2 := by positivity
        omega
      have g1 : Nat.gcd ((j + 1) * p.1) ((j + 1) * p.2) = j + 1 := by
        rw [Nat.gcd_mul_left, ac, mul_one]
      have g2 : Nat.gcd ((j' + 1) * p'.1) ((j' + 1) * p'.2) = j' + 1 := by
        rw [Nat.gcd_mul_left, bc, mul_one]
      rw [h1, h2, g2] at g1
      have hj : j = j' := by omega
      subst hj
      have e1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) h1
      have e2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) h2
      have : p = p' := Prod.ext e1 e2
      subst this; rfl
  have hfe : Summable (f ∘ e) := hf.comp_injective he
  have hle := hfe.tsum_le_tsum_of_inj e he (fun c _ ↦ hf0 c) (fun _ ↦ le_rfl) hf
  have hs := Summable.tsum_sum (hfe.comp_injective Sum.inl_injective)
    (hfe.comp_injective Sum.inr_injective)
  simp only [Function.comp_apply] at hs
  rw [hs] at hle
  have hp := Summable.tsum_prod (hfe.comp_injective Sum.inr_injective)
  simp only [Function.comp_apply] at hp
  rw [tsum_fintype, hp] at hle
  simp only [e] at hle
  rw [Finset.sum_coe_sort (pairs N) (fun p ↦ f (p.1 - 1, p.2 - 1)),
    Finset.tsum_subtype Pset (fun p ↦ ∑' j : ℕ, f ((j + 1) * p.1 - 1, (j + 1) * p.2 - 1))] at hle
  have hpairs : ∑ p ∈ pairs N, ‖A p‖ ^ 2 ≤ ∑ p ∈ pairs N, f (p.1 - 1, p.2 - 1) := by
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨a1, a2, -, aN⟩ := hpN p hp
    simp only [pairs, mem_filter] at hp
    simp only [f, sInfTermA, Nat.sub_add_cancel a1, Nat.sub_add_cancel a2]
    have hl : 1 ≤ lgw (((p.1 : ℝ)) * ((p.2 : ℝ)) / N) := by
      refine one_le_lgw ?_ ?_
      · rw [le_div_iff₀ hN]; push_cast at aN; linarith
      · rw [div_le_one hN]; exact_mod_cast hp.2.2.2
    have : (p.1, p.2) = p := rfl
    rw [this]
    nlinarith [sq_nonneg ‖A p‖]
  linarith
