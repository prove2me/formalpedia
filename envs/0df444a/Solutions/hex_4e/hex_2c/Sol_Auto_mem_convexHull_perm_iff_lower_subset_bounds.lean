-- Prove2me | solution 1 for Auto.mem_convexHull_perm_iff_lower_subset_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:06:56.922185+00:00
-- url     : https://prove2.me/submissions/d65c916d-1835-4741-ad0b-3a0831e23b0b

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_1e.hex_b6.Thm_Auto_convex_lowerBoundSet
public import Theorems.hex_87.hex_36.Thm_Auto_prefixSum_full
public import Theorems.hex_4c.hex_0b.Thm_Auto_mem_convexHull_perm_of_upper_subset_bounds
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (b x : Fin n → ℝ)
    (S : ℝ) (lower : ℕ → ℝ)
    (hbSum : ∑ i, b i = S)
    (hendpoint : ∀ σ : Equiv.Perm (Fin n),
      (∑ i, b (σ i)) = S ∧ ∀ I : Finset (Fin n), I.Nonempty →
        lower I.card ≤ ∑ i ∈ I, b (σ i))
    (hprefix : ∀ (k : ℕ) (hk : k ≤ n), k < n →
      prefixSum b k hk = S - lower (n - k)) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i)) ↔
      (∑ i, x i) = S ∧ ∀ I : Finset (Fin n), I.Nonempty → lower I.card ≤ ∑ i ∈ I, x i := by
  classical
  constructor
  · intro hx
    have hsubset :
        convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i)) ⊆
          lowerBoundSet (n := n) S lower :=
      convexHull_min (by
        rintro y ⟨σ, rfl⟩
        exact hendpoint σ) (convex_lowerBoundSet S lower)
    exact hsubset hx
  · rintro ⟨hxsum, hxlower⟩
    apply mem_convexHull_perm_of_upper_subset_bounds b x (hxsum.trans hbSum.symm)
    intro I
    let hIcard : I.card ≤ n := by simpa using Finset.card_le_univ I
    by_cases hI : I = Finset.univ
    · subst I
      simp only [Finset.card_univ, Fintype.card_fin]
      change (∑ i, x i) ≤ prefixSum b n _
      rw [prefixSum_full]
      exact (hxsum.trans hbSum.symm).le
    · have hIlt : I.card < n := by
        simpa using (Finset.card_lt_iff_ne_univ I).mpr hI
      have hcompNonempty : Iᶜ.Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_compl]
        exact Nat.sub_pos_of_lt (by simpa using hIlt)
      have hcomp := hxlower Iᶜ hcompNonempty
      have hsplit : (∑ i ∈ I, x i) + ∑ i ∈ Iᶜ, x i = S := by
        rw [Finset.sum_add_sum_compl, hxsum]
      calc
        (∑ i ∈ I, x i) = S - ∑ i ∈ Iᶜ, x i := by linarith
        _ ≤ S - lower Iᶜ.card := by linarith
        _ = S - lower (n - I.card) := by simp only [Finset.card_compl, Fintype.card_fin]
        _ = prefixSum b I.card hIcard := (hprefix I.card hIcard hIlt).symm
end Auto
