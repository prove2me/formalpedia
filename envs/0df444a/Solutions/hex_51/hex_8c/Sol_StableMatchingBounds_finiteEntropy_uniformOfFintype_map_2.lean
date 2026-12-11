-- Prove2me | solution 2 for StableMatchingBounds.finiteEntropy_uniformOfFintype_map
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:00:27.679544+00:00
-- url     : https://prove2.me/submissions/9c70ca7b-b783-40e1-a03f-8e98fc6ef086

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Card
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy

open scoped ENNReal

namespace StableMatchingBounds

/-- 一様な入力から観測値 `b` が生じる確率は、その逆像の割合である。 -/
private theorem uniformOfFintype_map_apply_eq_ncard_div {α β : Type*}
    [Fintype α] [Nonempty α] (f : α → β) (b : β) :
    ((PMF.uniformOfFintype α).map f) b =
      (({a : α | f a = b} : Set α).ncard : ℝ≥0∞) /
        (Fintype.card α : ℝ≥0∞) := by
  classical
  have hCard : (Finset.univ.filter (fun a => b = f a)).card =
      ({a : α | f a = b} : Set α).ncard := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext a
    simp [eq_comm]
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hCard, div_eq_mul_inv]

end StableMatchingBounds

open scoped ENNReal

open StableMatchingBounds


theorem solution {α β : Type*}
    [Fintype α] [Nonempty α] (f : α → β)
    (hFinite : ((PMF.uniformOfFintype α).map f).support.Finite) :
    finiteEntropy ((PMF.uniformOfFintype α).map f) hFinite =
      Real.log (Fintype.card α : ℝ) -
        (∑ a, Real.log (({a' : α | f a' = f a} : Set α).ncard : ℝ)) /
          (Fintype.card α : ℝ) := by
  classical
  let s := hFinite.toFinset
  let mass (b : β) : ℝ := (((PMF.uniformOfFintype α).map f) b).toReal
  let fiberCard (b : β) : ℕ := ({a : α | f a = b} : Set α).ncard
  have hMass (b : β) : mass b = (fiberCard b : ℝ) / (Fintype.card α : ℝ) := by
    simp only [mass, fiberCard, uniformOfFintype_map_apply_eq_ncard_div,
      ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hMapsTo (a : α) (_ : a ∈ Finset.univ) : f a ∈ s := by
    apply hFinite.mem_toFinset.mpr
    simp only [PMF.support_map, PMF.support_uniformOfFintype, Set.top_eq_univ]
    exact ⟨a, Set.mem_univ _, rfl⟩
  have hCard (b : β) : (Finset.univ.filter (fun a => f a = b)).card = fiberCard b := by
    unfold fiberCard
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext a
    simp
  -- 観測値ごとの和を、その観測値を与える入力でまとめ直す。
  have hGrouping :
      (∑ a, -Real.log (mass (f a))) = ∑ b ∈ s, (fiberCard b : ℝ) * -Real.log (mass b) := by
    calc
      _ = ∑ b ∈ s, ∑ a ∈ Finset.univ with f a = b, -Real.log (mass b) :=
        (Finset.sum_fiberwise_of_maps_to' hMapsTo (fun b => -Real.log (mass b))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_const, nsmul_eq_mul, hCard b]
  have hEntropy :
      finiteEntropy ((PMF.uniformOfFintype α).map f) hFinite =
        (∑ a, -Real.log (mass (f a))) / (Fintype.card α : ℝ) := by
    change (∑ b ∈ s, Real.negMulLog (mass b)) = _
    rw [hGrouping, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [← div_mul_eq_mul_div₀, ← hMass b]
    simp [Real.negMulLog]
  have hCardPos : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hLog (a : α) :
      -Real.log (mass (f a)) = Real.log (Fintype.card α : ℝ) - Real.log (fiberCard (f a) : ℝ) := by
    have hNonempty : ({a' : α | f a' = f a} : Set α).Nonempty := ⟨a, rfl⟩
    have hFiberPos : 0 < (fiberCard (f a) : ℝ) := Nat.cast_pos.mpr hNonempty.ncard_pos
    rw [hMass, Real.log_div hFiberPos.ne' hCardPos.ne', neg_sub]
  rw [hEntropy]
  simp_rw [hLog]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ hCardPos.ne']
