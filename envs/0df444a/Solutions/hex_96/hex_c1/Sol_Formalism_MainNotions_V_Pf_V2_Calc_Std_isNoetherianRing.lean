-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.Std.isNoetherianRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:10:49.475611+00:00
-- url     : https://prove2.me/submissions/9c204f79-1c7a-4cfc-b4c5-4f7562d44f2d

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open DirectSum
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
  (𝒜 : Deg k → Submodule B R)
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace Std
theorem _root_.solution [IsLocalRing B] [GradedAlgebra 𝒜] (h : Std 𝒜) :
    IsNoetherianRing R := by
  classical
  have := h.noeth
  choose G hG using h.fg
  set S : Subalgebra B R := Algebra.adjoin B (⋃ i, (G i : Set R)) with hSdef
  have hS1 : ∀ i, 𝒜 (e i) ≤ Subalgebra.toSubmodule S := by
    intro i
    rw [← hG i, Submodule.span_le]
    intro x hx
    exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, hx⟩)
  have hS : ∀ (n : ℕ) (m : Deg k), 0 ≤ m → ∑ i, m i = (n : ℤ) →
      𝒜 m ≤ Subalgebra.toSubmodule S := by
    intro n
    induction n with
    | zero =>
      intro m hm hs
      have h0 : m = 0 := by
        funext i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hm i)).1 (by simpa using hs) i
          (Finset.mem_univ i)
      rw [h0, h.zero]
      rintro _ ⟨b, rfl⟩
      exact S.algebraMap_mem b
    | succ n ih =>
      intro m hm hs
      have hex : ∃ i, 0 < m i := by
        by_contra hcon
        push Not at hcon
        have : ∑ i, m i ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
        rw [hs] at this
        push_cast at this
        omega
      obtain ⟨i, hi⟩ := hex
      have hm' : 0 ≤ m - e i := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [e]; omega
        · simp [e, hj]; exact hm j
      have hs' : ∑ j, (m - e i) j = (n : ℤ) := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hs]
        simp [e, Pi.single_apply]
      have hdec : 𝒜 m = 𝒜 (m - e i) * 𝒜 (e i) := by
        rw [← h.gen (m - e i) i hm', sub_add_cancel]
      rw [hdec, Submodule.mul_le]
      intro a ha b hb
      exact S.mul_mem (ih _ hm' hs' ha) (hS1 i hb)
  have hall : ∀ x : R, x ∈ S := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact S.zero_mem
    | @homogeneous m a =>
      by_cases hm : 0 ≤ m
      · have hn : 0 ≤ ∑ i, m i := Finset.sum_nonneg (fun i _ => hm i)
        exact hS (∑ i, m i).toNat m hm (Int.toNat_of_nonneg hn).symm a.2
      · have h0 : (a : R) ∈ (⊥ : Submodule B R) := (h.nonneg m hm).le a.2
        rw [(Submodule.mem_bot B).1 h0]; exact S.zero_mem
    | add a b ha hb => exact S.add_mem ha hb
  have htop : S = ⊤ := eq_top_iff.2 (fun x _ => hall x)
  have hfg : (⊤ : Subalgebra B R).FG := by
    rw [← htop]
    refine ⟨Finset.univ.biUnion G, ?_⟩
    rw [hSdef]
    congr 1
    ext x
    simp
  have : Algebra.FiniteType B R := ⟨hfg⟩
  exact Algebra.FiniteType.isNoetherianRing B R
end Std
end Formalism.MainNotions.V.Pf.V2.Calc
