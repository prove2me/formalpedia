-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.isNoetherianRing_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:10:12.54162+00:00
-- url     : https://prove2.me/submissions/79247a4b-daec-4220-948e-a72f8ff22d4b

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev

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
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution [IsLocalRing B] (𝒜 : Deg k → Submodule B R) [GradedAlgebra 𝒜]
    (h : Std 𝒜) : IsNoetherianRing R := by
  classical
  have := h.noeth
  choose s hs using fun i => h.fg i
  let T : Subalgebra B R := Algebra.adjoin B (⋃ i, (s i : Set R))
  have h1 : ∀ i, 𝒜 (e i) ≤ Subalgebra.toSubmodule T := by
    intro i
    rw [← hs i, Submodule.span_le]
    intro x hx
    exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, hx⟩)
  have h2 : ∀ (n : ℕ) (m : Deg k), 0 ≤ m → (∑ i, m i) = (n : ℤ) →
      𝒜 m ≤ Subalgebra.toSubmodule T := by
    intro n
    induction n with
    | zero =>
      intro m hm hsum
      have hm0 : m = 0 := by
        funext i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hm i)).1 (by simpa using hsum) i
          (Finset.mem_univ i)
      subst hm0
      rw [h.zero]
      rintro _ ⟨b, rfl⟩
      exact T.algebraMap_mem b
    | succ n ih =>
      intro m hm hsum
      obtain ⟨i, hi⟩ : ∃ i, 0 < m i := by
        by_contra hcon
        push Not at hcon
        have h0 : ∑ i, m i ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
        rw [hsum] at h0
        push_cast at h0
        omega
      have hm' : 0 ≤ m - e i := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [e, Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp only [e, Pi.zero_apply, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
          exact hm j
      have hsum' : ∑ j, (m - e i) j = (n : ℤ) := by
        simp only [e, Pi.sub_apply, Finset.sum_sub_distrib, hsum, Finset.sum_pi_single',
          Finset.mem_univ, if_true]
        push_cast
        ring
      have hg := h.gen (m - e i) i hm'
      rw [sub_add_cancel] at hg
      rw [hg, Submodule.mul_le]
      intro a ha b hb
      exact T.mul_mem (ih _ hm' hsum' ha) (h1 i hb)
  have h3 : T = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    refine T.sum_mem (fun m _ => ?_)
    by_cases hm : 0 ≤ m
    · exact h2 _ m hm (Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => hm i)).symm
        (SetLike.coe_mem _)
    · have hb : ((decompose 𝒜 x m : 𝒜 m) : R) ∈ (⊥ : Submodule B R) :=
        h.nonneg m hm ▸ SetLike.coe_mem _
      rw [(Submodule.mem_bot B).1 hb]
      exact T.zero_mem
  have : Algebra.FiniteType B R :=
    ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_iUnion (fun i => (s i).finite_toSet), h3⟩⟩
  exact Algebra.FiniteType.isNoetherianRing B R
end Formalism.MainNotions.V.Pf.V2.Calc
