-- Prove2me | solution 1 for PositivityTheory.ThKR.Join.two_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:49:43.886277+00:00
-- url     : https://prove2.me/submissions/2a498e5d-2412-434a-9698-309fe5496e84

import Definitions.hex_e2.hex_1d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsGreatestProperInvariantSubmoduleOfSide
import Definitions.hex_e2.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_LocalPoly
import Theorems.hex_1d.hex_b8.Thm_PositivityTheory_ThKR_Join_side_nil
import Theorems.hex_31.hex_77.Thm_PositivityTheory_KReal_thAct_mk
import Theorems.hex_c1.hex_54.Thm_PositivityTheory_KReal_twAct_apply
import Theorems.hex_b2.hex_d0.Thm_PositivityTheory_ThKF_Unit_exists_greatest_proper_invariant_submodule_of_side


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Join
open PositivityTheory.KReal PositivityTheory.ThKF.Unit
namespace PositivityTheory.ThKR.Join
theorem _root_.solution {p q r s : ℕ} {c : ℂ} (τ : ℚ) {La : Ix r s → ℚ} (h : Side La (ThC p q r s c) (thAct p q r s c τ)) :
    Two p q r s c := by
  obtain ⟨K, h1, h2, h3, -⟩ := exists_greatest_proper_invariant_submodule_of_side h
  obtain ⟨v, hv⟩ := side_nil h
  have sj : Function.Surjective (thMkC p q r s c) := Submodule.mkQ_surjective _
  have ak : ∀ W x, thMkC p q r s c (fockAct2 p q r s W x) =
      thAct p q r s c τ W (thMkC p q r s c x) - ((τ : ℂ) * W.trace) • thMkC p q r s c x := fun W x => by
    rw [thAct_mk, twAct_apply, map_add, map_smul, add_sub_cancel_right]
  obtain ⟨v, rfl⟩ := sj v
  refine ⟨K.comap (thMkC p q r s c), fun e => h1 (eq_top_iff.2 fun y _ => ?_), fun W x hx => ?_, fun N hN hs => ?_,
    v, fun t ht y => ?_⟩
  · obtain ⟨x, rfl⟩ := sj y
    exact (e ▸ Submodule.mem_top : x ∈ K.comap (thMkC p q r s c))
  · show thMkC p q r s c _ ∈ K
    rw [ak]
    exact K.sub_mem (h2 W _ hx) (K.smul_mem _ hx)
  · by_cases e : N.map (thMkC p q r s c) = ⊤
    · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
      obtain ⟨y, hy, e'⟩ : thMkC p q r s c x ∈ N.map (thMkC p q r s c) := e ▸ Submodule.mem_top
      have : x - y ∈ N := hN (show thMkC p q r s c (x - y) ∈ K by rw [map_sub, e', sub_self]; exact K.zero_mem)
      simpa using N.add_mem this hy
    · refine Or.inl (le_antisymm (Submodule.map_le_iff_le_comap.1 (h3 _ ?_ e)) hN)
      rintro W _ ⟨y, hy, rfl⟩
      exact ⟨_, by rw [twAct_apply]; exact N.add_mem (hs W y hy) (N.smul_mem _ hy), (thAct_mk ..).symm⟩
  · have lift : ∀ u ∈ Algebra.adjoin ℂ (Set.range (thAct p q r s c τ)),
        ∃ u' ∈ Algebra.adjoin ℂ (Set.range (fockAct2 p q r s)), ∀ x, thMkC p q r s c (u' x) = u (thMkC p q r s c x) := by
      intro u hu
      induction hu using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨W, rfl⟩ := hu
        refine ⟨fockAct2 p q r s W + ((τ : ℂ) * W.trace) • 1,
          add_mem (Algebra.subset_adjoin ⟨W, rfl⟩) (Subalgebra.smul_mem _ (one_mem _) _), fun x => ?_⟩
        rw [thAct_mk, twAct_apply]; rfl
      | algebraMap a => exact ⟨algebraMap ℂ _ a, Subalgebra.algebraMap_mem _ a, fun x => by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨a', a1, a2⟩ := ha
        obtain ⟨b', b1, b2⟩ := hb
        exact ⟨a' + b', add_mem a1 b1, fun x => by simp [a2, b2]⟩
      | mul a b _ _ ha hb =>
        obtain ⟨a', a1, a2⟩ := ha
        obtain ⟨b', b1, b2⟩ := hb
        exact ⟨a' * b', mul_mem a1 b1, fun x => by simp [a2, b2]⟩
    obtain ⟨u, hu, e1, e2⟩ := hv K h1 h2 (t.map (thMkC p q r s c)) (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact ht z hz) (thMkC p q r s c y)
    obtain ⟨u', hu', e⟩ := lift u hu
    refine ⟨u', hu', (Submodule.Quotient.mk_eq_zero _).1 ?_, fun x hx => (Submodule.Quotient.mk_eq_zero _).1 ?_⟩
    · show thMkC p q r s c _ = 0
      rw [map_sub, e, e1, sub_self]
    · show thMkC p q r s c _ = 0
      rw [e, e2 _ (List.mem_map_of_mem hx)]
end PositivityTheory.ThKR.Join
