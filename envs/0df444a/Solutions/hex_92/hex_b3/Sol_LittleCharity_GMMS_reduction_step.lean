-- Prove2me | solution 1 for LittleCharity.GMMS.reduction_step
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:16:16.348877+00:00
-- url     : https://prove2.me/submissions/7b338efd-04a2-4c23-9478-6c155f6af6e6

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Function.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Lean.Elab.Tactic.Omega

import Definitions.hex_6f.hex_68.Def_LittleCharity_MMS_Setting

set_option autoImplicit false
open scoped BigOperators
noncomputable section

theorem solution {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (hadd : LittleCharity.MMS.IsAdditive v) (i : Fin n) (k : ℕ) (hk : 2 ≤ k)
    (S B : Finset (Fin m)) (hB : B ⊆ S) (hcard : k < B.card) :
    ∃ g₁ ∈ B, ∃ g₂ ∈ B, g₁ ≠ g₂ ∧
      LittleCharity.MMS.mms (v i) k S ≤
        LittleCharity.MMS.mms (v i) (k - 1) (S \ {g₁, g₂}) := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  have hmono {U V : Finset (Fin m)} (hUV : U ⊆ V) : v i U ≤ v i V := by
    rw [hadd.1 i U, hadd.1 i V]
    exact Finset.sum_le_sum_of_subset_of_nonneg hUV (fun e heV heU => hadd.2 i {e})
  obtain ⟨f, hf⟩ := exists_eq_ciSup_of_finite
    (f := fun A : Fin m → Fin (l + 2) =>
      ⨅ j : Fin (l + 2), v i (S.filter (fun e => A e = j)))
  have hopt (j : Fin (l + 2)) :
      LittleCharity.MMS.mms (v i) (l + 2) S ≤ v i (S.filter (fun e => f e = j)) := by
    calc
      LittleCharity.MMS.mms (v i) (l + 2) S =
          ⨅ j : Fin (l + 2), v i (S.filter (fun e => f e = j)) := hf.symm
      _ ≤ v i (S.filter (fun e => f e = j)) :=
        ciInf_le (Set.finite_range
          (fun j : Fin (l + 2) => v i (S.filter (fun e => f e = j)))).bddBelow j
  obtain ⟨g₁, hg₁, g₂, hg₂, hne, hsame⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := B) (t := (Finset.univ : Finset (Fin (l + 2)))) (f := f)
      (by simpa using hcard) (by intro e he; exact Finset.mem_univ _)
  let embed : Fin (l + 1) → Fin (l + 2) := (f g₁).succAbove
  let remap : Fin (l + 2) → Fin (l + 1) := Function.invFun embed
  let A : Fin m → Fin (l + 1) := fun e => remap (f e)
  have hleft : Function.LeftInverse remap embed :=
    Function.leftInverse_invFun Fin.succAbove_right_injective
  have havoid (j : Fin (l + 1)) : embed j ≠ f g₁ := Fin.succAbove_ne _ _
  have hsubset (j : Fin (l + 1)) :
      S.filter (fun e => f e = embed j) ⊆
        (S \ {g₁, g₂}).filter (fun e => A e = j) := by
    intro e he
    obtain ⟨heS, heq⟩ := Finset.mem_filter.mp he
    have hne₁ : e ≠ g₁ := by
      intro h
      subst e
      exact havoid j heq.symm
    have hne₂ : e ≠ g₂ := by
      intro h
      subst e
      exact havoid j (heq.symm.trans hsame.symm)
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_sdiff.mpr ⟨heS, by simp [hne₁, hne₂]⟩
    · change remap (f e) = j
      rw [heq]
      exact hleft j
  refine ⟨g₁, hg₁, g₂, hg₂, hne, ?_⟩
  change LittleCharity.MMS.mms (v i) (l + 2) S ≤
    ⨆ A : Fin m → Fin (l + 1), ⨅ j : Fin (l + 1),
      v i ((S \ {g₁, g₂}).filter (fun e => A e = j))
  apply le_ciSup_of_le (Set.finite_range _).bddAbove A
  apply le_ciInf
  intro j
  exact (hopt (embed j)).trans (hmono (hsubset j))
