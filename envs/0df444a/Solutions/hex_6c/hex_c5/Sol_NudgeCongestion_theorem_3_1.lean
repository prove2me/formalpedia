-- Prove2me | solution 1 for NudgeCongestion.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:22:33.817963+00:00
-- url     : https://prove2.me/submissions/7cb5633e-aa46-462b-9848-7022fa0f2bcb

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_fe.hex_b6.Def_NudgeCongestion_NudgeCapComputation
import Definitions.hex_52.hex_36.Def_NudgeCongestion_MatchModel
import Theorems.hex_11.hex_85.Thm_NudgeCongestion_theorem_3_2
import Theorems.hex_2a.hex_95.Thm_NudgeCongestion_capacity_truncation

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace NudgeCongestion
namespace T33Aux

open Finset

theorem bs_spec (p : ℕ → Bool) (hanti : ∀ a b, a ≤ b → p b = true → p a = true) :
    ∀ n lo hi, hi - lo = n → lo ≤ hi → p lo = true →
      lo ≤ (binarySearch p lo hi).1 ∧ (binarySearch p lo hi).1 ≤ hi ∧
      p (binarySearch p lo hi).1 = true ∧
      ∀ c, c ≤ hi → p c = true → c ≤ (binarySearch p lo hi).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo hi hn hle hlo
  rw [binarySearch]
  split_ifs with hlt hmid
  · obtain ⟨h1, h2, h3, h4⟩ := ih (hi - (lo + hi + 1) / 2) (by omega) ((lo + hi + 1) / 2) hi rfl
      (by omega) hmid
    exact ⟨by omega, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ih ((lo + hi + 1) / 2 - 1 - lo) (by omega) lo ((lo + hi + 1) / 2 - 1)
      rfl (by omega) hlo
    refine ⟨h1, by omega, h3, fun c hc hpc => ?_⟩
    by_cases hcm : c ≤ (lo + hi + 1) / 2 - 1
    · exact h4 c hcm hpc
    · exfalso; apply hmid; exact hanti _ c (by omega) hpc
  · refine ⟨le_rfl, hle, hlo, fun c hc _ => by simp; omega⟩

theorem bs_count (p : ℕ → Bool) : ∀ k lo hi, hi - lo < 2 ^ k → (binarySearch p lo hi).2 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro lo hi h
    rw [binarySearch]; rw [dif_neg (by simp at h; omega)]
  | succ k ih =>
    intro lo hi h
    rw [pow_succ] at h
    rw [binarySearch]
    split_ifs with hlt hmid
    · have := ih ((lo + hi + 1) / 2) hi (by omega); simp only; omega
    · have := ih lo ((lo + hi + 1) / 2 - 1) (by omega); simp only; omega
    · simp

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem CNA_congr (Z : Finset (S × J)) (C C' : J → ℕ) (u : ℕ → ℝ) (tb : TieBreak S J)
    (h : ∀ j ∈ elig Z, C j = C' j) : CNA Z C u tb = CNA Z C' u tb := by
  have hfe : IsFeasible Z C = IsFeasible Z C' := by
    funext X; apply propext; unfold IsFeasible
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => (h j hj) ▸ h2 j hj⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => (h j hj).symm ▸ h2 j hj⟩
  have hopt : IsCNAOpt Z C u = IsCNAOpt Z C' u := by
    funext X; unfold IsCNAOpt; rw [hfe]
  have hset : feasibleSet Z C = feasibleSet Z C' := by unfold feasibleSet; rw [hfe]
  have hcs : cnaSet Z C u = cnaSet Z C' u := by
    ext X; unfold cnaSet; simp only [Finset.mem_filter, hset, hopt]
  unfold CNA; simp only [hcs]

theorem CNA_feasible (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (tb : TieBreak S J) :
    IsFeasible Z C (CNA Z C u tb) := by
  classical
  unfold CNA
  split_ifs with h
  · have hm := (Classical.choose_spec ((cnaSet Z C u).exists_min_image tb.rank h)).1
    unfold cnaSet at hm
    exact (Finset.mem_filter.1 hm).2.1
  · exact ⟨Finset.empty_subset _, fun j _ => by unfold load; simp⟩

theorem CNA_zero (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J) :
    CNA Z (fun _ => 0) u tb = ∅ := by
  have hf := CNA_feasible Z (fun _ => 0) u tb
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hj : p.2 ∈ elig Z := Finset.mem_image.2 ⟨p, hf.1 hp, rfl⟩
  have h0 := hf.2 p.2 hj
  have : 0 < load (CNA Z (fun _ => 0) u tb) p.2 := by
    unfold load; exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  simp at h0; omega

theorem raise_others (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O)
    (j : J) (hj : j ∈ elig Z) (D D' : J → ℕ) (hjj : D j = D' j)
    (hle : ∀ k ∈ elig Z, D k ≤ D' k) (hD : O (CNA Z D u tb) j = true) :
    O (CNA Z D' u tb) j = true := by
  classical
  let Ds : Finset J → J → ℕ := fun s k => if k ∈ s then D' k else D k
  have key : ∀ s : Finset J, s ⊆ (elig Z).erase j → O (CNA Z (Ds s) u tb) j = true := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; have : Ds ∅ = D := by funext k; simp [Ds]
               rw [this]; exact hD
    | insert a s ha ih =>
      intro hs
      have has : a ∈ (elig Z).erase j := hs (Finset.mem_insert_self _ _)
      have ih' := ih ((Finset.subset_insert _ _).trans hs)
      have haP : a ∈ elig Z := Finset.mem_of_mem_erase has
      have haj : j ≠ a := fun h => (Finset.mem_erase.1 has).1 h.symm
      have e1 : Ds (insert a s) = Function.update (Ds s) a (D' a) := by
        funext k; by_cases hk : k = a
        · subst hk; simp [Ds]
        · simp [Ds, hk, Function.update_of_ne hk]
      have e2 : Ds s = Function.update (Ds s) a (D a) := by
        funext k; by_cases hk : k = a
        · subst hk; simp [Ds, ha]
        · simp [Function.update_of_ne hk]
      rw [e1]
      have := (hA2.2 (Ds s) a haP (D a) (D' a) (hle a haP)).2 j hj haj
      rw [e2] at ih'
      exact this ih'
  have hfin := key ((elig Z).erase j) subset_rfl
  rwa [CNA_congr Z (Ds ((elig Z).erase j)) D' u tb (fun k hk => by
    by_cases hkj : k = j
    · subst hkj; simp [Ds, hjj]
    · simp [Ds, Finset.mem_erase, hkj, hk])] at hfin

theorem pred_zero (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O)
    (C : J → ℕ) (j : J) (hj : j ∈ elig Z) :
    O (CNA Z (Function.update C j 0) u tb) j = true := by
  refine raise_others Z u tb O hA2 j hj (fun _ => 0) _ (by simp) (fun k _ => Nat.zero_le _) ?_
  rw [CNA_zero]; exact hA2.1 j hj

/-- Specification of one coordinate update. -/
theorem round_spec (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O)
    (C : J → ℕ) (j : J) (hj : j ∈ elig Z) :
    capRound Z u tb O C j ≤ C j ∧
    O (CNA Z (Function.update C j (capRound Z u tb O C j)) u tb) j = true ∧
    ∀ c, c ≤ C j → O (CNA Z (Function.update C j c) u tb) j = true →
      c ≤ capRound Z u tb O C j := by
  have hr : capRound Z u tb O C j = (capSearch Z u tb O C j).1 := by
    unfold capRound; rw [if_pos hj]
  rw [hr]; unfold capSearch
  obtain ⟨_, h2, h3, h4⟩ := bs_spec (fun c => O (CNA Z (Function.update C j c) u tb) j)
    (fun a b hab hb => (hA2.2 C j hj a b hab).1 hb) _ 0 (C j) rfl (Nat.zero_le _)
    (pred_zero Z u tb O hA2 C j hj)
  exact ⟨h2, h3, h4⟩

theorem round_le (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O) (C : J → ℕ) (j : J) :
    capRound Z u tb O C j ≤ C j := by
  by_cases hj : j ∈ elig Z
  · exact (round_spec Z u tb O hA2 C j hj).1
  · unfold capRound; rw [if_neg hj]

theorem search_count (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (C : J → ℕ) (j : J) (k : ℕ) (hk : C j < 2 ^ k) :
    (capSearch Z u tb O C j).2 ≤ k := by
  unfold capSearch; exact bs_count _ k 0 (C j) (by omega)

end T33Aux
end NudgeCongestion

namespace NudgeCongestion
namespace T33Aux
open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem cbar_sum (Z : Finset (S × J)) : ∑ j ∈ elig Z, cbar Z j = Z.card := by
  unfold cbar
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
    (fun p hp => Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, rfl⟩))).symm

theorem cbar_le (Z : Finset (S × J)) (j : J) : cbar Z j ≤ Z.card := by
  unfold cbar; exact Finset.card_filter_le _ _

section
variable (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) (hA2 : Assumption2 Z u tb O)
include hA2

theorem iter_le_cbar : ∀ t j, capIter Z u tb O (cbar Z) t j ≤ cbar Z j := by
  intro t; induction t with
  | zero => intro j; exact le_rfl
  | succ t ih => intro j; exact (round_le Z u tb O hA2 _ j).trans (ih j)

theorem safe_le_iter (C' : J → ℕ) (hC' : capLE Z C' (cbar Z)) (hs : IsSafeCap Z u tb O C') :
    ∀ t, capLE Z C' (capIter Z u tb O (cbar Z) t) := by
  intro t; induction t with
  | zero => exact hC'
  | succ t ih =>
    intro j hj
    set Ct := capIter Z u tb O (cbar Z) t
    show C' j ≤ capRound Z u tb O Ct j
    refine (round_spec Z u tb O hA2 Ct j hj).2.2 (C' j) (ih j hj) ?_
    refine raise_others Z u tb O hA2 j hj C' _ (by simp) (fun k hk => ?_) (hs j hj)
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [Function.update_of_ne hkj]; exact ih k hk

theorem phi_lt (C : J → ℕ) (hne : capRound Z u tb O C ≠ C) :
    ∑ j ∈ elig Z, capRound Z u tb O C j < ∑ j ∈ elig Z, C j := by
  have hle : ∀ j ∈ elig Z, capRound Z u tb O C j ≤ C j := fun j _ => round_le Z u tb O hA2 C j
  refine lt_of_le_of_ne (Finset.sum_le_sum hle) fun heq => hne ?_
  have := (Finset.sum_eq_sum_iff_of_le hle).1 heq
  funext j
  by_cases hj : j ∈ elig Z
  · exact this j hj
  · unfold capRound; rw [if_neg hj]

theorem exists_stop : ∃ t, 1 ≤ t ∧
    capIter Z u tb O (cbar Z) t = capIter Z u tb O (cbar Z) (t - 1) := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ t, ∑ j ∈ elig Z, capIter Z u tb O (cbar Z) t j + t ≤ Z.card := by
    intro t; induction t with
    | zero => simp [capIter, cbar_sum]
    | succ t ih =>
      have := phi_lt Z u tb O hA2 (capIter Z u tb O (cbar Z) t) (hcon (t + 1) (by omega))
      show ∑ j ∈ elig Z, capRound Z u tb O (capIter Z u tb O (cbar Z) t) j + (t + 1) ≤ Z.card
      omega
  have := key (Z.card + 1); omega

end
end T33Aux
end NudgeCongestion


namespace NudgeCongestion
namespace T31Aux
open Finset

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]

theorem CNA_opt (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (tb : TieBreak S J) :
    IsCNAOpt Z C u (CNA Z C u tb) := by
  classical
  have memFS : ∀ Y, Y ∈ feasibleSet Z C ↔ IsFeasible Z C Y := by
    intro Y; simp only [feasibleSet, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hemp : IsFeasible Z C (∅ : Finset (S × J)) :=
    ⟨Finset.empty_subset _, fun j _ => by unfold load; simp⟩
  obtain ⟨X0, hX0, hX0max⟩ := Finset.exists_max_image (feasibleSet Z C) (utility u)
    ⟨∅, (memFS ∅).2 hemp⟩
  have hne : (cnaSet Z C u).Nonempty := by
    refine ⟨X0, ?_⟩
    unfold cnaSet
    exact Finset.mem_filter.2 ⟨hX0, (memFS X0).1 hX0, fun Y hY => hX0max Y ((memFS Y).2 hY)⟩
  unfold CNA
  rw [dif_pos hne]
  have hm := (Classical.choose_spec ((cnaSet Z C u).exists_min_image tb.rank hne)).1
  unfold cnaSet at hm
  exact (Finset.mem_filter.1 hm).2

end T31Aux
end NudgeCongestion

open NudgeCongestion NudgeCongestion.T33Aux NudgeCongestion.T31Aux Finset in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J) (q : ℕ → ℝ)
    (M : MatchModel S J) (L : ℝ)
    (hu : IsCNAUtility u) (hA1 : Assumption1 Z q M)
    (hA2 : Assumption2 Z u tb (expectationOracle M L)) :
    ∃ T : ℕ, IsStopRound Z u tb (expectationOracle M L) (cbar Z) T ∧
      IsSafeAlloc Z (expectationOracle M L)
        (CNA Z (capIter Z u tb (expectationOracle M L) (cbar Z) T) u tb) ∧
      ∃ m : ℝ,
        IsGreatest {v : ℝ | ∃ (C' : J → ℕ) (X : Finset (S × J)),
          IsSafeCap Z u tb (expectationOracle M L) C' ∧ IsFeasible Z C' X ∧
          v = expectedMatches M Z X} m ∧
        L * m ≤ expectedMatches M Z
          (CNA Z (capIter Z u tb (expectationOracle M L) (cbar Z) T) u tb) := by
  classical
  set O := expectationOracle M L with hO
  set Cit := capIter Z u tb O (cbar Z) with hCit
  have hex := exists_stop Z u tb O hA2
  set T := Nat.find hex with hT
  have hTspec : 1 ≤ T ∧ Cit T = Cit (T - 1) := Nat.find_spec hex
  have hTmin : ∀ t, 1 ≤ t → t < T → Cit t ≠ Cit (t - 1) :=
    fun t ht htT heq => Nat.find_min hex htT ⟨ht, heq⟩
  have hstop : IsStopRound Z u tb O (cbar Z) T := ⟨hTspec.1, hTspec.2, hTmin⟩
  have hfix : capRound Z u tb O (Cit T) = Cit T := by
    obtain ⟨s, hs⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
    have h2 : Cit T = Cit s := by
      have := hTspec.2; rw [show T - 1 = s by omega] at this; exact this
    have h1 : Cit T = capRound Z u tb O (Cit s) := by
      show capIter Z u tb O (cbar Z) T = _; rw [hs]; rfl
    rw [h2]; rw [← h1, h2]
  have hsafe : IsSafeCap Z u tb O (Cit T) := by
    intro j hj
    have := (round_spec Z u tb O hA2 (Cit T) j hj).2.1
    rw [hfix, Function.update_eq_self] at this
    exact this
  have hgreat : ∀ C : J → ℕ, capLE Z C (cbar Z) → IsSafeCap Z u tb O C → capLE Z C (Cit T) :=
    fun C hC hs => safe_le_iter Z u tb O hA2 C hC hs T
  refine ⟨T, hstop, hsafe, ?_⟩
  obtain ⟨m, hm, hLm⟩ := theorem_3_2 Z (Cit T) u q M L (CNA Z (Cit T) u tb) hA1 hu
    (CNA_opt Z (Cit T) u tb) hsafe
  refine ⟨m, ?_, hLm⟩
  have memFS : ∀ C Y, Y ∈ feasibleSet Z C ↔ IsFeasible Z C Y := by
    intro C Y; simp only [feasibleSet, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hset : {v : ℝ | ∃ (C' : J → ℕ) (X : Finset (S × J)),
      IsSafeCap Z u tb O C' ∧ IsFeasible Z C' X ∧ v = expectedMatches M Z X} =
      {v : ℝ | ∃ X : Finset (S × J), IsFeasible Z (Cit T) X ∧ v = expectedMatches M Z X} := by
    ext v; constructor
    · rintro ⟨C', X, hsC', hX, rfl⟩
      obtain ⟨hfs, _, hsafeT⟩ := capacity_truncation Z C' u tb O
      have hXt : IsFeasible Z (fun j => min (C' j) (cbar Z j)) X := by
        rw [← memFS, hfs, memFS]; exact hX
      have hle := hgreat _ (fun j _ => min_le_right _ _) (hsafeT hsC')
      exact ⟨X, ⟨hXt.1, fun j hj => (hXt.2 j hj).trans (hle j hj)⟩, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨Cit T, X, hsafe, hX, rfl⟩
  rw [hset]; exact hm
