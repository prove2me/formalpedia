-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.konig_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:11.540597+00:00
-- url     : https://prove2.me/submissions/2e36b6a8-dec4-4483-a8fb-2a971d89f620

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Theorems.hex_b5.hex_d9.Thm_TuzaBelowEightThirds_TuzaEndToEnd_shortcut_altWalk

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {α β : Type*}

theorem solution [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R]
    (M : Finset (α × β)) (hM : IsBipMatching R M)
    (hmax : ∀ M' : Finset (α × β), IsBipMatching R M' → M'.card ≤ M.card) :
    ∃ (CL : Finset α) (CR : Finset β),
      IsBipCover R CL CR ∧ CL.card + CR.card = M.card := by
  classical
  let ML : Finset α := M.image Prod.fst
  let MR : Finset β := M.image Prod.snd
  let ReachL : α → Prop := fun x =>
    ∃ (n : ℕ) (a : Fin (n + 1) → α) (b : Fin n → β),
      IsAltWalk R M n a b ∧ a (Fin.last n) = x
  let ReachR : β → Prop := fun y => ∃ x : α, ReachL x ∧ R x y
  -- Step 1: No unmatched right vertex is reachable.
  have hno_aug : ∀ y : β, ReachR y → y ∈ MR := by
    intro y hy
    by_contra hy_notMR
    let P : ℕ → Prop := fun n =>
      ∃ (a : Fin (n + 1) → α) (b : Fin n → β) (y' : β),
        IsAltWalk R M n a b ∧ R (a (Fin.last n)) y' ∧ y' ∉ MR
    have hPex : ∃ n, P n := by
      obtain ⟨x, ⟨n, a, b, hw, hlast⟩, hRxy⟩ := hy
      exact ⟨n, a, b, y, hw, hlast.symm ▸ hRxy, hy_notMR⟩
    let n := Nat.find hPex
    have hPn : P n := Nat.find_spec hPex
    have hPmin : ∀ m < n, ¬ P m := fun m hm => Nat.find_min hPex hm
    obtain ⟨a, b, yEnd, hw, hRend, hyEnd_notMR⟩ := hPn
    -- Pairwise distinctness of a
    have ha_inj : Function.Injective a := by
      intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · obtain ⟨m, a', b', hmn, hw', hlast'⟩ := shortcut_altWalk hw hij heq
        exact hPmin m hmn ⟨a', b', yEnd, hw', hlast'.symm ▸ hRend, hyEnd_notMR⟩
      · obtain ⟨m, a', b', hmn, hw', hlast'⟩ := shortcut_altWalk hw hji heq.symm
        exact hPmin m hmn ⟨a', b', yEnd, hw', hlast'.symm ▸ hRend, hyEnd_notMR⟩
    -- Full right sequence bFull : Fin (n + 1) → β
    let bFull : Fin (n + 1) → β := Fin.snoc b yEnd
    have hbFull_castSucc : ∀ i : Fin n, bFull i.castSucc = b i := fun i => by
      simp [bFull]
    have hbFull_last : bFull (Fin.last n) = yEnd := by
      simp [bFull]
    have hRfull : ∀ i : Fin (n + 1), R (a i) (bFull i) := by
      refine Fin.lastCases ?_ ?_
      · simpa [hbFull_last] using hRend
      · intro i
        rw [hbFull_castSucc]
        exact (hw.2 i).1
    -- Pairwise distinctness of bFull
    have hb_inj : Function.Injective bFull := by
      intro i j heq
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j' =>
          rw [hbFull_last, hbFull_castSucc] at heq
          have hjMR : b j' ∈ MR :=
            Finset.mem_image.mpr ⟨(a j'.succ, b j'), (hw.2 j').2, rfl⟩
          exact (hyEnd_notMR (heq ▸ hjMR)).elim
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          rw [hbFull_castSucc, hbFull_last] at heq
          have hiMR : b i' ∈ MR :=
            Finset.mem_image.mpr ⟨(a i'.succ, b i'), (hw.2 i').2, rfl⟩
          exact (hyEnd_notMR (heq.symm ▸ hiMR)).elim
        | cast j' =>
          rw [hbFull_castSucc, hbFull_castSucc] at heq
          have hmem1 := (hw.2 i').2
          have hmem2 := (hw.2 j').2
          have hpEq := hM.2.2 _ hmem1 _ hmem2 heq
          have haEq : a i'.succ = a j'.succ := congrArg Prod.fst hpEq
          have hsEq : i'.succ = j'.succ := ha_inj haEq
          have hij' : i' = j' := Fin.succ_inj.mp hsEq
          rw [hij']
    -- Construct augmented matching M' = (M \ Old) ∪ New
    let Old : Finset (α × β) := Finset.univ.image (fun i : Fin n => (a i.succ, b i))
    let New : Finset (α × β) := Finset.univ.image (fun i : Fin (n + 1) => (a i, bFull i))
    have hOld_sub : Old ⊆ M := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (hw.2 i).2
    have hOld_card : Old.card = n := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j h
        exact Fin.succ_inj.mp (ha_inj (congrArg Prod.fst h))
    have hNew_card : New.card = n + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j h
        exact ha_inj (congrArg Prod.fst h)
    have hdisj_M_New : Disjoint M New := by
      rw [Finset.disjoint_left]
      intro p hpM hpNew
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpNew
      induction i using Fin.cases with
      | zero =>
        exact hw.1 (Finset.mem_image.mpr ⟨(a 0, bFull 0), hpM, rfl⟩)
      | succ k =>
        have hkM := (hw.2 k).2
        have hpEq := hM.2.1 _ hpM _ hkM rfl
        have hbEq : bFull k.succ = b k := congrArg Prod.snd hpEq
        rw [← hbFull_castSucc k] at hbEq
        have hidx := hb_inj hbEq
        have hval : (k.succ : ℕ) = (k.castSucc : ℕ) := congrArg Fin.val hidx
        simp only [Fin.val_succ, Fin.val_castSucc] at hval
        omega
    let M' : Finset (α × β) := (M \ Old) ∪ New
    have hM'_match : IsBipMatching R M' := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_union, Finset.mem_sdiff] at hp
        rcases hp with ⟨hpM, _⟩ | hpNew
        · exact hM.1 p hpM
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpNew
          exact hRfull i
      · intro p hp q hq hfst
        rw [Finset.mem_union, Finset.mem_sdiff] at hp hq
        rcases hp with ⟨hpM, hpNotOld⟩ | hpNew <;> rcases hq with ⟨hqM, hqNotOld⟩ | hqNew
        · exact hM.2.1 p hpM q hqM hfst
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hqNew
          exfalso
          induction i using Fin.cases with
          | zero =>
            exact hw.1 (Finset.mem_image.mpr ⟨p, hpM, hfst⟩)
          | succ k =>
            have hkM := (hw.2 k).2
            have hpEq := hM.2.1 p hpM (a k.succ, b k) hkM hfst
            exact hpNotOld (hpEq ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpNew
          exfalso
          induction i using Fin.cases with
          | zero =>
            exact hw.1 (Finset.mem_image.mpr ⟨q, hqM, hfst.symm⟩)
          | succ k =>
            have hkM := (hw.2 k).2
            have hqEq := hM.2.1 q hqM (a k.succ, b k) hkM hfst.symm
            exact hqNotOld (hqEq ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpNew
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqNew
          have hij : i = j := ha_inj hfst
          rw [hij]
      · intro p hp q hq hsnd
        rw [Finset.mem_union, Finset.mem_sdiff] at hp hq
        rcases hp with ⟨hpM, hpNotOld⟩ | hpNew <;> rcases hq with ⟨hqM, hqNotOld⟩ | hqNew
        · exact hM.2.2 p hpM q hqM hsnd
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hqNew
          exfalso
          induction i using Fin.lastCases with
          | last =>
            dsimp only at hsnd
            rw [hbFull_last] at hsnd
            exact hyEnd_notMR (Finset.mem_image.mpr ⟨p, hpM, hsnd⟩)
          | cast k =>
            dsimp only at hsnd
            rw [hbFull_castSucc] at hsnd
            have hkM := (hw.2 k).2
            have hpEq := hM.2.2 p hpM (a k.succ, b k) hkM hsnd
            exact hpNotOld (hpEq ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpNew
          exfalso
          induction i using Fin.lastCases with
          | last =>
            dsimp only at hsnd
            rw [hbFull_last] at hsnd
            exact hyEnd_notMR (Finset.mem_image.mpr ⟨q, hqM, hsnd.symm⟩)
          | cast k =>
            dsimp only at hsnd
            rw [hbFull_castSucc] at hsnd
            have hkM := (hw.2 k).2
            have hqEq := hM.2.2 q hqM (a k.succ, b k) hkM hsnd.symm
            exact hqNotOld (hqEq ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpNew
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqNew
          have hij : i = j := hb_inj hsnd
          rw [hij]
    have hdisj_sdiff : Disjoint (M \ Old) New :=
      hdisj_M_New.mono_left Finset.sdiff_subset
    have hM'_card : M'.card = M.card + 1 := by
      have hOld_le : Old.card ≤ M.card := Finset.card_le_card hOld_sub
      rw [Finset.card_union_of_disjoint hdisj_sdiff,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hOld_sub, hOld_card, hNew_card]
      omega
    have hle := hmax M' hM'_match
    omega
  -- Step 2: Define the Konig cover (CL, CR).
  let CL : Finset α := Finset.univ.filter (fun x => ¬ ReachL x)
  let CR : Finset β := Finset.univ.filter (fun y => ReachR y)
  refine ⟨CL, CR, ?_, ?_⟩
  · -- Cover property
    intro x y hRxy
    by_cases hx : ReachL x
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨x, hx, hRxy⟩⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  · -- Exact cardinality CL.card + CR.card = M.card
    have hCL_sub_ML : CL ⊆ ML := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_contra hx_notML
      apply hx.2
      exact ⟨0, fun _ => x, Fin.elim0, ⟨hx_notML, fun i => i.elim0⟩, rfl⟩
    have hCR_sub_MR : CR ⊆ MR := by
      intro y hy
      rw [Finset.mem_filter] at hy
      exact hno_aug y hy.2
    have hiff_matched : ∀ p ∈ M, ReachR p.2 ↔ ReachL p.1 := by
      intro p hpM
      constructor
      · rintro ⟨x, ⟨n, a, b, hw, hlast⟩, hRx⟩
        let a' : Fin (n + 2) → α := Fin.snoc a p.1
        let b' : Fin (n + 1) → β := Fin.snoc b p.2
        refine ⟨n + 1, a', b', ⟨?_, ?_⟩, by simp [a']⟩
        · simpa [a'] using hw.1
        · refine Fin.lastCases ?_ ?_
          · have hcs : a' (Fin.last n).castSucc = a (Fin.last n) := by simp [a']
            have hs : a' (Fin.last n).succ = p.1 := by
              rw [Fin.succ_last]
              simp [a']
            have hb : b' (Fin.last n) = p.2 := by simp [b']
            rw [hcs, hs, hb]
            exact ⟨hlast.symm ▸ hRx, hpM⟩
          · intro i
            have hcs : a' i.castSucc.castSucc = a i.castSucc := by simp [a']
            have hs : a' i.castSucc.succ = a i.succ := by
              have hidx : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
              rw [hidx]
              simp only [a', Fin.snoc_castSucc]
            have hb : b' i.castSucc = b i := by simp [b']
            rw [hcs, hs, hb]
            exact hw.2 i
      · intro hx
        exact ⟨p.1, hx, hM.1 p hpM⟩
    let M1 : Finset (α × β) := M.filter (fun p => ¬ ReachL p.1)
    let M2 : Finset (α × β) := M.filter (fun p => ReachR p.2)
    have hCL_card : CL.card = M1.card := by
      refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
      · have hxML : x ∈ ML := hCL_sub_ML hx
        exact Classical.choose (Finset.mem_image.mp hxML)
      · intro x hx
        have hxML : x ∈ ML := hCL_sub_ML hx
        have hspec := Classical.choose_spec (Finset.mem_image.mp hxML)
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hspec.1, hspec.2.symm ▸ hx.2⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        have h1 := (Classical.choose_spec (Finset.mem_image.mp (hCL_sub_ML hx₁))).2
        have h2 := (Classical.choose_spec (Finset.mem_image.mp (hCL_sub_ML hx₂))).2
        rw [← h1, ← h2, hEq]
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hxCL : p.1 ∈ CL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩
        refine ⟨p.1, hxCL, ?_⟩
        have hspec := Classical.choose_spec (Finset.mem_image.mp (hCL_sub_ML hxCL))
        exact hM.2.1 _ hspec.1 p hp.1 hspec.2
    have hCR_card : CR.card = M2.card := by
      refine Finset.card_bij (fun y hy => ?_) ?_ ?_ ?_
      · have hyMR : y ∈ MR := hCR_sub_MR hy
        exact Classical.choose (Finset.mem_image.mp hyMR)
      · intro y hy
        have hyMR : y ∈ MR := hCR_sub_MR hy
        have hspec := Classical.choose_spec (Finset.mem_image.mp hyMR)
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨hspec.1, hspec.2.symm ▸ hy.2⟩
      · intro y₁ hy₁ y₂ hy₂ hEq
        have h1 := (Classical.choose_spec (Finset.mem_image.mp (hCR_sub_MR hy₁))).2
        have h2 := (Classical.choose_spec (Finset.mem_image.mp (hCR_sub_MR hy₂))).2
        rw [← h1, ← h2, hEq]
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hyCR : p.2 ∈ CR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩
        refine ⟨p.2, hyCR, ?_⟩
        have hspec := Classical.choose_spec (Finset.mem_image.mp (hCR_sub_MR hyCR))
        exact hM.2.2 _ hspec.1 p hp.1 hspec.2
    have hM2_eq : M2 = M.filter (fun p => ReachL p.1) := by
      ext p
      simp only [M2, Finset.mem_filter]
      exact and_congr_right (fun hpM => hiff_matched p hpM)
    have hdisj12 : Disjoint M1 (M.filter (fun p => ReachL p.1)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion12 : M1 ∪ M.filter (fun p => ReachL p.1) = M := by
      ext p
      simp only [M1, Finset.mem_union, Finset.mem_filter]
      by_cases h : ReachL p.1 <;> simp [h]
    rw [hCL_card, hCR_card, hM2_eq, ← Finset.card_union_of_disjoint hdisj12, hunion12]
