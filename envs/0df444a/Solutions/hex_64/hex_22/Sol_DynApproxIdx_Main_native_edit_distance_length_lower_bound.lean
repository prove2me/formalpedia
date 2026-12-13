-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_distance_length_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T15:03:53.854232+00:00
-- url     : https://prove2.me/submissions/be007313-82cd-410f-8aa3-0679ca42ad32

import Definitions.hex_31.hex_93.Def_DynApproxIdx_Main_NativeEditLengthSupport

open PMEdits.Main DynApproxIdx.Main.NativeEditLengthSupport

theorem solution : ∀ (P Q : List ℕ), P.length - Q.length ≤ PMEdits.Main.ed P Q := by
  intro P Q
  have stepBound (X Y : ℤ → ℕ) (u v : ℤ × ℤ) (h : IsStep u v) :
      potential v - potential u ≤ (stepCost X Y u v : ℤ) := by
    rcases h with h | h | h <;> subst v <;> simp [potential, stepCost] <;> omega
  have chainBound (X Y : ℤ → ℕ) (A : List (ℤ × ℤ)) :
      ∀ h : List.IsChain IsStep A,
        potential (A.getLastD (0,0)) - potential (A.headD (0,0)) ≤ (pathCost X Y A : ℤ) := by
    induction A using List.twoStepInduction with
    | nil => intro h; simp [potential, pathCost]
    | singleton u => intro h; simp [potential, pathCost]
    | cons_cons u v xs ih ihv =>
        intro h
        have hh := List.isChain_cons_cons.mp h
        have ht := ihv v hh.2
        have he := stepBound X Y u v hh.1
        have hlast : (u :: v :: xs).getLastD (0,0) = (v :: xs).getLastD (0,0) := by
          cases xs <;> simp [List.getLastD]
        rw [hlast]
        simp only [List.headD_cons, pathCost, Int.natCast_add, potential] at *
        omega
  have vhead : ∀ n, (verticalPath n).head? = some (0,0) := by
    intro n; cases n <;> simp [verticalPath]
  have vchain : ∀ n, List.IsChain IsStep (verticalPath n) := by
    intro n
    induction n with
    | zero => simp [verticalPath, List.IsChain.singleton]
    | succ n ih =>
        rw [verticalPath]
        apply List.IsChain.cons
        · rw [List.isChain_map]
          apply List.IsChain.imp (l := verticalPath n) ?_ ih
          intro a b hab
          rcases hab with hab | hab | hab
          · subst b; exact Or.inl (by ext <;> simp)
          · subst b; exact Or.inr (Or.inl (by ext <;> simp))
          · subst b; exact Or.inr (Or.inr (by ext <;> simp))
        · intro y hy
          simp [vhead] at hy
          rcases hy with rfl
          exact Or.inr (Or.inl (by ext <;> simp))
  have alignHead : ∀ m n, (alignmentPath m n).head? = some (0,0) := by
    intro m n
    cases m with
    | zero => exact vhead n
    | succ m => simp [alignmentPath]
  have alignChain : ∀ m n, List.IsChain IsStep (alignmentPath m n) := by
    intro m
    induction m with
    | zero => intro n; exact vchain n
    | succ m ih =>
        intro n
        rw [alignmentPath]
        apply List.IsChain.cons
        · rw [List.isChain_map]
          apply List.IsChain.imp (l := alignmentPath m n) ?_ (ih n)
          intro a b hab
          rcases hab with hab | hab | hab
          · subst b; exact Or.inl (by ext <;> simp)
          · subst b; exact Or.inr (Or.inl (by ext <;> simp))
          · subst b; exact Or.inr (Or.inr (by ext <;> simp))
        · intro y hy
          simp [alignHead] at hy
          rcases hy with rfl
          exact Or.inl (by ext <;> simp)
  have verticalLast : ∀ n, (verticalPath n).getLast? = some (0, (n : ℤ)) := by
    intro n; induction n with
    | zero => simp [verticalPath]
    | succ n ih =>
        rw [verticalPath, List.getLast?_cons, List.getLast?_map, ih]
        rfl
  have alignLast : ∀ m n, (alignmentPath m n).getLast? = some ((m : ℤ), (n : ℤ)) := by
    intro m
    induction m with
    | zero => intro n; exact verticalLast n
    | succ m ih =>
        intro n
        rw [alignmentPath, List.getLast?_cons, List.getLast?_map, ih n]
        rfl
  have pathAlignment (m n : ℕ) : IsAlignment 0 (m : ℤ) 0 (n : ℤ) (alignmentPath m n) :=
    ⟨alignHead m n, alignLast m n, alignChain m n⟩
  have pathCostEq (X Y : ℤ → ℕ) : ∀ A, pathCost X Y A = alnCost X Y A := by
    intro A
    induction A using List.twoStepInduction with
    | nil => simp [pathCost, alnCost, PMEdits.Main.edges]
    | singleton u => simp [pathCost, alnCost, PMEdits.Main.edges]
    | cons_cons u v xs ih ihv =>
        simp [pathCost, alnCost, PMEdits.Main.edges, ihv v]
  classical
  let S : Set ℕ := {cost | ∃ A, IsAlignment 0 (P.length : ℤ) 0 (Q.length : ℤ) A ∧ alnCost (chars P) (chars Q) A = cost}
  have hS : S.Nonempty := by
    refine ⟨alnCost (chars P) (chars Q) (alignmentPath P.length Q.length), ?_⟩
    exact ⟨alignmentPath P.length Q.length, pathAlignment P.length Q.length, rfl⟩
  rw [show ed P Q = sInf S by rfl, Nat.sInf_def hS]
  have hbound : ∀ cost ∈ S, P.length - Q.length ≤ cost := by
    intro cost hc
    rcases hc with ⟨A, hA, hcost⟩
    rcases hA with ⟨hstart, hend, hchain⟩
    have hpath := chainBound (chars P) (chars Q) A hchain
    rw [← pathCostEq] at hcost
    have hhead : A.headD (0,0) = (0,0) := by
      cases A with
      | nil => simp [List.head?] at hstart
      | cons a xs => simpa [List.headD] using hstart
    have hlast : A.getLastD (0,0) = ((P.length : ℤ), (Q.length : ℤ)) := by
      cases A with
      | nil => simp [List.getLast?] at hend
      | cons a xs =>
          have hne : (a :: xs : List (ℤ × ℤ)) ≠ [] := by simp
          have hend' : (a :: xs).getLast hne = ((P.length : ℤ), (Q.length : ℤ)) := by
            have := hend
            rw [List.getLast?_eq_some_getLast hne] at this
            exact Option.some.inj this
          simpa [List.getLastD] using hend'
    rw [hhead, hlast] at hpath
    simp [potential] at hpath
    rw [← hcost]
    omega
  change P.length - Q.length ≤ Nat.find hS
  exact hbound _ (Nat.find_spec hS)
