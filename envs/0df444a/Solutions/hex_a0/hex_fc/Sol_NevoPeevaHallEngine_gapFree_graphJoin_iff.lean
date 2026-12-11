-- Prove2me | solution 1 for NevoPeevaHallEngine.gapFree_graphJoin_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:56:58.392537+00:00
-- url     : https://prove2.me/submissions/ddbb1c93-28a7-45b7-886e-957fd3b3f494

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution {n1 n2 : Nat} (G1 : SimpleGraph n1) (G2 : SimpleGraph n2) :
    IsGapFree (graphJoin G1 G2) ↔ IsGapFree G1 ∧ IsGapFree G2 := by
  constructor
  · intro hgf
    constructor
    · intro u1 v1 u2 v2 he1 he2 h12 h14 h32 h34
      let u1' : Fin (n1 + n2) := ⟨u1.val, Nat.lt_of_lt_of_le u1.isLt (Nat.le_add_right _ _)⟩
      let v1' : Fin (n1 + n2) := ⟨v1.val, Nat.lt_of_lt_of_le v1.isLt (Nat.le_add_right _ _)⟩
      let u2' : Fin (n1 + n2) := ⟨u2.val, Nat.lt_of_lt_of_le u2.isLt (Nat.le_add_right _ _)⟩
      let v2' : Fin (n1 + n2) := ⟨v2.val, Nat.lt_of_lt_of_le v2.isLt (Nat.le_add_right _ _)⟩
      have ha1 : (graphJoin G1 G2).adj u1' v1' = true := by simp [graphJoin, u1', v1', u1.isLt, v1.isLt, he1]
      have ha2 : (graphJoin G1 G2).adj u2' v2' = true := by simp [graphJoin, u2', v2', u2.isLt, v2.isLt, he2]
      have hn12 : u1' ≠ u2' := fun h => h12 (Fin.ext (by have hv : u1'.val = u2'.val := congrArg Fin.val h; exact hv))
      have hn14 : u1' ≠ v2' := fun h => h14 (Fin.ext (by have hv : u1'.val = v2'.val := congrArg Fin.val h; exact hv))
      have hn32 : v1' ≠ u2' := fun h => h32 (Fin.ext (by have hv : v1'.val = u2'.val := congrArg Fin.val h; exact hv))
      have hn34 : v1' ≠ v2' := fun h => h34 (Fin.ext (by have hv : v1'.val = v2'.val := congrArg Fin.val h; exact hv))
      have hres := hgf u1' v1' u2' v2' ha1 ha2 hn12 hn14 hn32 hn34
      simp only [graphJoin, u1', v1', u2', v2', u1.isLt, v1.isLt, u2.isLt, v2.isLt, dite_true] at hres
      exact hres
    · intro u1 v1 u2 v2 he1 he2 h12 h14 h32 h34
      let u1' : Fin (n1 + n2) := ⟨n1 + u1.val, Nat.add_lt_add_left u1.isLt n1⟩
      let v1' : Fin (n1 + n2) := ⟨n1 + v1.val, Nat.add_lt_add_left v1.isLt n1⟩
      let u2' : Fin (n1 + n2) := ⟨n1 + u2.val, Nat.add_lt_add_left u2.isLt n1⟩
      let v2' : Fin (n1 + n2) := ⟨n1 + v2.val, Nat.add_lt_add_left v2.isLt n1⟩
      have hu1' : ¬(u1'.val < n1) := by dsimp [u1']; omega
      have hv1' : ¬(v1'.val < n1) := by dsimp [v1']; omega
      have hu2' : ¬(u2'.val < n1) := by dsimp [u2']; omega
      have hv2' : ¬(v2'.val < n1) := by dsimp [v2']; omega
      have ha1 : (graphJoin G1 G2).adj u1' v1' = true := by
        simp only [graphJoin, hu1', hv1', dite_false]
        simpa [u1', v1', Nat.add_sub_cancel_left] using he1
      have ha2 : (graphJoin G1 G2).adj u2' v2' = true := by
        simp only [graphJoin, hu2', hv2', dite_false]
        simpa [u2', v2', Nat.add_sub_cancel_left] using he2
      have hn12 : u1' ≠ u2' := fun h => h12 (Fin.ext (by have := congrArg Fin.val h; dsimp [u1', u2'] at this; omega))
      have hn14 : u1' ≠ v2' := fun h => h14 (Fin.ext (by have := congrArg Fin.val h; dsimp [u1', v2'] at this; omega))
      have hn32 : v1' ≠ u2' := fun h => h32 (Fin.ext (by have := congrArg Fin.val h; dsimp [v1', u2'] at this; omega))
      have hn34 : v1' ≠ v2' := fun h => h34 (Fin.ext (by have := congrArg Fin.val h; dsimp [v1', v2'] at this; omega))
      have hres := hgf u1' v1' u2' v2' ha1 ha2 hn12 hn14 hn32 hn34
      simp only [graphJoin, hu1', hv1', hu2', hv2', dite_false, u1', v1', u2', v2', Nat.add_sub_cancel_left] at hres
      exact hres
  · rintro ⟨hg1, hg2⟩ u1 v1 u2 v2 he1 he2 h12 h14 h32 h34
    if hu1 : u1.val < n1 then
      if hv1 : v1.val < n1 then
        if hu2 : u2.val < n1 then
          if hv2 : v2.val < n1 then
            simp only [graphJoin, hu1, hv1, hu2, hv2, dite_true] at he1 he2 ⊢
            exact hg1 ⟨u1.val, hu1⟩ ⟨v1.val, hv1⟩ ⟨u2.val, hu2⟩ ⟨v2.val, hv2⟩ he1 he2
              (fun h => h12 (Fin.ext (by have hv : (⟨u1.val, hu1⟩ : Fin n1).val = (⟨u2.val, hu2⟩ : Fin n1).val := congrArg Fin.val h; exact hv)))
              (fun h => h14 (Fin.ext (by have hv : (⟨u1.val, hu1⟩ : Fin n1).val = (⟨v2.val, hv2⟩ : Fin n1).val := congrArg Fin.val h; exact hv)))
              (fun h => h32 (Fin.ext (by have hv : (⟨v1.val, hv1⟩ : Fin n1).val = (⟨u2.val, hu2⟩ : Fin n1).val := congrArg Fin.val h; exact hv)))
              (fun h => h34 (Fin.ext (by have hv : (⟨v1.val, hv1⟩ : Fin n1).val = (⟨v2.val, hv2⟩ : Fin n1).val := congrArg Fin.val h; exact hv)))
          else exact Or.inr (Or.inl (by simp [graphJoin, hu1, hv2]))
        else exact Or.inl (by simp [graphJoin, hu1, hu2])
      else
        if hu2 : u2.val < n1 then exact Or.inr (Or.inr (Or.inl (by simp [graphJoin, hv1, hu2])))
        else exact Or.inl (by simp [graphJoin, hu1, hu2])
    else
      if hu2 : u2.val < n1 then exact Or.inl (by simp [graphJoin, hu1, hu2])
      else
        if hv2 : v2.val < n1 then exact Or.inr (Or.inl (by simp [graphJoin, hu1, hv2]))
        else
          if hv1 : v1.val < n1 then exact Or.inr (Or.inr (Or.inl (by simp [graphJoin, hv1, hu2])))
          else
            simp only [graphJoin, hu1, hv1, hu2, hv2, dite_false] at he1 he2 ⊢
            exact hg2 ⟨u1.val - n1, by omega⟩ ⟨v1.val - n1, by omega⟩
                      ⟨u2.val - n1, by omega⟩ ⟨v2.val - n1, by omega⟩ he1 he2
              (fun h => h12 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (fun h => h14 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (fun h => h32 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (fun h => h34 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
