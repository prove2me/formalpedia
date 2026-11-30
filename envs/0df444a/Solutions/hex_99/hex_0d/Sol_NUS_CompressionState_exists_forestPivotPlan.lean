-- Prove2me | solution 1 for NUS.CompressionState.exists_forestPivotPlan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:18.140111+00:00
-- url     : https://prove2.me/submissions/84d994eb-7ee8-4187-9512-88225579568b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_eb.hex_c3.Thm_NUS_CompressionState_exists_pivot_of_unitGraph_adj
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_53.hex_81.Thm_NUS_bounded_radius_contraction
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace CompressionState
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (R : ℤ)
    [DecidableRel (st.unitGraph R).Adj] (f : ℕ)
    (hf : (Finset.univ.filter fun v : V =>
      ∀ w, ¬(st.unitGraph R).Adj (some v) w).card ≤ f) :
    ∃ F : SimpleGraph (Option V), F ≤ st.unitGraph R ∧ F.IsAcyclic ∧
      2 * Nat.card {c : F.ConnectedComponent // (none : Option V) ∉ c.supp} ≤
        Fintype.card V + f ∧
      ∃ plan : ForestPivotPlan st R,
        2 * Fintype.card {v : V // plan.parent v = none} ≤ Fintype.card V + f := by
  classical
  obtain ⟨F, hFG, hacyc, hdiam, hroot, hcount, hdata⟩ :=
    bounded_radius_contraction (st.unitGraph R) f hf
  obtain ⟨par, rk, hadj, hdec, hrank, hrootcount⟩ := hdata
  let liveParent : V → Option (Option V) := fun v => par (some v)
  have hpivot : ∀ v y, liveParent v = some y →
      ∃ (r : Fin n → ℤ) (hr : r ∈ S.colLat P)
          (pivParent : Option {u : V // u ≠ v}),
        st.basis.repr (Submodule.Quotient.mk r) (Sum.inr v) = 1 ∧
        (∀ u : {u : V // u ≠ v},
          st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u.1) =
            if pivParent = some u then -1 else 0) ∧
        Option.map Subtype.val pivParent = y ∧
        (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R := by
    intro v y hpar
    have hne : some v ≠ y := by
      intro e
      have hd := hdec (some v) y hpar
      rw [e] at hd
      exact (Nat.lt_irrefl _ hd)
    have hFy : F.Adj (some v) y := (hadj (some v) y).mpr ⟨hne, Or.inl hpar⟩
    exact st.exists_pivot_of_unitGraph_adj v y (hFG hFy)
  let plan : ForestPivotPlan st R :=
    { parent := liveParent
      rank := rk
      decreases := fun v y h => hdec (some v) y h
      rank_le_three := hrank
      pivotData := hpivot }
  refine ⟨F, hFG, hacyc, hcount, plan, ?_⟩
  rw [Fintype.card_subtype]
  simpa [plan, liveParent] using hrootcount
end CompressionState
end NUS
