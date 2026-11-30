-- Prove2me | solution 1 for DirichletBridge.spectralDirichletCountingFunction_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:00.386972+00:00
-- url     : https://prove2.me/submissions/3d875b8c-c9eb-4e30-8b7b-8bdae188cf09

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_5e.hex_a1.Thm_DirichletBridge_spectralDirichletEigenvalue_pos

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Filter
open scoped Topology
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {E : ℝ} (hE : E ≤ 0) :
    spectralDirichletCountingFunction Ω hbdd E = 0 := by
  have hset : countingSet (spectralDirichletEigenvalue Ω hbdd) E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact (not_lt_of_ge (hj.2.trans hE))
      (spectralDirichletEigenvalue_pos Ω hopen hne hbdd hj.1)
  simp only [spectralDirichletCountingFunction, count, hset, Set.ncard_empty]
end DirichletBridge
