-- Prove2me | solution 1 for ErdosRubinTaylor.not_two_col_cycle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:12:57.259483+00:00
-- url     : https://prove2.me/submissions/2b3511bf-2d6a-45d2-9e40-355f819c8609

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Theorems.hex_8d.hex_a0.Thm_ErdosRubinTaylor_ncard_eq_of_iso

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V]
omit [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution [Finite V] {T : Set V} {n : ℕ} (e : G.induce T ≃g cycleGraph n) (hn : Odd n)
    (h2 : 2 ≤ T.ncard) (f : V → ℕ) (hf1 : ∀ v ∈ T, f v ∈ ({0, 1} : Finset ℕ))
    (hf2 : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → f u ≠ f v) : False := by
  have hcard := ncard_eq_of_iso e
  have hcol : (cycleGraph n).Colorable 2 := by
    refine ⟨Coloring.mk (fun i => ⟨f (e.symm i).1, ?_⟩) ?_⟩
    · have := hf1 _ (e.symm i).2
      simp only [mem_insert, mem_singleton] at this
      omega
    · intro i j hij heq
      have hadj : (G.induce T).Adj (e.symm i) (e.symm j) := e.symm.map_adj_iff.2 hij
      exact hf2 _ (e.symm i).2 _ (e.symm j).2 hadj (congrArg Fin.val heq)
  have h3 := chromaticNumber_cycleGraph_of_odd n (by omega) hn
  have := hcol.chromaticNumber_le
  rw [h3] at this
  exact absurd this (by decide)
end ErdosRubinTaylor
