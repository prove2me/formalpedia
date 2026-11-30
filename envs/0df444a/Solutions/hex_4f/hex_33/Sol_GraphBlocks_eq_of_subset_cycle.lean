-- Prove2me | solution 1 for GraphBlocks.eq_of_subset_cycle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:11:12.514772+00:00
-- url     : https://prove2.me/submissions/7b0c6514-3ac5-46cf-8c70-ef37cd4a6631

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_09.hex_8f.Thm_GraphBlocks_edge_out
public import Theorems.hex_e7.hex_8e.Thm_GraphBlocks_two_nbrs
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
public import Theorems.hex_0a.hex_52.Thm_ErdosRubinTaylor_dIn_cycle
public import Theorems.hex_2e.hex_90.Thm_ErdosRubinTaylor_dIn_eq
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution [Finite V] {S B : Set V} (hS : IsNonseparable G S) (h3 : 3 ≤ S.ncard)
    (hSB : S ⊆ B) (hB : SConn G B) {n : ℕ} (hn : Odd n) (e : G.induce B ≃g cycleGraph n) :
    S = B := by
  classical
  have := Fintype.ofFinite V
  by_contra hne
  obtain ⟨y0, hy0, hy0S⟩ : ∃ y ∈ B, y ∉ S := by
    by_contra h
    push Not at h
    exact hne (Set.Subset.antisymm hSB h)
  obtain ⟨s0, hs0⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by omega)
  obtain ⟨s, hs, y, hyB, hyS, hsy⟩ := edge_out hB hs0 hSB hy0 hy0S
  obtain ⟨u, hu, u', hu', huu', hsu, hsu'⟩ := two_nbrs hS h3 hs
  have h2 : 2 ≤ B.ncard := le_trans (by omega) (Set.ncard_le_ncard hSB (Set.toFinite _))
  have hd := dIn_cycle e hn h2 (hSB hs)
  rw [dIn_eq] at hd
  have : 2 < (univ.filter (fun w => w ∈ B ∧ G.Adj s w)).card := by
    rw [Finset.two_lt_card]
    refine ⟨u, by simp [hSB hu, hsu], u', by simp [hSB hu', hsu'], y, by simp [hyB, hsy],
      huu', fun h => hyS (h ▸ hu), fun h => hyS (h ▸ hu')⟩
  omega
end GraphBlocks
