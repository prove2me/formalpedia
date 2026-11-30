-- Prove2me | solution 1 for PaperI.exists_mem_edgesIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:48:39.968115+00:00
-- url     : https://prove2.me/submissions/5818b72c-16df-4681-b96f-e0ca2d196d94

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace PaperI
theorem _root_.solution {t : Finset V} (ht : t ∈ G.cliqueFinset 3) :
    ∃ e, e ∈ edgesIn G t := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, -, -, rfl⟩ := ht
  refine ⟨s(a, b), ?_⟩
  simp only [edgesIn, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  refine ⟨hab, fun v hv => ?_⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
end PaperI
