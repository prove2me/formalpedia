-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentSetsContaining_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:58:02.430008+00:00
-- url     : https://prove2.me/submissions/eb5e73cf-fdfc-47bd-8806-0fc8a04ace9d

module
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) (y : V) :
    (maximalIndependentSetsContaining G y).Nonempty := by
  classical
  have hsingle : IsIndependent G ({y} : Finset V) := by
    intro a ha b hb hab
    simp only [Finset.mem_singleton] at ha hb
    subst a
    subst b
    exact G.irrefl hab
  obtain ⟨I, hIM, hsub⟩ :=
    exists_maximalIndependentOn_superset G
      (S := (Finset.univ : Finset V)) (J := ({y} : Finset V))
      (by simp) hsingle
  refine ⟨I, (mem_maximalIndependentSetsContaining_iff G).2 ⟨hIM, ?_⟩⟩
  exact hsub (by simp)
end GreedyUniformity
