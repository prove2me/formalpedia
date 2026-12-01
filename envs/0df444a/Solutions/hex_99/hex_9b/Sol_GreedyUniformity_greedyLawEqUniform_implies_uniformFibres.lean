-- Prove2me | solution 1 for GreedyUniformity.greedyLawEqUniform_implies_uniformFibres
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:53:15.150358+00:00
-- url     : https://prove2.me/submissions/58dd630d-2f23-40ca-800d-282eca6009b2

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_94.hex_98.Thm_GreedyUniformity_vertexOrders_card_pos
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V)
    (hL : GreedyLawEqUniform G) :
    UniformFibres G := by
  classical
  intro I J hI hJ
  have hu : uniformProb G I = uniformProb G J := by
    simp [uniformProb, hI, hJ]
  have hg : greedyProb G I = greedyProb G J :=
    (hL I).trans (hu.trans (hL J).symm)
  rw [greedyProb, greedyProb] at hg
  have hnQ : ((vertexOrders (V := V)).card : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (vertexOrders_card_pos (V := V)))
  have hc :
      (fibreCount G I : ℚ) = (fibreCount G J : ℚ) :=
    (div_left_inj' hnQ).1 hg
  exact_mod_cast hc
end GreedyUniformity
