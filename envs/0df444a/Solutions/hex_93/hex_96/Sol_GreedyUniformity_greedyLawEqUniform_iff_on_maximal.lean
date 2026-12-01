-- Prove2me | solution 1 for GreedyUniformity.greedyLawEqUniform_iff_on_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:54:52.428996+00:00
-- url     : https://prove2.me/submissions/2645a722-e682-430e-9b16-ee11aa22259a

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_4e.hex_7d.Thm_GreedyUniformity_fibreCount_eq_zero_of_not_maximal

attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) :
    GreedyLawEqUniform G ↔
      ∀ I : Finset V, IsMaximalIndependent G I →
        greedyProb G I =
          1 / ((maximalIndependentSets G).card : ℚ) := by
  constructor
  · intro h I hI
    simpa [uniformProb, hI] using h I
  · intro h I
    by_cases hI : IsMaximalIndependent G I
    · simpa [uniformProb, hI] using h I hI
    · simp [greedyProb, uniformProb, hI,
        fibreCount_eq_zero_of_not_maximal G hI]
end GreedyUniformity
