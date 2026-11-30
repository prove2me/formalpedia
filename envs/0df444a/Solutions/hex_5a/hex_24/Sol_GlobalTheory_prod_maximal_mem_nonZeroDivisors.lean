-- Prove2me | solution 1 for GlobalTheory.prod_maximal_mem_nonZeroDivisors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:30:00.107059+00:00
-- url     : https://prove2.me/submissions/fc79c044-88db-4162-a58c-8f03156e0e5f

import Mathlib
import Definitions.hex_9c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DegreeCountMaximalIdealGeneratesProductStatement
import Definitions.hex_87.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormalDeformationPowerSeriesSolutionStatement
import Definitions.hex_01.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearSystemMaximalDegreeFactorizationStatement
import Definitions.hex_5b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialiseGenericSolutionAlmostAllPointsStatement
import Definitions.hex_cd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FunctionFieldClassGroupPowers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A]
    {I : Type} [Fintype I] (Q : I → Ideal A) (hQ : ∀ i, (Q i).IsMaximal)
    (P₀ : Ideal A) (hP₀ : P₀.IsMaximal) (h₀ : P₀ ≠ ⊥) :
    (∏ i, Q i) ∈ nonZeroDivisors (Ideal A) := by
  refine prod_mem fun i _ => mem_nonZeroDivisors_of_ne_zero ?_
  intro hi
  have hb : (⊥ : Ideal A).IsMaximal := by
    have := hQ i
    rwa [hi] at this
  exact h₀ (hb.eq_of_le hP₀.ne_top bot_le).symm
end GlobalTheory
