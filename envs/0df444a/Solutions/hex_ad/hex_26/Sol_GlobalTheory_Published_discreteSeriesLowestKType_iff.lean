-- Prove2me | solution 1 for GlobalTheory.Published.discreteSeriesLowestKType_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:47:53.961417+00:00
-- url     : https://prove2.me/submissions/2cbfb7aa-a69d-4c78-a22b-bcb70a9d4393

import Mathlib
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesLowestKTypeOfClassification
import Theorems.hex_f3.hex_6b.Thm_GlobalTheory_Published_isKTypeOf_lowKSub_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution :
    DiscreteSeriesLowestKType ↔ GlobalTheory.Dec.LowKMultOne ∧ DiscreteSeriesUpqUnique := by
  constructor
  · intro h
    refine ⟨?_, fun n ε lam hp => (h n ε lam hp).2⟩
    intro n ε lam H _ _ σ hp hds S S' hS hS'
    exact (isKTypeOf_lowKSub_iff.1 ((h n ε lam hp).1 H σ hds)).unique hS hS'
  · rintro ⟨hm, hu⟩ n ε lam hp
    refine ⟨fun H _ _ σ hds => ?_, hu n ε lam hp⟩
    obtain ⟨S, hS⟩ := hds.2.2.2.2.2.1
    exact isKTypeOf_lowKSub_iff.2 ⟨S, hS, fun S' hS' => hm n ε lam H σ hp hds S' S hS' hS⟩
end GlobalTheory.Published
