-- Prove2me | solution 1 for GlobalTheory.Published.discreteSeriesUpqUnique_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:01.821048+00:00
-- url     : https://prove2.me/submissions/f3607dd7-a5aa-4e0d-b63d-3bc6ed90a525

import Mathlib
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36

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
theorem _root_.solution : DiscreteSeriesUpqUnique ↔ GlobalTheory.Dec.DSUnique :=
  ⟨fun h n ε lam H _ _ σ H' _ _ σ' hl hσ hσ' => h n ε lam hl H H' σ σ' hσ hσ',
    fun h n ε lam hl H H' _ _ _ _ σ σ' hσ hσ' => h n ε lam H σ H' σ' hl hσ hσ'⟩
end GlobalTheory.Published
