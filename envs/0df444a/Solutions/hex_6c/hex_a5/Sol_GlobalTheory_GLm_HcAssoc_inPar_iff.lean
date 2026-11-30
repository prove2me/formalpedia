-- Prove2me | solution 1 for GlobalTheory.GLm.HcAssoc.inPar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:56:25.888036+00:00
-- url     : https://prove2.me/submissions/9c07c9da-fb59-4863-b3e0-c4d12a9e4a51

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.HcAssoc
theorem _root_.solution {a n : ℕ} (M : Mt g n) :
    InPar a M ↔ ∀ i j : ℕ, i < n → j < a → a ≤ i → entN M i j = 0 := by
  constructor
  · intro h i j hi hj hai
    have hjn : j < n := by omega
    unfold InPar at h
    unfold entN
    rw [dif_pos ⟨hi, hjn⟩]
    exact h ⟨i, hi⟩ ⟨j, hjn⟩ hj hai
  · intro h
    unfold InPar
    intro i j hj hai
    have := h i j i.2 hj hai
    unfold entN at this
    rwa [dif_pos ⟨i.2, j.2⟩] at this
end GlobalTheory.GLm.HcAssoc
