-- Prove2me | solution 1 for GlobalTheory.WeylLatDualProof.fockQRight_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:10:24.861021+00:00
-- url     : https://prove2.me/submissions/aa215b26-be37-4508-a799-291bb1ee7689

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_44.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualBasesColProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualProof
namespace GlobalTheory.WeylLatDualProof
theorem _root_.solution {σ : Type} (f g : MvPolynomial σ ℚ) : fockQRight f g = Formalism.GradedWeylDivisibility.fockQ f g := rfl
end GlobalTheory.WeylLatDualProof
