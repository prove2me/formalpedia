-- Prove2me | solution 1 for GlobalTheory.GLm.Stages.inMir_of_inR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:14:18.400748+00:00
-- url     : https://prove2.me/submissions/a9cd670b-1310-44c7-a716-4dfaff596378

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
import Theorems.hex_19.hex_46.Thm_GlobalTheory_GLm_Stages_inR_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Stages
theorem _root_.solution {i n : ℕ} (h : i < n) {M : Mt g n} (hM : InR i M) : InMir M := fun a b ha =>
  (inR_iff M).1 hM a b (by omega) (by omega)
end GlobalTheory.GLm.Stages
