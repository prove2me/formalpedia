-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxb.fb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:23:20.222655+00:00
-- url     : https://prove2.me/submissions/c98840d2-f18a-4431-9809-eaaf4a585625

import Definitions.hex_35.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ContractLeftMap
import Definitions.hex_b8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_ToLinSmulOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxb
open PositivityTheory.RgBcC
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxb
theorem _root_.solution (A : Finset (Md n)) : ∃ w : Fin A.card → (Md n → ℂ), fb n A = ExteriorAlgebra.ιMulti ℂ A.card w :=
  ⟨_, by rw [fb, ExteriorAlgebra.basis_apply]⟩
end PositivityTheory.RgBcC.Cxb
