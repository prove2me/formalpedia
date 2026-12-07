-- Prove2me | solution 2 for FRI_State_empty_transcript
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:26:05.639914+00:00
-- url     : https://prove2.me/submissions/92e78cc4-3cbb-4a54-9557-15242909a632

import Definitions.hex_d6.hex_97.Def_SimpleRbrFri_QuerySoundness
import Definitions.hex_61.hex_26.Def_SimpleRbrFri_Soundness
set_option autoImplicit true
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
  [MeasurableSpace F] [DiscreteMeasurableSpace F]
omit [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
theorem solution (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P) :
    FRI_State P f_0 bound T 0 ↔ f_0 ∈ (FRI_code P 0).carrier := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
