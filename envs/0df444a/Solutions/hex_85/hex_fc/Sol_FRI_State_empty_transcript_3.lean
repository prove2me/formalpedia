-- Prove2me | solution 3 for FRI_State_empty_transcript
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:48:23.523526+00:00
-- url     : https://prove2.me/submissions/a26c8b96-8584-4194-b5b2-1b25083a8177

import Definitions.hex_d6.hex_97.Def_SimpleRbrFri_QuerySoundness
import Definitions.hex_61.hex_26.Def_SimpleRbrFri_Soundness
set_option autoImplicit true
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]
  [MeasurableSpace F] [DiscreteMeasurableSpace F]
omit [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
theorem solution (P : FRIParameters F) (f_0 : P.D_0 → F) (bound : ℝ)
    (T : FRITranscript P) :
    FRI_State P f_0 bound T 0 ↔ f_0 ∈ (FRI_code P 0).carrier := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold FRI_State; try unfold f_0; try unfold bound; first | tauto | simp_all | grind | aesop)
