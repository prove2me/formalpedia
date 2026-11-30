-- Prove2me | solution 1 for GlobalTheory.T.ringHom_tilt_map_tiltFrobeniusIntegerPower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:40:50.165263+00:00
-- url     : https://prove2.me/submissions/909af149-3b3c-41b3-815e-0b20b5f686ed

import Mathlib
import Definitions.hex_e8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomTiltMapTiltFrobeniusIntegerPower
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_7f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomTiltMapTiltFrobeniusIntegerPowerStatement
import Theorems.hex_67.hex_e5.Thm_GlobalTheory_PSer_map_pw_eq_pw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (F : Type) [NormedField F] [CharP F l] [PerfectRing F l]
    (ι : Fl l →+* F) (k : ℤ) (x : Fl l), ι (GlobalTheory.PSer.pw k x) = GlobalTheory.PMonE.pw l k (ι x) := by
  first | exact @GlobalTheory.PSer.map_pw_eq_pw | exact GlobalTheory.PSer.map_pw_eq_pw | (intros; apply GlobalTheory.PSer.map_pw_eq_pw <;> assumption)
end _root_.GlobalTheory.T
