-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.LiftEntry.esI_ne_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:26:28.051478+00:00
-- url     : https://prove2.me/submissions/22b8486d-ec76-454a-b228-d1c6f08b0b69

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroupStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowIsometryEntriesInModelCoordinatesStatement
import Definitions.hex_7c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralUnipotentLiftEntry
import Theorems.hex_1f.hex_60.Thm_GlobalTheory_SnMass_VolN_LiftEntry_eI_ne_esI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.LiftEntry
namespace GlobalTheory.SnMass.VolN.LiftEntry
theorem _root_.solution {k r : ℕ} (a b : Fin r) : esI k r a ≠ eI k r b := (eI_ne_esI b a).symm
end GlobalTheory.SnMass.VolN.LiftEntry
