-- Prove2me | solution 1 for GlobalTheory.LastSteps.redP_det_add_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:52:46.107082+00:00
-- url     : https://prove2.me/submissions/a5570b85-e883-4085-9f01-3af959fc3d3c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_26.hex_32.Thm_GlobalTheory_LastSteps_intAt_add_q
import Theorems.hex_a8.hex_8b.Thm_GlobalTheory_LastSteps_redP_add_q
import Theorems.hex_01.hex_8f.Thm_GlobalTheory_TopStep_det_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.LastSteps
theorem _root_.solution {n : ℕ} {A Z : Fin n → Fin n → E} (hA : ∀ i j, IntAt P (A i j)) (hZ : ∀ i j, IntAt P (Z i j)) :
    redP P (Matrix.det (Matrix.of fun i j => A i j + (qOf P : E) * Z i j)) = redP P (Matrix.det (Matrix.of fun i j => A i j)) := by
  rw [(det_int (A := Matrix.of fun i j => A i j + (qOf P : E) * Z i j) fun i j => (intAt_add_q (hZ i j)).2 (hA i j)).2,
    (det_int (A := Matrix.of fun i j => A i j) hA).2]
  congr 1
  ext i j
  exact redP_add_q (hZ i j)
end GlobalTheory.LastSteps
