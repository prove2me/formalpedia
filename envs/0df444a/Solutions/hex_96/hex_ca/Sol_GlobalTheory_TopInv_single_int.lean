-- Prove2me | solution 1 for GlobalTheory.TopInv.single_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:32:52.724259+00:00
-- url     : https://prove2.me/submissions/edf5bdbf-d8de-45ee-812e-79cf1f3f93b9

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace GlobalTheory.TopInv
theorem _root_.solution {N : ℕ} (s i : Fin N) : IntAt P ((Pi.single s 1 : Sp E N) i) := by
  rw [Pi.single_apply]
  split_ifs
  · exact one_mem (intS P)
  · exact zero_mem (intS P)
end GlobalTheory.TopInv
