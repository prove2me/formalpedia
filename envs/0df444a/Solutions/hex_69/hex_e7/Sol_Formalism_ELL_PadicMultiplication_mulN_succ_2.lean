-- Prove2me | solution 2 for Formalism.ELL.PadicMultiplication.mulN_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:55.274843+00:00
-- url     : https://prove2.me/submissions/c0b79e19-9ef4-4054-b933-8c1276e35601

import Definitions.hex_b6.hex_ff.Def_Formalism_EllipticTorsion_Statement
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_c0.hex_26.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_PadicMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
universe u
open Formalism Formalism.ELL Formalism.ELL.PadicMultiplication
open Formalism.G Formalism.G.LogP
variable {R : Type*} [CommRing R]
theorem solution (F : FormalGroup R) (m : ℕ) :
    mulN F (m + 1) = MvPowerSeries.subst
      (![mulN F m, PowerSeries.X] : Fin 2 → MvPowerSeries Unit R) F.toPowerSeries := by 
  rfl
