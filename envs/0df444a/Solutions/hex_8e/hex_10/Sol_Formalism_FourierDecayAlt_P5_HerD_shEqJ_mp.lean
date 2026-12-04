-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerD.shEqJ_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:54:50.929466+00:00
-- url     : https://prove2.me/submissions/64a9b9e4-f2d2-4f81-aa7b-dafc8cf33d15

import Definitions.hex_f9.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueSquareIntegrablePositiveRank
import Definitions.hex_04.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivCombCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
variable {r : ℕ}
namespace Formalism.FourierDecayAlt.P5.HerD
theorem _root_.solution (i j : Fin (r + 1)) (jl : Fin (r - i + 1)) (hjl : jl.val + i.val = j.val) : MeasurePreserving (shEqJ i j jl hjl) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℂ) (shIdxJ i j jl hjl)
end Formalism.FourierDecayAlt.P5.HerD
