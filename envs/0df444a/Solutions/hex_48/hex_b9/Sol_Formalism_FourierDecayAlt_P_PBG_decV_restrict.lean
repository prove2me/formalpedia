-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.decV_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:41:28.839899+00:00
-- url     : https://prove2.me/submissions/3d100332-8abc-40bf-8265-c386d6398bbb

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {n : ℕ} {x : Wd.Ix (Fin (n + 1)) → B.Mat k ρ → (Wq →L[ℂ] Wp)} (hx : DecV x) (e : Fin 2) :
    DecV (fun e' : Wd.Ix (Fin n) => x (Fin.cons e e')) := fun _ => hx _
end Formalism.FourierDecayAlt.P.PBG
