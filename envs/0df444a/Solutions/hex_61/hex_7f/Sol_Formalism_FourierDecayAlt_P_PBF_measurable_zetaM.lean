-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.measurable_zetaM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:43:24.700161+00:00
-- url     : https://prove2.me/submissions/ae5a7fc3-ecbc-4918-9584-353b2ee58c73

import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_df.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellInversePair
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
import Theorems.hex_15.hex_3d.Thm_Formalism_FourierDecayAlt_P_PBH_continuous_zetaL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.JCx2
open scoped ENNReal NNReal Matrix
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) :
    Measurable fun g : Mt k r => Q.zetaL k r Bs.z Bs.z' (Fin.last r) (Matrix.of g) :=
  (Formalism.FourierDecayAlt.P.PBH.continuous_zetaL r Bs.z Bs.z').measurable
end Formalism.FourierDecayAlt.P.PBF
