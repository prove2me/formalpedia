-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.Comp0.gpos_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:17.637573+00:00
-- url     : https://prove2.me/submissions/81318b4d-5f5c-4c2a-a3ce-2e3381a0ec31

import Definitions.hex_b3.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpR
import Definitions.hex_3c.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFOpOKMulGPf
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralCompositionZero
import Theorems.hex_bc.hex_e5.Thm_Formalism_FourierDecayAlt_P_DifferentialOperatorClasses_gf_cont
import Theorems.hex_46.hex_7d.Thm_Formalism_FourierDecayAlt_P_PositiveOrbitOpen_gf_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutSE.Comp0
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutSE.Comp0
theorem _root_.solution (D : B.RealPlaceData k r Wp Wq) : IsOpen {g : B.Mat k r | 0 < Gf k r D.z D.z' g} :=
  isOpen_lt continuous_const (DifferentialOperatorClasses.gf_cont k r D.z D.z')
end Formalism.FourierDecayAlt.P.CutSE.Comp0
