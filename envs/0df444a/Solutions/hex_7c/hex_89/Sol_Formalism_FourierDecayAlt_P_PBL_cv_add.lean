-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.cv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:05:46.176407+00:00
-- url     : https://prove2.me/submissions/9b7ad90d-c3f2-44f6-8a42-3b60945f92b4

import Definitions.hex_82.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalBuiltPlaces
import Definitions.hex_d9.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbFormPos
import Definitions.hex_24.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Definitions.hex_37.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFCstmt
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Theorems.hex_1a.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBL_cpt_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBD
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {S : Type} {Bs : B.RealPlaceData k ρ Wp Wq}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {x y : Wd.Ix S → B.Mat k ρ → (Wq →L[ℂ] Wp)} (hx : CV Bs x) (hy : CV Bs y) : CV Bs (x + y) :=
  fun e => cpt_add (hx e) (hy e)
end Formalism.FourierDecayAlt.P.PBL
