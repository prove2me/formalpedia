-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.nv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:44:51.538386+00:00
-- url     : https://prove2.me/submissions/944aea2c-de06-4ea6-8ce9-ecc234beec6e

import Definitions.hex_88.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormPos
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Theorems.hex_e1.hex_73.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {S : Type} {Bs : B.RealPlaceData k ρ Wp Wq} {ε : ℝ}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {x y : Wd.Ix S → B.Mat k ρ → (Wq →L[ℂ] Wp)} (hx : NV Bs ε x) (hy : NV Bs ε y) : NV Bs ε (x + y) :=
  fun e => JCx2.mn_nice_add (hx e) (hy e)
end Formalism.FourierDecayAlt.P.PBL
