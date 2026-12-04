-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.Dx_comp_mb_e_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:43:58.218217+00:00
-- url     : https://prove2.me/submissions/22b8342b-fe27-4578-aae0-1266edeb4f87

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_37.hex_1d.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_crv_hasDerivAt
import Theorems.hex_51.hex_25.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_crv_zero
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution (x : Bool × Mat k r) {G : mbV k r → E} (hG : Differentiable ℝ G) (g : Mat k r) :
    Dx x (fun M : Mat k r => G ((mb_e k r).symm M)) g = mb_DxV x G ((mb_e k r).symm g) := by
  refine (Dx_eq x _ g).trans ?_
  have h1 := crv_hasDerivAt x g
  have h1' : HasDerivAt (fun t => (mb_e k r).symm (crv x g t)) ((mb_e k r).symm (dirv x g)) 0 :=
    (mb_e k r).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have e0 : crv x g 0 = g := crv_zero x g
  have h2 : HasFDerivAt G (fderiv ℝ G ((mb_e k r).symm g)) ((mb_e k r).symm (crv x g 0)) := by
    rw [e0]
    exact (hG _).hasFDerivAt
  have h3 := (h2.comp_hasDerivAt (0 : ℝ) h1').deriv
  refine h3.trans ?_
  show fderiv ℝ G ((mb_e k r).symm g) ((mb_e k r).symm (dirv x g)) =
    fderiv ℝ G ((mb_e k r).symm g) ((mb_e k r).symm (dirv x (mb_e k r ((mb_e k r).symm g))))
  rw [LinearIsometryEquiv.apply_symm_apply]
end Formalism.FourierDecayAlt.P.JCx4
