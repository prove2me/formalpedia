-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.hgh_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:43.082534+00:00
-- url     : https://prove2.me/submissions/46ae65d1-132b-401e-8b78-0a28fa356093

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_ba.hex_45.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_const
import Theorems.hex_3f.hex_e9.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mono
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_7b.hex_9a.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_star_entry
import Theorems.hex_7f.hex_fd.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_sum
import Theorems.hex_64.hex_f4.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_const
import Theorems.hex_f8.hex_c6.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_mono
import Theorems.hex_ab.hex_fd.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_mul
import Theorems.hex_f0.hex_cc.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
theorem _root_.solution (i j : Fin (2 * r + k + 1)) :
    U.IsPolyDeg 1 (fun g : Mat k r => (Hpk k r * gᴴ * Hpk k r) i j) := by
  have hfun : (fun g : Mat k r => (Hpk k r * gᴴ * Hpk k r) i j) = fun g =>
      ∑ b ∈ Finset.univ, (∑ a ∈ Finset.univ, Hpk k r i a * star (g b a)) * Hpk k r b j := by
    funext g; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hfun]
  exact pd_sum _ fun b _ => pd_mono (by omega)
    (pd_mul (pd_sum _ fun a _ => pd_mul (pd_const _ 0) (pd_star_entry b a)) (pd_const _ 0))
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
