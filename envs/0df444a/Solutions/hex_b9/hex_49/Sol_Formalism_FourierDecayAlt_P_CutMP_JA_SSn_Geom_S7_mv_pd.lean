-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.mv_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:41:10.531658+00:00
-- url     : https://prove2.me/submissions/b5de70e6-e362-49cd-b380-a24f087fd609

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_7f.hex_fd.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_sum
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
theorem _root_.solution (M : Mat k r → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (v : Mat k r → Fin (2 * r + k + 1) → ℂ) {a b : ℕ}
    (hM : ∀ i j, U.IsPolyDeg a (fun g => M g i j)) (hv : ∀ j, U.IsPolyDeg b (fun g => v g j))
    (i : Fin (2 * r + k + 1)) : U.IsPolyDeg (a + b) (fun g => (M g *ᵥ v g) i) := by
  have hfun : (fun g => (M g *ᵥ v g) i) = fun g => ∑ j ∈ Finset.univ, M g i j * v g j := by
    funext g; rfl
  rw [hfun]
  exact pd_sum _ fun j _ => pd_mul (hM i j) (hv j)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
