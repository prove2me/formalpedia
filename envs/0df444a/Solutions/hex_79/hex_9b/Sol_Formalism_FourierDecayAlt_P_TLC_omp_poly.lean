-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLC.omp_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:41:45.840136+00:00
-- url     : https://prove2.me/submissions/a7da3f4d-8cb2-4b32-b4fb-0f64c60c18db

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_54.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmpCofLPd
import Theorems.hex_b4.hex_3d.Thm_Formalism_FourierDecayAlt_P_TLC_omp_cofL_pd
import Theorems.hex_ad.hex_1d.Thm_Formalism_FourierDecayAlt_P_TLC_omp_inv_pd
import Theorems.hex_ba.hex_45.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_const
import Theorems.hex_3f.hex_e9.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mono
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_7f.hex_fd.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_sum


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLC
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (B0 : Fin k → Fin (2 * r + k + 1) → ℂ) (j : Fin k) :
    U.IsPolyDeg (r + 1) (fun g => omC Bs B0 g j) := by
  unfold omC herm
  simp only [dotProduct, mulVec]
  refine pd_sum _ fun i _ => pd_mono (show 0 + (r + 1) ≤ r + 1 by omega) (pd_mul (pd_const _ 0) ?_)
  refine pd_sum _ fun q _ => pd_mono (show 0 + (r + 1) ≤ r + 1 by omega) (pd_mul (pd_const _ 0) ?_)
  exact pd_sum _ fun s _ => pd_mono (show 1 + r ≤ r + 1 by omega) (pd_mul (omp_inv_pd q s) (omp_cofL_pd Bs s))
end Formalism.FourierDecayAlt.P.TLC
