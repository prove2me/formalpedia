-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.lam_sum_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:05:39.133482+00:00
-- url     : https://prove2.me/submissions/e320bc03-7a74-465f-8711-3925adc4e4af

import Definitions.hex_47.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhypNodes
import Definitions.hex_fe.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LamSumPos
import Theorems.hex_98.hex_25.Thm_Formalism_FourierDecayAlt_P_PBL_lam_sum_eq
import Theorems.hex_b9.hex_4d.Thm_Formalism_FourierDecayAlt_P_LagrangeExtraction_lagCo_ne_zero
import Theorems.hex_26.hex_94.Thm_Formalism_FourierDecayAlt_P_PBD_lagCo_ne_zero
import Theorems.hex_ae.hex_73.Thm_Formalism_FourierDecayAlt_P_SecondPolynomialClauses_lagCo_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {K d : ℕ} (grid : Fin K → Fin (d + 1) → ℝ) (hinj : ∀ b, Function.Injective (grid b)) :
    0 < ∑ n : Fin K → Fin (d + 1), |∏ b, F7.lagCo (grid b) (n b)| := by
  rw [lam_sum_eq]
  refine Finset.prod_pos fun b _ => ?_
  exact lt_of_lt_of_le (abs_pos.2 (PBD.lagCo_ne_zero _ (hinj b) 0))
    (Finset.single_le_sum (f := fun i => |F7.lagCo (grid b) i|) (fun i _ => abs_nonneg _) (Finset.mem_univ 0))
end Formalism.FourierDecayAlt.P.PBL
