-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.GrpMA.quantum_minor_border_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:53:14.468772+00:00
-- url     : https://prove2.me/submissions/47990435-9769-4ef7-a800-9f559e60bf39

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_52.hex_7c.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_sgn_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_83.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx6_Tm_ne
import Theorems.hex_ef.hex_98.Thm_Formalism_FourierDecayAlt_P_Qx6_add_eq_sub_of
import Theorems.hex_fc.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx6_expLCS
import Theorems.hex_c3.hex_c3.Thm_Formalism_FourierDecayAlt_P_Qx6_qm_dropS
import Theorems.hex_51.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx6_sgn_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_67.hex_ef.Thm_Formalism_FourierDecayAlt_P_expansion_first_line
import Theorems.hex_e3.hex_ab.Thm_Formalism_FourierDecayAlt_P_expansion_last_column
import Theorems.hex_be.hex_71.Thm_Formalism_REAL_qSkewRow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.GrpMA
open Formalism.FourierDecayAlt.P.Qx6
namespace Formalism.FourierDecayAlt.P.CutMP.GrpMA
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} (E : Fin n → Fin n → A) (hE : GlRel E) (es : Fin n)
    (v v' : Fin m → Fin n) (hv : ∀ j, v j ≠ es) (hv' : ∀ j, v' j ≠ es) (u : ℂ) :
    qminor E (bS v es) (bS v' es) u = qminor E v v' u * Tm E (u - (m : ℂ)) es es -
      ∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
        (E es (v' x) * qminor E (v ∘ skip1 w) (v' ∘ skip1 x) u * E (v w) es) := by
  rw [expLCS E Formalism.FourierDecayAlt.P.expansion_last_column, add_comm]
  refine add_eq_sub_of ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [qm_dropS E Formalism.FourierDecayAlt.P.expansion_first_line Formalism.REAL.qSkewRow hE, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Tm_ne E _ (hv w), Tm_ne E _ (hv' x).symm, ← zsmul_eq_mul, smul_mul_assoc, smul_smul, ← pow_add, ← neg_smul]
  congr 1
  rw [sgn_congr (b := (w : ℕ) + (x : ℕ) + 1) (by omega), pow_succ]
  ring
end Formalism.FourierDecayAlt.P.CutMP.GrpMA
