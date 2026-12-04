-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.norm_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:57:46.827152+00:00
-- url     : https://prove2.me/submissions/765d1f21-6780-4bf9-b91e-262a46c108ec

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_f4.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vz
import Theorems.hex_01.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vzb
import Theorems.hex_30.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_ev_inverse
import Theorems.hex_41.hex_b6.Thm_Formalism_FourierDecayAlt_P_analytic_units_hold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (P : M.Par) (hTT : 0 < P.TT) (q : Qp P.r P.TT) : ‖phase P q‖ = 1 := by
  have hz : q.1.2 ≠ 0 := by
    intro h0; have := q.2.2; rw [h0, Complex.normSq_zero] at this; linarith
  have hu := (Formalism.FourierDecayAlt.P.analytic_units_hold P.r P.TT hTT.le).1 M.vzb
  unfold phase
  have e1 : evQ P ((DQ P).x M.vz) q = q.1.2 := Formalism.FourierDecayAlt.P.MAx1.An.coordE_vz q.1
  have e2 : evQ P ((DQ P).inv ((DQ P).x M.vzb)) q = (starRingEnd ℂ q.1.2)⁻¹ := by
    show ((Ring.inverse (coordQ M.vzb) : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q = _
    rw [MAx2.Jet.ev_inverse P _ hu]
    exact congrArg (·⁻¹) (Formalism.FourierDecayAlt.P.MAx1.An.coordE_vzb q.1)
  rw [e1, e2, norm_mul, norm_inv, Complex.norm_conj]
  exact mul_inv_cancel₀ (norm_ne_zero_iff.2 hz)
end Formalism.FourierDecayAlt.P.MAx3.R
