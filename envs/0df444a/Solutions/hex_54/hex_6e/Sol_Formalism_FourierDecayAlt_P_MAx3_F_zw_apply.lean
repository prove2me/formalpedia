-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.zw_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:57:43.904811+00:00
-- url     : https://prove2.me/submissions/f242509b-352e-4325-9de2-bff8df0ff0ca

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
import Theorems.hex_5b.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_apply
import Theorems.hex_c5.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_ne
import Theorems.hex_30.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_ev_inverse
import Theorems.hex_24.hex_dd.Thm_Formalism_FourierDecayAlt_P_Mx2_gg_ne
import Theorems.hex_8b.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx4_gg_ne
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
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hTT : 0 ≤ P.TT) (h : SmQ P.r P.TT) (q : Qp P.r P.TT) :
    evQ P ((zw P).1 h) q = ((Wq P q : ℝ) : ℂ) * evQ P h q := by
  have hu : IsUnit ((anQ P.r P.TT).gg P.TT) := (Formalism.FourierDecayAlt.P.analytic_units_hold P.r P.TT hTT).2
  have e0 : evQ P ((zw P).1 h) q = ((coordQ M.vz : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q *
      (((coordQ M.vzb : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q *
      (((Ring.inverse ((anQ P.r P.TT).gg P.TT) : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q * (h : Qp P.r P.TT → ℂ) q)) := rfl
  rw [e0, MAx2.Jet.ev_inverse P _ hu]
  have hg := gg_apply (r := P.r) (TT := P.TT) q
  have hz : ((coordQ M.vz : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q = q.1.2 := coordE_vz q.1
  have hzb : ((coordQ M.vzb : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q = conj q.1.2 := coordE_vzb q.1
  rw [coordE_vz, coordE_vzb] at hg
  have hne := gg_ne (r := P.r) (TT := P.TT) q
  rw [gg_apply, coordE_vz, coordE_vzb] at hne
  show _ = ((Complex.normSq q.1.2 / (Complex.normSq q.1.2 - P.TT) : ℝ) : ℂ) * _
  rw [hz, hzb]
  change q.1.2 * (conj q.1.2 * ((((ggQ P.r P.TT : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q)⁻¹ * _)) = _
  rw [hg]
  have hmc : q.1.2 * conj q.1.2 = ((Complex.normSq q.1.2 : ℝ) : ℂ) := Complex.mul_conj _
  rw [Complex.mul_conj] at hne
  have e1 : q.1.2 * (conj q.1.2 * ((q.1.2 * conj q.1.2 - (P.TT : ℂ))⁻¹ * (h : Qp P.r P.TT → ℂ) q)) =
      (q.1.2 * conj q.1.2) * (q.1.2 * conj q.1.2 - (P.TT : ℂ))⁻¹ * (h : Qp P.r P.TT → ℂ) q := by ring
  rw [e1, hmc]
  push_cast
  rw [div_eq_mul_inv]
  rfl
end Formalism.FourierDecayAlt.P.MAx3.F
