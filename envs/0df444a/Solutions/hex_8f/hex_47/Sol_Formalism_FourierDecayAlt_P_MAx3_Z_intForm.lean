-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.intForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:23:23.533486+00:00
-- url     : https://prove2.me/submissions/7d4b6e49-caaa-4126-8aec-f41576c063e2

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
import Theorems.hex_8b.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_mul
import Theorems.hex_7e.hex_0d.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_smoothLog_chi
import Theorems.hex_b8.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_int_Z
import Theorems.hex_33.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_T_memZ
import Theorems.hex_05.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_ev_Ph
import Theorems.hex_fb.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_chiJ_Ph
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_fc.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_one
import Theorems.hex_98.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_one
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt.P.MAx3.L
open ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution : MAx3.I1.IntForm := by
  intro P l L j lam α β Lb c Ntot hH N Y hN hB ε hε π
  obtain ⟨⟨hOK, hl1, hlk, hML, -⟩, hD, hA, -⟩ := id hH
  have hTTp : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hLaw := analytic_laws P.r P.TT hTTp.le
  have hz := T_memZ hH Y hN hB hε
  have hlen : (List.ofFn Y).length = N := List.length_ofFn
  set T := ∑ e, ∑ e', star (gRing P l L Y e) * dRing P l L Y e e' * gRing P l L Y e' with hT
  have hsm := PG.smoothLog_chi c ε
  have hint := int_Z hTTp hML hLaw hD (k := (List.ofFn Y).length + (List.ofFn Y).length) (by omega) hz
    (W := []) (by simp) (by simp) π
  refine hint.congr (Filter.Eventually.of_forall fun q => ?_)
  show evQ P (actA P (Ph P (PG.chi c ε) * T * Ph P (PG.chi c ε)) j π) q * conj (evQ P (actA P ([] : List (A P (DQ P))).prod j π) q) =
    evQ P (actA P T (chiJ P j c ε) π) q * conj (evQ P (chiJ P j c ε π) q)
  rw [chiJ_Ph, mul_assoc, ev_Ph hsm, ← F.actA_mul, ev_Ph hsm, List.prod_nil, mul_one, MAx2.R2.act_one, map_mul,
    Complex.conj_ofReal]
  ring
end Formalism.FourierDecayAlt.P.MAx3.Z
