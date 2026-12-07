-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.lamM_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:15.103933+00:00
-- url     : https://prove2.me/submissions/eec5c0d0-8ffa-4fda-8942-8ffc4176e138

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_b6.hex_34.Thm_GlobalTheory_KFormsCmp_qOf_ne
import Theorems.hex_e8.hex_61.Thm_GlobalTheory_KFormsCmp_qOf_mem
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_T_lambda_char_mul_inv_eq_one
import Theorems.hex_a0.hex_47.Thm_GlobalTheory_T_lambda_char_sym_mul_inv_eq_one
import Theorems.hex_8f.hex_cb.Thm_GlobalTheory_T_lambda_quotient_char_mul_inv_eq_one
import Theorems.hex_bd.hex_03.Thm_GlobalTheory_TopInv_qOf_mem
import Theorems.hex_dd.hex_f3.Thm_GlobalTheory_TopInv_qOf_ne
import Theorems.hex_f8.hex_43.Thm_GlobalTheory_TopStep_qOf_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
variable {T}
namespace GlobalTheory.KFormsCmp
theorem _root_.solution (P : T.SB) {j : T.XP ≃ₗ[T.X.E] T.XP} (hj : j ∈ T.Jtop P) : T.lamM P j * T.lamM P j⁻¹ = 1 := by
  classical
  have hr := rank_X'_eq D.R
  unfold ChainData.Jtop at hj
  unfold ChainData.lamM
  split_ifs at hj ⊢
  · refine GlobalTheory.T.lambda_char_sym_mul_inv_eq_one _ _ P.1 _ (qOf_ne _) (qOf_mem _) _ _ _ D.R.rS _ _ _ _ ?_ hr.ge j hj
    have := D.R.two_le_m
    unfold Ranks.r Ranks.rS
    omega
  · exact GlobalTheory.T.lambda_char_mul_inv_eq_one _ _ P.1 _ (qOf_ne _) (qOf_mem _) _ _ _ _ _ _ _ hr.ge j hj
  · exact GlobalTheory.T.lambda_quotient_char_mul_inv_eq_one _ _ P.1 _ (qOf_ne _) (qOf_mem _) _ _ _ j hj
end GlobalTheory.KFormsCmp
