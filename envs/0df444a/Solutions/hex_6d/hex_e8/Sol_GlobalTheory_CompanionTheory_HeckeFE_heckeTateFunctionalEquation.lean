-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeFE.heckeTateFunctionalEquation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:46.63801+00:00
-- url     : https://prove2.me/submissions/318b9249-e926-46cf-baba-2d704ce787bf

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_22.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeCharacterConductorExponentStatement
import Definitions.hex_3c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterInfinityTypeStatement
import Definitions.hex_ec.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterNotNormPowerStatement
import Definitions.hex_1b.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeLFunctionEulerProductStatement
import Definitions.hex_a2.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalAdditiveCharacterEqAdelicStatement
import Definitions.hex_b3.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteEpsilonFactorDependenceOnSStatement
import Definitions.hex_7a.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HaarIntegralIntegersFiniteSumStatement
import Definitions.hex_3f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeGaussSumLocalTermStatement
import Definitions.hex_8c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeTateFunctionalEquation
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CompanionTheory_HeckeFE_L_shift
import Theorems.hex_78.hex_3d.Thm_GlobalTheory_CompanionTheory_HeckeFE_rootNumber_toHecke
import Theorems.hex_d8.hex_17.Thm_GlobalTheory_CompanionTheory_HeckeFE_isCompletedL_completed
import Theorems.hex_13.hex_14.Thm_GlobalTheory_CompanionTheory_HeckeFE_discrNormConductor_toHecke
import Theorems.hex_ba.hex_17.Thm_GlobalTheory_CompanionTheory_HeckeFE_completed_eq
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec
import Theorems.hex_cd.hex_14.Thm_GlobalTheory_Published_HeckeFEModel_hasInf_inv
import Theorems.hex_c3.hex_8e.Thm_GlobalTheory_Published_HeckeFEModel_isUnitary_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
namespace GlobalTheory.CompanionTheory.HeckeFE
theorem _root_.solution : GlobalTheory.Published.HeckeTateFunctionalEquation := by
  intro E _ _ _ I _ φ hφ χ n a hu hi hn ha
  have hu' := GlobalTheory.Published.HeckeFEModel.isUnitary_inv hu
  have hi' := GlobalTheory.Published.HeckeFEModel.hasInf_inv hi
  have hn' : ∃ i, -n i ≠ 0 := hn.imp fun i h => neg_ne_zero.2 h
  refine ⟨conductorNormalizedCompletedLFunction χ hu, conductorNormalizedCompletedLFunction χ⁻¹ hu', isCompletedL_completed hφ hu hi hn,
    isCompletedL_completed hφ hu' hi' hn', fun s => ?_⟩
  rw [L_shift χ a s, ← discrNormConductor_toHecke hu ha, completed_eq hφ hu hi hn hu' s, rootNumber_toHecke hφ hu hi ha]
  ring
end GlobalTheory.CompanionTheory.HeckeFE
