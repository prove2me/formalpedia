-- Prove2me | solution 1 for GlobalTheory.RowTie.tameGenerator_residual_alt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:20:59.388837+00:00
-- url     : https://prove2.me/submissions/29676c32-83d1-4912-89a7-7a37aa958e44

import Definitions.hex_2c.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TameGeneratorResidual
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_30.hex_c3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ReductionTrivialOnWildInertia
import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_7d.hex_c8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TameGeneratorResidual
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_ef.hex_42.Thm_GlobalTheory_T_exists_frobenius_conj_inertia_pow_mod_wild
import Theorems.hex_f0.hex_fe.Thm_GlobalTheory_T_rbar_wild_inertia_of_labTame_repAtGN
import Theorems.hex_ca.hex_f9.Thm_P2M_GlobalTheory_ResidualTame_cpAt__b8248bc4a3c5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.RowTie
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace GlobalTheory.RowTie
theorem _root_.solution (D : D7) (h1 : GlobalTheory.RowCopy.RbarTie D) (h2 : GlobalTheory.RowTie.IotaRed D)
    (h3 : _root_.UpperTheory.GalS.LabTameS D.nd D.naut) (h4 : _root_.UpperTheory.GalS.RowRepAtGN D) :
    GlobalTheory.RowCopy.JointOccurrenceCondition D := by
  intro σ k v _ _ i hl hne hg
  refine ⟨_root_.GlobalTheory.ResidualTame.cpAt' D h1 h2 h3 h4 σ k v i hl hne hg, ?_⟩
  obtain ⟨φ, hI, hW⟩ := GlobalTheory.T.exists_frobenius_conj_inertia_pow_mod_wild _ _ _ D.nd D.naut k v _ (D.ntypes.tg_mem k v)
  refine ⟨φ, ?_⟩
  have h := _root_.GlobalTheory.T.rbar_wild_inertia_of_labTame_repAtGN D h1 h3 h4 σ k v i hl hne hg _ hI hW
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at h
  exact h
end GlobalTheory.RowTie
