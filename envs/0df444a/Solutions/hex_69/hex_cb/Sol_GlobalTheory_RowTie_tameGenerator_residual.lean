-- Prove2me | solution 1 for GlobalTheory.RowTie.tameGenerator_residual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:33:47.849732+00:00
-- url     : https://prove2.me/submissions/814ba0f0-2e0a-4f8e-bd56-7d09392e07dd

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyReductionGoodPrimeStatement
import Definitions.hex_83.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReductionTrivialOnWildInertiaStatement
import Definitions.hex_c9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFrobeniusConjInertiaPowModWildStatement
import Definitions.hex_bb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameGeneratorResidual
import Theorems.hex_f9.hex_3f.Thm_GlobalTheory_T_charpoly_reduction_good_prime
import Theorems.hex_ef.hex_42.Thm_GlobalTheory_T_exists_frobenius_conj_inertia_pow_mod_wild
import Theorems.hex_6b.hex_63.Thm_GlobalTheory_T_reduction_trivial_on_wild_inertia


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowTie
namespace GlobalTheory.RowTie
theorem _root_.solution (D : D7) (h1 : GlobalTheory.RowCopy.RbarTie D) (h2 : GlobalTheory.RowTie.IotaRed D)
    (h3 : GlobalTheory.RowTie.LabTame D.nd D.naut) (h4 : GlobalTheory.RowTie.RowRepAtG D) :
    GlobalTheory.RowCopy.JointOccurrenceCondition D := by
  intro σ k v _ _ i hl hne hg
  refine ⟨GlobalTheory.T.charpoly_reduction_good_prime D h1 h2 h4 σ k v i hl hne hg, ?_⟩
  obtain ⟨φ, hI, hW⟩ := GlobalTheory.T.exists_frobenius_conj_inertia_pow_mod_wild _ _ _ D.nd D.naut k v _ (D.ntypes.tg_mem k v)
  refine ⟨φ, ?_⟩
  have h := GlobalTheory.T.reduction_trivial_on_wild_inertia D h1 h3 h4 σ k v i hl hne hg _ hI hW
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at h
  exact h
end GlobalTheory.RowTie
