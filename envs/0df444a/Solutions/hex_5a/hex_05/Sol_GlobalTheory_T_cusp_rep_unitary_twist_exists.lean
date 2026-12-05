-- Prove2me | solution 1 for GlobalTheory.T.cusp_rep_unitary_twist_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:10:57.28099+00:00
-- url     : https://prove2.me/submissions/c612f8ae-a9c9-47cf-886f-d9e99e826fc4

import Mathlib
import Definitions.hex_c4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExists
import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExistsStatement
import Theorems.hex_ea.hex_d5.Thm_GlobalTheory_CuspRep_exists_unramified_twist_isUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsTotallyComplex E] (a : ℕ) (π : GlobalTheory.CuspRep.CG E a), 1 ≤ a →
    ∃ ν : Formalism.L2.Host.HChar E, (∀ w, ν.UnrAt w) ∧ (π.twist ν).IsUnitary := by
  first | exact @GlobalTheory.CuspRep.exists_unramified_twist_isUnitary | exact GlobalTheory.CuspRep.exists_unramified_twist_isUnitary | (intros; apply GlobalTheory.CuspRep.exists_unramified_twist_isUnitary <;> assumption)
