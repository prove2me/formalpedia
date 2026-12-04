-- Prove2me | solution 1 for GlobalTheory.CuspRep.CG.contra_contra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:45:35.229248+00:00
-- url     : https://prove2.me/submissions/90331e61-66dc-4e1c-846f-5990f11200fa

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a3.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDualC
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.LFun
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep.CG
namespace GlobalTheory.CuspRep.CG
theorem _root_.solution (π : CG E a) : π.contra.contra = π := by
  induction π using Quotient.inductionOn with
  | _ π => exact congrArg mk π.contra_contra
end GlobalTheory.CuspRep.CG
