-- Prove2me | solution 2 for UpperTheory.V.ZK.Cl.diag_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:46.458237+00:00
-- url     : https://prove2.me/submissions/b3513a25-4451-4b08-b62b-1a84d81054a3

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_40.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LatticeBlockClasses_DiagApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.ZK UpperTheory.V.ZK.Cl
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] {J : Type}
theorem solution (u : J → Fˣ) (x : J → F) (j : J) : diag L u x j = (u j : F) * x j := by 
  rfl
