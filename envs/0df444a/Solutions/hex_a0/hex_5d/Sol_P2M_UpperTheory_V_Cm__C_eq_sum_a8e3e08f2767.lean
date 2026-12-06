-- Prove2me | solution 1 for P2M_UpperTheory_V_Cm__C_eq_sum_a8e3e08f2767
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:02.613382+00:00
-- url     : https://prove2.me/submissions/095d1ff2-8a48-4429-bc5b-e4fbdd545d44

import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9f.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_SLApply
import Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
import Theorems.hex_5c.hex_8c.Thm_UpperTheory_V_AlgRepEndIrreducible_lieDecomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cm
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution (X : Lie E a) : ιC E a X = ∑ τ : E →+* ℂ, ∑ i, ∑ j, coord τ (X i j) • genC τ i j :=
  AlgRepEndIrreducible.lieDecomp E a _ (ιC E a) (Matrix.of X)
end UpperTheory.V.Cm
