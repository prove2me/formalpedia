-- Prove2me | solution 1 for UpperTheory.V.Cm.commute_genC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:21.693306+00:00
-- url     : https://prove2.me/submissions/236473b5-3860-42c3-aea9-e9e7fcbf7397

import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9f.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_SLApply
import Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
import Theorems.hex_e0.hex_c2.Thm_P2M_UpperTheory_V_Cm_isLieHom__C_846e2730137f
import Theorems.hex_76.hex_d2.Thm_UpperTheory_V_AlgRepEndIrreducible_eLRel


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
theorem _root_.solution {σ τ : E →+* ℂ} (h : σ ≠ τ) (i j k l : Fin a) : Commute (genC σ i j) (genC τ k l) :=
  (AlgRepEndIrreducible.eLRel E a _ _ isLieHom_ιC).2 σ τ h i j k l
end UpperTheory.V.Cm
