-- Prove2me | solution 1 for GlobalTheory.BCT.FinFib.cls_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:07:27.662116+00:00
-- url     : https://prove2.me/submissions/6d897a6f-bf5e-486d-a8d2-8476119c14ae

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_bb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSphericalUnitStatement
import Definitions.hex_f6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedClassCountCharPolyStatement
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAll
import Definitions.hex_2d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocElEventuallyMem
import Theorems.hex_2c.hex_f8.Thm_GlobalTheory_BCT_FinFib_twR_equiv
import Theorems.hex_1c.hex_9a.Thm_CompanionTheory_Rg_BcB_G3_FibL_twR_equiv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.FinFib
variable {G : Type} [Group G]
namespace GlobalTheory.BCT.FinFib
theorem _root_.solution (θ : G →* G) (x y : G) : cls θ x = cls θ y ↔ twR θ x y :=
  ⟨fun h => (twR_equiv θ).eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
end GlobalTheory.BCT.FinFib
