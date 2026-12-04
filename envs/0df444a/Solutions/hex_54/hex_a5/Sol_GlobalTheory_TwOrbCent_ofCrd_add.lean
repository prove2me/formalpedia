-- Prove2me | solution 1 for GlobalTheory.TwOrbCent.ofCrd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:21:16.842433+00:00
-- url     : https://prove2.me/submissions/21714f67-218a-4b3d-9346-77419dfaa2d4

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_7a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEqMapNormOneTorus
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_08.hex_cf.Thm_GlobalTheory_TwOrbLat_crd_add
import Theorems.hex_e2.hex_f3.Thm_GlobalTheory_TwOrbLat_crd_injective
import Theorems.hex_88.hex_9c.Thm_GlobalTheory_TwOrbLat_crd_ofCrd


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
noncomputable section
open GlobalTheory GlobalTheory.TwOrbCent
open GlobalTheory.UnitLemma GlobalTheory.TwOrbLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E} {K : UQ}
  (e : K.E ≃+* w.adicCompletion E) {a : ℕ} {B : InvAlg K} (b : Module.Basis (Fin a) K.E B.A)
namespace GlobalTheory.TwOrbCent
theorem _root_.solution (u v : Fin a → w.adicCompletion E) : ofCrd e b (u + v) = ofCrd e b u + ofCrd e b v := by
  apply crd_injective e b
  rw [crd_add, crd_ofCrd, crd_ofCrd, crd_ofCrd]
end GlobalTheory.TwOrbCent
