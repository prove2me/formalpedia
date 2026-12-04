-- Prove2me | solution 1 for GlobalTheory.TwOrbCent.sf_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:21:20.411479+00:00
-- url     : https://prove2.me/submissions/5aac52d9-ed81-4f67-b97d-1fe170a30475

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_7a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEqMapNormOneTorus
import Theorems.hex_cb.hex_6a.Thm_GlobalTheory_TwOrbCent_comp_mulVec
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
noncomputable section
open GlobalTheory GlobalTheory.TwOrbCent
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.TwOrbCent
theorem _root_.solution (c : R →+* R) (G T : Matrix (Fin a) (Fin a) R) (u v : Fin a → R) :
    sf c G (T *ᵥ u) (T *ᵥ v) = sf c (Tᵀ * G * c.mapMatrix T) u v := by
  unfold sf
  rw [comp_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec _ Tᵀ, Matrix.dotProduct_mulVec u Tᵀ,
    Matrix.vecMul_transpose]
end GlobalTheory.TwOrbCent
