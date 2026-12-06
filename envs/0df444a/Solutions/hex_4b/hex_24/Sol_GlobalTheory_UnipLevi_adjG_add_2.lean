-- Prove2me | solution 2 for GlobalTheory.UnipLevi.adjG_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:53.44971+00:00
-- url     : https://prove2.me/submissions/530dcb78-b78c-485c-bf59-9449dd055967

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_f1.hex_2b.Thm_GlobalTheory_UnipLevi_ct_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
variable (s : R →+* R) {n : ℕ} (G Gi : Matrix (Fin n) (Fin n) R)
namespace GlobalTheory.UnipLevi
theorem _root_.solution (W₁ W₂ : Matrix (Fin n) (Fin n) R) :
    adjG s G Gi (W₁ + W₂) = adjG s G Gi W₁ + adjG s G Gi W₂ := by
  unfold adjG; rw [ct_add, Matrix.mul_add, Matrix.add_mul]
end GlobalTheory.UnipLevi
