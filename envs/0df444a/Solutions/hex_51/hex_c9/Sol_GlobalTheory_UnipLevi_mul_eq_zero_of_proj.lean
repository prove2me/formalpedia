-- Prove2me | solution 1 for GlobalTheory.UnipLevi.mul_eq_zero_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:24.928111+00:00
-- url     : https://prove2.me/submissions/aba659a5-953e-41f3-885b-9fdd0bbd1f12

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity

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
namespace GlobalTheory.UnipLevi
theorem _root_.solution {n : ℕ} {a b r l : Matrix (Fin n) (Fin n) R} (ha : a = a * r) (hb : b = l * b)
    (hrl : r * l = 0) : a * b = 0 := by
  rw [ha, hb, Matrix.mul_assoc, ← Matrix.mul_assoc r, hrl, Matrix.zero_mul, Matrix.mul_zero]
end GlobalTheory.UnipLevi
