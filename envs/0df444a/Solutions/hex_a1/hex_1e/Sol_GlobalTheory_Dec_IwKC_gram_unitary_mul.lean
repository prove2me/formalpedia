-- Prove2me | solution 1 for GlobalTheory.Dec.IwKC.gram_unitary_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:38:26.81242+00:00
-- url     : https://prove2.me/submissions/dbffe9c1-26c5-467f-bbdc-e33b3086713f

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.IwKC
variable {n : ℕ}
namespace GlobalTheory.Dec.IwKC
theorem _root_.solution {k b : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (k * b)ᴴ * (k * b) = bᴴ * b := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc kᴴ,
    ← Matrix.star_eq_conjTranspose k, Matrix.mem_unitaryGroup_iff'.mp hk, Matrix.one_mul]
end GlobalTheory.Dec.IwKC
