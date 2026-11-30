-- Prove2me | solution 1 for GlobalTheory.JR.ImgSec.bm_actU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T17:59:52.0688+00:00
-- url     : https://prove2.me/submissions/3c6e3750-360e-4513-8478-32fe37d47b7d

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_aa.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompanionMatrixOfCoeffsPowMulVecFirstBasisVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.ImgSec
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
  [Unram F E] {r : ℕ}
namespace GlobalTheory.JR.ImgSec
theorem _root_.solution (g : Matrix.unitaryGroup (Fin r) E) (X : Hn r F E) : Bm (actU g X).toGl = g.1 * Bm X.toGl := by
  have hg : star g.1 * g.1 = 1 := (Matrix.mem_unitaryGroup_iff').1 g.2
  have key : ∀ n : ℕ, (g.1 * X.1.1 * star g.1) ^ n * g.1 = g.1 * X.1.1 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, Matrix.mul_assoc _ (star g.1), hg, Matrix.mul_one,
        Matrix.mul_assoc, ← pow_succ']
  ext i j
  simp only [Bm, Hn.toGl, actU, Matrix.of_apply]
  rw [Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
end GlobalTheory.JR.ImgSec
