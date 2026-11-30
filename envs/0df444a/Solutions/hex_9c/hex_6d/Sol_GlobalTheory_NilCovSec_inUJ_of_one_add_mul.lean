-- Prove2me | solution 1 for GlobalTheory.NilCovSec.inUJ_of_one_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:02:43.424669+00:00
-- url     : https://prove2.me/submissions/cfedbdd1-7459-449c-a10f-8d4fbfe110d2

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_43.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLieCoordinates
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCovSec
open GlobalTheory.NilCov
variable {n : ℕ}
variable (ε : Fin n → Bool)
variable {ε} {A : ℕ → Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
namespace GlobalTheory.NilCovSec
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (h : (1 + jInv ε X) * (1 + X) = 1) :
    (1 + X)ᴴ * Jm ε * (1 + X) = Jm ε := by
  have e : (1 + X)ᴴ * Jm ε = Jm ε * (1 + jInv ε X) := by
    rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, jInv, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Jm_mul_self, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, h, Matrix.mul_one]
end GlobalTheory.NilCovSec
