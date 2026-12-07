-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Levi.Fr.tor_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:30:45.272385+00:00
-- url     : https://prove2.me/submissions/4e3d2e05-0350-4598-bc8f-1a0ec71fa654

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
variable {R : Type} [CommRing R] {n m : ℕ}
variable {s : R →+* R} {J : Matrix (Fin n) (Fin n) R} {J' : Matrix (Fin m) (Fin m) R}
  {P : Matrix (Fin n) (Fin m) R} {Q : Matrix (Fin m) (Fin n) R} {x y : Matrix (Fin n) (Fin 1) R}
namespace GlobalTheory.CompanionTheory.RedCov.Levi
namespace Fr
theorem _root_.solution (h : Fr s J J' P Q x y) (a b : Matrix (Fin 1) (Fin 1) R) (g : Matrix (Fin m) (Fin m) R) :
    (1 + x * a * (cT s y * J) + y * b * (cT s x * J)) * iM P Q g =
      iM P Q g * (1 + x * a * (cT s y * J) + y * b * (cT s x * J)) := by
  have e1 : x * a * (cT s y * J) * iM P Q g = x * a * (cT s y * J) := by rw [Matrix.mul_assoc, h.yJ_iM]
  have e2 : y * b * (cT s x * J) * iM P Q g = y * b * (cT s x * J) := by rw [Matrix.mul_assoc, h.xJ_iM]
  have e3 : iM P Q g * (x * a * (cT s y * J)) = x * a * (cT s y * J) := by
    rw [Matrix.mul_assoc x, ← Matrix.mul_assoc _ x, h.levi_embedding_fixes_vector]
  have e4 : iM P Q g * (y * b * (cT s x * J)) = y * b * (cT s x * J) := by
    rw [Matrix.mul_assoc y, ← Matrix.mul_assoc _ y, h.iM_y]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1, e2, e3, e4, Matrix.one_mul, Matrix.mul_one]
end Fr
end GlobalTheory.CompanionTheory.RedCov.Levi
