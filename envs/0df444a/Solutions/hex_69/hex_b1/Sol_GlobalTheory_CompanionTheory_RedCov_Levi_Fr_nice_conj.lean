-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Levi.Fr.nice_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:32:43.01948+00:00
-- url     : https://prove2.me/submissions/90ad7c84-a7e5-49a2-945f-5b2f40d83155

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
variable {M M' : Matrix (Fin n) (Fin n) R} {β β' : R}
namespace GlobalTheory.CompanionTheory.RedCov.Levi
namespace Fr
theorem _root_.solution (h : Fr s J J' P Q x y) {N : Matrix (Fin n) (Fin n) R} {u : R} {c : Matrix (Fin 1) (Fin m) R}
    (hx : N * x = u • x) (hP : N * P = P + x * c) {g g' : Matrix (Fin m) (Fin m) R} (hg : g' * g = 1) :
    iM P Q g' * N * iM P Q g * x = u • x ∧ iM P Q g' * N * iM P Q g * P = P + x * (c * g) := by
  constructor
  · rw [Matrix.mul_assoc, h.levi_embedding_fixes_vector, Matrix.mul_assoc, hx, Matrix.mul_smul, h.levi_embedding_fixes_vector]
  · rw [Matrix.mul_assoc, h.iM_P, Matrix.mul_assoc, ← Matrix.mul_assoc N, hP, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_assoc _ P, h.iM_P, Matrix.mul_assoc P, hg, Matrix.mul_one, Matrix.mul_assoc x, ← Matrix.mul_assoc _ x, h.levi_embedding_fixes_vector]
end Fr
end GlobalTheory.CompanionTheory.RedCov.Levi
