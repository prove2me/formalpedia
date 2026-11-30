-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.ext_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:57:51.718836+00:00
-- url     : https://prove2.me/submissions/e7dd1bfa-409c-4785-9465-d25be9641de3

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
import Theorems.hex_c0.hex_d2.Thm_Formalism_L2_GlobalTheoryTheory_Br_extM_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution {E : Type} [Field E] (φ : E →+* R) {N : ℕ} (hN : n + 1 = N) (A : Matrix (Fin N) (Fin n) E) (z : Fin N → E)
    (hB : IsUnit (Matrix.of (fun a (b : Fin N) => if hb : (b : ℕ) < n then A a ⟨b, hb⟩ else z a)).det)
    (g : Matrix (Fin n) (Fin n) R) :
    ∃ G : Matrix (Fin N) (Fin N) R, G * A.map φ = A.map φ * g ∧ G *ᵥ (fun a => φ (z a)) = (fun a => φ (z a)) ∧
      (IsUnit g.det → IsUnit G.det) := by
  subst hN
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
    Matrix.of (fun a (b : Fin (n + 1)) => if hb : (b : ℕ) < n then A a ⟨b, hb⟩ else z a) with hBdef
  have hBA : B * inclusionAlt = A := by
    ext a b
    simp only [mul_apply, inclusionAlt, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hBdef, Fin.coe_castSucc, b.isLt, dif_pos]
  have hBz : B *ᵥ Pi.single (Fin.last n) 1 = z := by
    ext a
    rw [Matrix.mulVec_single_one]
    simp [hBdef]
  exact ⟨extM φ B g, extM_spec φ A z B hBA hBz hB g⟩
end Formalism.L2.GlobalTheoryTheory.Br
