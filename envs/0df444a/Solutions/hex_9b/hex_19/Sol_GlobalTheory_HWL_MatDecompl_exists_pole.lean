-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.exists_pole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:25:33.927891+00:00
-- url     : https://prove2.me/submissions/854679e1-7e4a-424f-9176-46412c975f5d

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_ab.hex_0a.Thm_P2M_GlobalTheory_Decompl_Near_mul___6191982cb9b7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
omit [DecidableEq n]
namespace GlobalTheory.HWL.MatDecompl
theorem _root_.solution {τ : A} (hτ : ι τ = t) (X : Matrix n n R)
    (h : ∀ i j, ∃ k, Near ι p t 0 (t ^ k * X i j)) :
    ∃ K, ∀ K' ≥ K, NearM ι p t 0 (t ^ K' • X) := by
  choose k hk using h
  refine ⟨Finset.univ.sup fun q : n × n => k q.1 q.2, fun K' hK i j => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
    ((Finset.le_sup (f := fun q : n × n => k q.1 q.2) (Finset.mem_univ (i, j))).trans hK)
  have := (hk i j).mul_ι (τ ^ d)
  rw [map_pow, hτ, ← mul_assoc, ← pow_add, add_comm] at this
  exact this
end GlobalTheory.HWL.MatDecompl
