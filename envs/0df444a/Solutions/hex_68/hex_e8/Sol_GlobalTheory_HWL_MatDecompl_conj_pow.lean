-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.conj_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:36:49.126272+00:00
-- url     : https://prove2.me/submissions/2e38f0e2-a107-4bdb-9f3b-ab28f7f87da8

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_08.hex_15.Thm_GlobalTheory_HWL_MatDecompl_Conj_trans
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero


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
namespace GlobalTheory.HWL.MatDecompl
theorem _root_.solution {φ : R →+* R} {S : Subring R} (hφS : ∀ x ∈ S, φ x ∈ S) {F : Matrix n n R}
    (hF : F ∈ matS S) (hu : IsUnit F) (N : ℕ) : Conj φ S F ((φ ^ N).mapMatrix F) := by
  induction N with
  | zero => exact ⟨1, one_mem _, isUnit_one, by rw [map_one, mul_one, one_mul]; rfl⟩
  | succ N ih =>
    refine ih.trans ⟨(φ ^ N).mapMatrix F, fun i j => pow_mem_of_le hφS (Nat.zero_le N) (hF i j),
      hu.map _, ?_⟩
    rw [pow_succ']
    rfl
end GlobalTheory.HWL.MatDecompl
