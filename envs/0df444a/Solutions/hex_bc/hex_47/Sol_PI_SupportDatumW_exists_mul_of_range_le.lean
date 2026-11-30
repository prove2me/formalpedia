-- Prove2me | solution 1 for PI.SupportDatumW.exists_mul_of_range_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:27:04.544594+00:00
-- url     : https://prove2.me/submissions/63162dde-d59f-4b8e-9127-2ff20c734e88

import Mathlib
import Definitions.hex_e7.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ExistsMulOfRangeLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SupportDatumW
open Matrix
variable {R : Type} [CommRing R]
namespace PI.SupportDatumW
theorem _root_.solution {m : Type} [Fintype m] [DecidableEq m] (P Q : Matrix m m R)
    (h : LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    ∃ G : Matrix m m R, P = Q * G := by
  have hcol : ∀ j, ∃ g : m → R, Q *ᵥ g = P.col j := fun j => by
    obtain ⟨g, hg⟩ := h (LinearMap.mem_range_self P.mulVecLin (Pi.single j 1))
    exact ⟨g, by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hg⟩
  choose g hg using hcol
  refine ⟨Matrix.of fun k j => g j k, ?_⟩
  ext i j
  have hij := congr_fun (hg j) i
  simp only [Matrix.col_apply] at hij
  rw [Matrix.mul_apply, ← hij]
  simp [Matrix.mulVec, dotProduct]
end PI.SupportDatumW
