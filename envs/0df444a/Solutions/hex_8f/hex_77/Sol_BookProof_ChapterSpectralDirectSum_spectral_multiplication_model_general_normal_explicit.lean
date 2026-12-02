-- Prove2me | solution 1 for BookProof.ChapterSpectralDirectSum.spectral_multiplication_model_general_normal_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:10:00.616211+00:00
-- url     : https://prove2.me/submissions/0dbef49c-5bea-481c-97ba-286a903ca616

-- Corrected statement of BookProof.ChapterSpectralDirectSum.spectral_multiplication_model_general.
-- The retired node's target silently dropped the hypothesis this statement needs
-- (see its description); here the hypothesis is an explicit binder of the theorem
-- below, so a re-export cannot lose it.  Source of record:
-- timepiece/BookProof/ChapterSpectralDirectSum.lean (Lean 4.28) and timepiece331/BookProof/ChapterSpectralDirectSum.lean (Lean 4.33.1).
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_88.hex_1b.Def_ChapterSpectralMultiplication
import Definitions.hex_59.hex_78.Def_ChapterCyclicDecomposition
import Definitions.hex_12.hex_00.Def_ChapterCyclicDirectSum
import Mathlib
import Definitions.hex_ee.hex_6e.Def_ChapterSpectralDirectSum
import Theorems.hex_92.hex_ae.Thm_BookProof_ChapterSpectralDirectSum_spectral_multiplication_model_general_inc
open BookProof.ChapterSpectralDirectSum


noncomputable section

open MeasureTheory Complex


open BookProof.ChapterAbelianGelfandModel BookProof.ChapterSpectralMultiplication
open BookProof.ChapterCyclicDecomposition BookProof.ChapterCyclicDirectSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : IsStarNormal T) (xi : H)
theorem solution (hT : IsStarNormal T) : ∃ (S : Set H) (mu : S → Measure (spectrum ℂ T)) (V : ∀ x : S, Lp ℂ 2 (mu x) →ₗᵢ[ℂ] H), (∀ x : S, IsProbabilityMeasure (mu x)) ∧ IsHilbertSum ℂ (fun x : S => Lp ℂ 2 (mu x)) V ∧ (∀ (x : S) (u : Lp ℂ 2 (mu x)), V x (mulRep (mu x) (coordFn T) u) = T (V x u)) := by
  exact BookProof.ChapterSpectralDirectSum.spectral_multiplication_model_general_inc (T := T) (hT := hT)
