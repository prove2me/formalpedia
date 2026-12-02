-- Prove2me | solution 1 for BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative_of_cyclic_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:40.792862+00:00
-- url     : https://prove2.me/submissions/b7805ba0-07af-4661-8a64-2a1db8a48a84

-- Corrected statement of BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative.
-- The retired node's target silently dropped the hypothesis this statement needs
-- (see its description); here the hypothesis is an explicit binder of the theorem
-- below, so a re-export cannot lose it.  Source of record:
-- timepiece/BookProof/ChapterAbelianCyclicCommutant.lean (Lean 4.28) and timepiece331/BookProof/ChapterAbelianCyclicCommutant.lean (Lean 4.33.1).
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_6a.hex_a9.Def_ChapterLinftyMaximalAbelian
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_46.hex_0a.Def_ChapterSpectralCommutant
import Definitions.hex_87.hex_f3.Def_ChapterAbelianCyclicModel
import Mathlib
import Definitions.hex_a8.hex_ab.Def_ChapterAbelianCyclicCommutant
import Theorems.hex_ce.hex_bc.Thm_BookProof_ChapterAbelianCyclicCommutant_commutant_repSet_isCommutative_inc
open BookProof.ChapterAbelianCyclicCommutant


noncomputable section

open MeasureTheory Complex WeakDual


open BookProof.ChapterLinftyMultiplication BookProof.ChapterLinftyMaximalAbelian
open BookProof.ChapterAbelianGelfandModel BookProof.ChapterSpectralCommutant
open BookProof.ChapterAbelianCyclicModel


variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (pi : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (xi : H) (hcyc : DenseRange (repVec pi xi))
theorem solution (hcyc : DenseRange (repVec pi xi)) {S R : H →L[ℂ] H} (hS : S ∈ (repSet pi).centralizer) (hR : R ∈ (repSet pi).centralizer) : S * R = R * S := by
  exact BookProof.ChapterAbelianCyclicCommutant.commutant_repSet_isCommutative_inc (pi := pi) (xi := xi) (hcyc := hcyc) hS hR
