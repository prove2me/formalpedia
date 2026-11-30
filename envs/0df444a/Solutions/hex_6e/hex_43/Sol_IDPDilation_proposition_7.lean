-- Prove2me | solution 1 for IDPDilation.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:39:44.241209+00:00
-- url     : https://prove2.me/submissions/682c5221-94ab-47a3-aa90-a0ec0cded40e

import Theorems.hex_27.hex_45.Thm_IDPDilation_proposition_7_sufficiency
import Theorems.hex_da.hex_38.Thm_IDPDilation_proposition_7_necessity

open FourBlockIP.FPT

theorem solution (cls : MatrixClass) (hcls : ClosedUnderInvertingColumns cls)
    (M : ℕ) (hM : 0 < M) :
    IDPAfterDilation cls M ↔
      ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ cls →
        ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
          Module.finrank ℝ L.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L} :=
  ⟨fun hIDP m n A hA f r L hL =>
      IDPDilation.proposition_7_sufficiency cls M hM hIDP hcls A hA f r L hL,
    fun h => IDPDilation.proposition_7_necessity cls M hM h⟩
