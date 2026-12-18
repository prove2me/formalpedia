-- Prove2me | solution 1 for YangMills.SpectralAudit.PvmCounterexample.badPVM_admits_data
-- status  : ACCEPTED   (disprove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T08:07:04.227094+00:00
-- url     : https://prove2.me/submissions/e5a7c4da-036f-4d0a-b450-e922827a5897

import Definitions.hex_f1.hex_f2.Def_YangMillsPvmCounterexample_Defs

open scoped Cardinal BigOperators ComplexConjugate
open Cardinal Function Set MeasureTheory
open YangMills.SpectralAudit.PvmCounterexample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- No `Data` can have the updated function as its all-set projection
assignment if `Q` fails idempotence at `x`. -/
theorem no_Data_of_not_idempotent (p : PVM E) (A : Set ℝ)
    (hA : ¬ MeasurableSet A) (Q : E →L[ℂ] E) (x : E)
    (hx : Q (Q x) ≠ Q x) :
    ¬ ∃ D : YangMills.SpectralAudit.PVM.Data E,
      D.E = (updatedPVM p A hA Q).proj := by
  rintro ⟨D, hE⟩
  have h := D.E_idem_apply A x
  rw [hE, updatedPVM_proj_at] at h
  exact hx h


theorem solution : ¬ ∃ D : YangMills.SpectralAudit.PVM.Data ℂ, D.E = badPVM.proj := by
  apply no_Data_of_not_idempotent basePVM badSet badSet_not_measurable
    ((2 : ℂ) • 1) 1
  norm_num [smul_apply]
