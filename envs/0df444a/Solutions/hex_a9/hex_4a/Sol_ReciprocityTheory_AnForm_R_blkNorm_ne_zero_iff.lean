-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.blkNorm_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:01:06.80632+00:00
-- url     : https://prove2.me/submissions/4bd3fcd2-f7e2-4ba5-9508-adebcff4c56c

import Definitions.hex_bf.hex_39.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ContinuousOnOfCharts
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_ab.hex_96.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemBasicOpenSecHomIff
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
theorem _root_.solution (z : (Σ k, ι k) → ℂ) (q : Σ k, ι k) : blkNorm z q ≠ 0 ↔ z q ≠ 0  := by
  unfold ReciprocityTheory.AnForm.R.blkNorm
  constructor
  · intro h hz
    apply h
    simp [hz]
  · intro hz
    have hq : 0 < Complex.normSq (z q) := Complex.normSq_pos.mpr hz
    have hs : Complex.normSq (z q) ≤ ∑ j, Complex.normSq (z ⟨q.fst, j⟩) := by
      have := Finset.single_le_sum (f := fun j => Complex.normSq (z ⟨q.fst, j⟩))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ q.snd)
      simpa using this
    exact div_ne_zero hq.ne' (lt_of_lt_of_le hq hs).ne'

