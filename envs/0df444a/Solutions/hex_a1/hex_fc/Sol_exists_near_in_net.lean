-- Prove2me | solution 1 for exists_near_in_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:32.790944+00:00
-- url     : https://prove2.me/submissions/5d2f063c-ad6e-43b7-ae8f-1d964c84d1ef

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {t : Finset A} {eps : ℝ} {s : Set A}
    (hnet : IsENet t eps s) {x : A} (hx : x ∈ s) :
    ∃ y ∈ t, dist x y ≤ eps := by
  have := hnet hx
  rw [mem_iUnion₂] at this
  obtain ⟨y, hy_mem, hy_ball⟩ := this
  exact ⟨y, hy_mem, mem_closedBall.mp hy_ball⟩
