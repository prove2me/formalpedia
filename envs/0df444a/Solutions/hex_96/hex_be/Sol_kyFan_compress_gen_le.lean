-- Prove2me | solution 1 for kyFan_compress_gen_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:21:23.041757+00:00
-- url     : https://prove2.me/submissions/6303b8c1-6d17-4520-b3c8-97c4c027c6a0

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8b.hex_1d.Thm_inner_compress_gen

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x) (m : ℕ) (A : E →L[ℂ] E) :
    kyFan m (π ∘L A ∘L ι) ≤ kyFan m A := by
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun v => iSup_le fun hv => ?_
  have hw : Orthonormal ℂ (fun i => ι (v i)) := by
    rw [orthonormal_iff_ite] at hv ⊢
    intro i j
    rw [hadj, hπι, hv i j]
  refine le_trans (le_of_eq ?_) (le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le _
    (le_iSup_of_le hw le_rfl))))
  unfold diagSum
  simp only [inner_compress_gen hadj]
