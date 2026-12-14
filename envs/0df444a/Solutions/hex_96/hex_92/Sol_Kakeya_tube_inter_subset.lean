-- Prove2me | solution 1 for Kakeya.tube_inter_subset
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:04:26.140474+00:00
-- url     : https://prove2.me/submissions/f89fd531-7883-4a0d-b4fd-407085b7ca00

/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/
import Mathlib
import Definitions.hex_e8.hex_95.Def_Kakeya_Strip_Defs
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs
import Theorems.hex_60.hex_2b.Thm_Kakeya_mem_rect_iff

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



lemma rotLin_apply (θ : ℝ) (x : Fin 2 → ℝ) :
    rotLin θ x = ![Real.cos θ * x 0 + Real.sin θ * x 1,
                   -Real.sin θ * x 0 + Real.cos θ * x 1] := by
  rw [rotLin, Matrix.toLin'_apply]
  ext i; fin_cases i <;>
    simp [rotM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Composition of rotations. -/
lemma rotLin_comp (α β : ℝ) (x : Fin 2 → ℝ) :
    rotLin α (rotLin β x) = rotLin (α + β) x := by
  rw [rotLin_apply α (rotLin β x), rotLin_apply β x, rotLin_apply (α + β) x]
  ext i; fin_cases i <;>
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_add, Real.sin_add]
    ring_nf

lemma rotLin_zero (x : Fin 2 → ℝ) : rotLin 0 x = x := by
  rw [rotLin_apply]
  ext i; fin_cases i <;> simp

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya



lemma solution {h θ φ : ℝ} (a b : Fin 2 → ℝ) :
    rotLin θ '' (tube h θ a ∩ tube h φ b) ⊆
      hstrip h ((rotLin θ a) 1) ∩
        astrip (-Real.sin (φ - θ)) (Real.cos (φ - θ)) h ((rotLin φ b) 1) := by
  rintro q ⟨p, ⟨hp1, hp2⟩, rfl⟩
  constructor
  · have h2 : |(rotLin θ (p - a)) 1| ≤ h := ((mem_rect_iff h _).mp hp1).2
    rw [map_sub] at h2
    show |(rotLin θ p) 1 - (rotLin θ a) 1| ≤ h
    simpa using h2
  · have h2 : |(rotLin φ (p - b)) 1| ≤ h := ((mem_rect_iff h _).mp hp2).2
    have hpq : rotLin (-θ) (rotLin θ p) = p := by
      rw [rotLin_comp (-θ) θ p, neg_add_cancel, rotLin_zero]
    have hsub : rotLin φ (p - b) = rotLin (φ - θ) (rotLin θ p) - rotLin φ b := by
      rw [map_sub]
      conv_lhs => rw [← hpq]
      rw [rotLin_comp]
      ring_nf
    rw [hsub] at h2
    rw [rotLin_apply] at h2
    simp only [Fin.isValue, Matrix.cons_val_one, Pi.sub_apply] at h2
    exact h2
