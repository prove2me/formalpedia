-- Prove2me | solution 1 for ssc_d1_residue_accuracy
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:49.37685+00:00
-- url     : https://prove2.me/submissions/0750d92a-dfc2-4f82-ab7d-9f9a86a96dd3

import Definitions.hex_92.hex_ea.Def_SscResidues
import Theorems.hex_e0.hex_92.Thm_ssc_d1_rational_residue
private theorem accuracy_of_residue {p : ℕ} {x y : ℚ} (same : Ssc.D1.sameResidue p x y) :
    padicNorm 2 (x-y) ≤ 1/(2:ℚ)^p := by
  obtain ⟨hx,hy,eq⟩ := same
  let a : Ssc.D1.dyadicIntegers := ⟨x,hx⟩
  let b : Ssc.D1.dyadicIntegers := ⟨y,hy⟩
  have ha := ssc_d1_rational_residue p a b
  have hb := ssc_d1_rational_residue p b b
  exact ha.2.mp (ha.1.symm.trans (eq.trans hb.1))

private theorem residue_of_accuracy {p : ℕ} {x y : ℚ} (hy : y ∈ Ssc.D1.dyadicIntegers)
    (near : padicNorm 2 (x-y) ≤ 1/(2:ℚ)^p) : Ssc.D1.sameResidue p x y := by
  have one : 1/(2:ℚ)^p ≤ 1 := by
    have pos : 1 ≤ (2:ℚ)^p := one_le_pow₀ (by decide)
    exact (div_le_one₀ (by positivity)).mpr pos
  have diff : x-y ∈ Ssc.D1.dyadicIntegers := near.trans one
  have hx : x ∈ Ssc.D1.dyadicIntegers := by simpa using Ssc.D1.dyadicIntegers.add_mem diff hy
  let a : Ssc.D1.dyadicIntegers := ⟨x,hx⟩
  let b : Ssc.D1.dyadicIntegers := ⟨y,hy⟩
  have ha := ssc_d1_rational_residue p a b
  have hb := ssc_d1_rational_residue p b b
  exact ⟨hx,hy,ha.1.trans ((ha.2.mpr near).trans hb.1.symm)⟩

theorem solution (p : ℕ) (x y : ℚ) : Ssc.D1.sameResidue p x y ↔
    y ∈ Ssc.D1.dyadicIntegers ∧ padicNorm 2 (x-y) ≤ 1/(2:ℚ)^p := by
  exact ⟨fun h => ⟨h.2.1,accuracy_of_residue h⟩,fun h => residue_of_accuracy h.1 h.2⟩
