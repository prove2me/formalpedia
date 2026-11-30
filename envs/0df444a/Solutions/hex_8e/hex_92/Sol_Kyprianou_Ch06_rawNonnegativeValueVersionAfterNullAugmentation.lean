-- Prove2me | solution 1 for Kyprianou.Ch06.rawNonnegativeValueVersionAfterNullAugmentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:46:03.190702+00:00
-- url     : https://prove2.me/submissions/112d072b-a718-492a-886b-60e34beb1b0c

import Theorems.hex_23.hex_cc.Thm_Kyprianou_Ch06_rawEventVersionAfterNullAugmentation
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A nonnegative real observable in a null-augmented sigma algebra admits a raw measurable version. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega] (P : Measure Omega)
    (H : MeasurableSpace Omega) (g : Omega → NNReal)
    (hg : @Measurable Omega NNReal
      (H ⊔ MeasurableSpace.generateFrom {S : Set Omega | ∃ N : Set Omega,
        @MeasurableSet Omega m N ∧ P N = 0 ∧ S ⊆ N}) inferInstance g) :
    ∃ v : Omega → NNReal, @Measurable Omega NNReal H inferInstance v ∧ v =ᵐ[P] g := by
  classical
  let qval (q : ℚ) := Real.toNNReal (q:ℝ)
  let A (q : ℚ) : Set Omega := {w | qval q ≤ g w}
  have hA (q : ℚ) := @rawEventVersionAfterNullAugmentation Omega m P H (A q)
    (hg (measurableSet_Ici (a := qval q)))
  choose B hB hEq using hA
  let f (q : ℚ) (w : Omega) : ENNReal := if w ∈ B q then (qval q:ENNReal) else 0
  have hf (q : ℚ) : @Measurable Omega ENNReal H inferInstance (f q) :=
    Measurable.ite (hB q) measurable_const measurable_const
  let v (w : Omega) := (⨆ q : ℚ, f q w).toNNReal
  refine ⟨v,(Measurable.iSup hf).ennreal_toNNReal,?_⟩
  filter_upwards [ae_all_iff.mpr hEq] with w hw
  have hle : (⨆ q : ℚ, f q w) ≤ (g w:ENNReal) := by
    apply iSup_le
    intro q
    unfold f
    split_ifs with hq
    · exact ENNReal.coe_le_coe.mpr ((Iff.of_eq (hw q)).mpr hq)
    · exact bot_le
  have he : (⨆ q : ℚ, f q w) = (g w:ENNReal) := by
    apply le_antisymm hle
    by_contra! h
    let z : ENNReal := ⨆ q : ℚ, f q w
    have hz : z ≠ ⊤ := ne_of_lt (h.trans_le le_top)
    have hzco : (z.toNNReal:ENNReal) = z := ENNReal.coe_toNNReal hz
    have hh : z < (g w:ENNReal) := h
    rw [← hzco] at hh
    have hreal : (z.toNNReal:ℝ) < (g w:ℝ) :=
      NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hh)
    obtain ⟨q,hq,hqg⟩ := exists_rat_btwn hreal
    have hq0 : 0 ≤ (q:ℝ) := (NNReal.coe_nonneg _).trans hq.le
    have hqr : (qval q:ℝ) = q := Real.coe_toNNReal _ hq0
    have hmem : w ∈ A q := by
      change qval q ≤ g w
      apply NNReal.coe_le_coe.mp
      rw [hqr]
      exact hqg.le
    have hBq := (Iff.of_eq (hw q)).mp hmem
    have hfq : (qval q:ENNReal) ≤ z := by
      have hfq := le_iSup (fun q => f q w) q
      change f q w ≤ z at hfq
      unfold f at hfq
      rw [if_pos (show w ∈ B q from hBq)] at hfq
      exact hfq
    rw [← hzco] at hfq
    have hqr' := NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hfq)
    rw [hqr] at hqr'
    exact (not_le_of_gt hq) hqr'
  unfold v
  rw [he,ENNReal.toNNReal_coe]
