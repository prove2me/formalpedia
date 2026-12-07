-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_finite_extinction_equals_integer_zero_supremum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:07:51.57791+00:00
-- url     : https://prove2.me/submissions/8da7a01e-b9a2-48e3-81ed-30e640c2c558

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_23.hex_ad.Thm_Kyprianou_Ch10_Grey_no_zero_revival_at_fixed_time

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hY : HasIdentifiedMechanism Y T) (x : Time) :
    extinctionProbability Y x =
      ⨆ n : ℕ, Y.law x {w | Y.process ((n : Time) + 1) w = 0} := by
  let times (n : ℕ) : Time := (n : Time) + 1
  let δ (k : ℕ) : Time := 1 / ((k : Time) + 1)
  let E (j : ℕ × ℕ) := {w | (∀ r : Time, Tendsto (fun q : Time => Y.process q w)
    (nhdsWithin r (Ici r)) (nhds (Y.process r w))) ∧
    (∃ r : Time, r < times j.1 ∧ Y.process r w = 0) ∧
    (δ j.2 : Mass) ≤ Y.process (times j.1) w}
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hnull (j : ℕ × ℕ) : Y.law x (E j) = 0 :=
    Kyprianou.Ch10.Grey.no_zero_revival_at_fixed_time Y T hM hY x (times j.1) (δ j.2) (hδ j.2)
  have hAE : ∀ᵐ w ∂Y.law x, w ∉ ⋃ j, E j := by
    rw [ae_iff]
    rw [show {a | ¬ a ∉ ⋃ j, E j} = ⋃ j, E j from by ext a; simp]
    exact measure_iUnion_null_iff.mpr hnull
  have hrev : ∀ᵐ w ∂Y.law x, ∀ n : ℕ, ∀ r : Time, r < times n →
      Y.process r w = 0 → Y.process (times n) w = 0 := by
    filter_upwards [hCd x,hAE] with w hw hn
    intro n r hnt hr
    by_contra hz
    let m := Y.process (times n) w
    have hmp : 0 < m := pos_iff_ne_zero.mpr hz
    have hk : ∃ k : ℕ, (δ k : Mass) ≤ m := by
      by_cases ht : m = ⊤
      · exact ⟨0, by simp [ht]⟩
      have hmr : (0 : ℝ) < m.toReal := ENNReal.toReal_pos hmp.ne' ht
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hmr
      refine ⟨k, ?_⟩
      rw [← ENNReal.coe_toNNReal ht, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      simpa only [δ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast,
        ENNReal.coe_toNNReal_eq_toReal] using hk.le
    obtain ⟨k,hk⟩ := hk
    exact hn (mem_iUnion.mpr ⟨(n,k), hw.1,⟨r,hnt,hr⟩,hk⟩)
  let Z (n : ℕ) := {w | Y.process (times n) w = 0}
  have hunion : extinctionProbability Y x = Y.law x (⋃ n, Z n) := by
    unfold extinctionProbability
    apply measure_congr
    filter_upwards [hrev] with w h
    apply propext
    change (extinction Y w < ⊤) ↔ w ∈ ⋃ n, Z n
    constructor
    · intro hf
      let S := {r : Mass | r ≠ ⊤ ∧ 0 < r ∧ Y.process r.toNNReal w = 0}
      have hS : S.Nonempty := by
        by_contra hn
        have he := Set.not_nonempty_iff_eq_empty.mp hn
        change sInf S < ⊤ at hf
        simp [he] at hf
      obtain ⟨r,hr⟩ := hS
      obtain ⟨n,hnr⟩ := exists_nat_gt r.toNNReal
      have hnt : r.toNNReal < times n := hnr.trans_le (le_add_of_nonneg_right zero_le_one)
      exact mem_iUnion.mpr ⟨n,h n r.toNNReal hnt hr.2.2⟩
    · intro hf
      obtain ⟨n,hn⟩ := mem_iUnion.mp hf
      have hr : (0 : Time) < times n := by dsimp [times]; positivity
      have hrm : (times n : Mass) ∈ {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ Y.process t.toNNReal w = 0} := by
        simp only [mem_ofPred_eq, ENNReal.coe_pos, ENNReal.toNNReal_coe]
        exact ⟨ENNReal.coe_ne_top,hr,hn⟩
      exact lt_of_le_of_lt (sInf_le hrm) ENNReal.coe_lt_top
  change extinctionProbability Y x = ⨆ n, Y.law x (Z n)
  rw [hunion,measure_iUnion_eq_iSup_accumulate]
  congr 1
  funext n
  apply measure_congr
  filter_upwards [hrev] with w h
  apply propext
  change w ∈ accumulate Z n ↔ w ∈ Z n
  constructor
  · intro hw
    obtain ⟨k,hkn,hk⟩ := mem_accumulate.mp hw
    rcases eq_or_lt_of_le hkn with hh | hh
    · rwa [← hh]
    · have htn : times k < times n := by
        dsimp [times]
        exact add_lt_add_left (Nat.cast_lt.mpr hh) 1
      exact h n (times k) htn hk
  · exact fun h => mem_accumulate.mpr ⟨n,le_rfl,h⟩
