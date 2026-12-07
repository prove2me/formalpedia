-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.downward_bands_grid_null
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:27:12.48242+00:00
-- url     : https://prove2.me/submissions/92c8d5f1-7397-413d-ae89-c71c7ff745ec

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open Kyprianou.Ch10
set_option autoImplicit false

private theorem positive_time_in_one_regular_grid_cell
    (n b : ℕ) (τ : Time) (hτ : 0 < τ) (hb : τ ≤ b) :
    ∃ k : Fin (b * (n+1)), (k : ℕ) * (1 / (n+1 : Time)) < τ ∧
      τ ≤ (k : ℕ) * (1 / (n+1 : Time)) + (1 / (n+1 : Time)) := by
  let d : Time := (n+1 : Time)
  have hd : 0 < d := by dsimp [d]; positivity
  let v : Time := τ * d
  let j := ⌈v⌉₊
  have hj : 0 < j := Nat.ceil_pos.mpr (mul_pos hτ hd)
  let k := j - 1
  have hkj : k + 1 = j := Nat.sub_add_cancel (Nat.one_le_of_lt hj)
  have hjB : j ≤ b * (n+1) := by
    refine Nat.ceil_le.mpr ?_
    simpa [v,d,Nat.cast_mul] using mul_le_mul_of_nonneg_right hb hd.le
  refine ⟨⟨k,by omega⟩, ?_, ?_⟩
  · have hkv : (k : Time) < v := Nat.lt_ceil.mp (by omega)
    rw [show (n+1 : Time) = d from rfl,one_div, ← div_eq_mul_inv, div_lt_iff₀ hd]
    exact hkv
  · have hvj : v ≤ (j : Time) := Nat.le_ceil _
    have H := (le_div_iff₀ hd).mpr hvj
    rw [← hkj, Nat.cast_add, Nat.cast_one, div_eq_mul_one_div, add_mul, one_mul] at H
    exact H

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Time → Ω → Mass)
    (a b : Time) (g : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (p : ℕ → Mass)
    (hp : Tendsto (fun n => ((g n + 1 : ℕ) : Mass) * p n) atTop (𝓝 0))
    (hStep : ∀ (s : Time) (n : ℕ),
      P ({w | (a : Mass) ≤ X s w} ∩ {w | X (s + 1/(g n + 1 : Time)) w ≤ (b : Mass)}) ≤ p n) :
    P {w | ∃ t : Time, 0 < t ∧ ∃ d : Time, 0 < d ∧
      (∀ s < t, t < s+d → (a : Mass) ≤ X s w) ∧
      (∀ s ≥ t, s < t+d → X s w ≤ (b : Mass))} = 0 := by
  let d (j : ℕ) : Time := 1/(j+1 : Time)
  let E (B j : ℕ) : Set Ω := {w | ∃ t : Time, 0 < t ∧ t ≤ B ∧
    (∀ s < t, t < s+d j → (a : Mass) ≤ X s w) ∧
    (∀ s ≥ t, s < t+d j → X s w ≤ (b : Mass))}
  have hD (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  have hMesh : Tendsto (fun n => d (g n)) atTop (𝓝 0) := by
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hg
    apply NNReal.tendsto_coe.mp
    simpa [Function.comp_def,d] using H
  have hE (B j : ℕ) : P (E B j) = 0 := by
    have hSmall : ∀ᶠ n in atTop, d (g n) < d j := hMesh.eventually_lt_const (hD j)
    have hStepB : ∀ᶠ n in atTop, P (E B j) ≤ (B : Mass) * (((g n+1 : ℕ) : Mass) * p n) := by
      filter_upwards [hSmall] with n hn
      let h := d (g n)
      let m := B * (g n+1)
      let G (k : Fin m) := {w | (a : Mass) ≤ X ((k : ℕ) * h) w} ∩
        {w | X ((k : ℕ) * h+h) w ≤ (b : Mass)}
      have hCover : E B j ⊆ ⋃ k : Fin m, G k := by
        rintro w ⟨t,ht,hB,hpre,hpost⟩
        obtain ⟨k, h1, h2⟩ := positive_time_in_one_regular_grid_cell (g n) B t ht hB
        have h1' : (k : ℕ) * h < t := h1
        have h2' : t ≤ (k : ℕ) * h+h := h2
        have hpre' : t < (k : ℕ) * h + d j := h2'.trans_lt (add_lt_add_right hn _)
        have hpost' : (k : ℕ) * h+h < t+d j := add_lt_add h1' hn
        exact mem_iUnion.mpr ⟨k,hpre _ h1' hpre', hpost _ h2' hpost'⟩
      refine (measure_mono hCover).trans ((measure_iUnion_fintype_le P G).trans ?_)
      calc
        _ ≤ ∑ _k : Fin m, p n := Finset.sum_le_sum fun k _ => hStep ((k : ℕ)*h) n
        _ = _ := by simp [m,mul_assoc]
    have hRate : Tendsto (fun n => (B : Mass) * (((g n+1 : ℕ) : Mass) * p n)) atTop (𝓝 0) := by
      have H := (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top B)).continuousAt.tendsto.comp hp
      simpa only [Function.comp_def,mul_zero] using H
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hRate hStepB) bot_le
  have hEq : {w | ∃ t : Time, 0 < t ∧ ∃ d : Time, 0 < d ∧
      (∀ s < t, t < s+d → (a : Mass) ≤ X s w) ∧
      (∀ s ≥ t, s < t+d → X s w ≤ (b : Mass))} = ⋃ B : ℕ, ⋃ j : ℕ, E B j := by
    ext w
    constructor
    · rintro ⟨t,ht,e,he,hpre,hpost⟩
      obtain ⟨B,hB⟩ := exists_nat_ge t
      obtain ⟨j,hj⟩ := ((hMesh.eventually_lt_const he).exists)
      refine mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨g j,t,ht,hB,?_,?_⟩⟩
      · exact fun s hs hsd => hpre s hs (hsd.trans (add_lt_add_right hj _))
      · exact fun s hs hsd => hpost s hs (hsd.trans (add_lt_add_right hj _))
    · intro hw
      obtain ⟨B,hwB⟩ := mem_iUnion.mp hw
      obtain ⟨j,t,ht,_,hpre,hpost⟩ := mem_iUnion.mp hwB
      exact ⟨t,ht,d j,hD j,hpre,hpost⟩
  rw [hEq,measure_iUnion_null (fun B => measure_iUnion_null (hE B))]
