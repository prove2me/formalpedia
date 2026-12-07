-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.reconstructed_population_survives_forever
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:47:34.360486+00:00
-- url     : https://prove2.me/submissions/6a574a1d-3802-47cc-88db-7b905ce781cb

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_e3.hex_ec.Thm_Kyprianou_Ch10_Grey_tilted_population_path_is_bounded_away_from_zero
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hY : HasIdentifiedMechanism Y T) (ρ : ℝ) (x : Time)
    (ν : Measure (Time → Mass))
    (hLaw : ∀ n : Time, ν.map (fun p => fun s : Iic n => p s) =
        ((Y.law x).withDensity (populationDensity Y ρ x n)).map
          (fun w => fun s : Iic n => Y.process s.1 w)) :
    let d := fun (t : Time) (n : ℕ) => (Nat.ceil ((t : ℝ)*(2 : ℝ)^n) : Time) / (2 : Time)^n
    let R := fun (p : Time → Mass) (t : Time) =>
      limsup (fun n : ℕ => p (min (d t n) (t+1))) atTop
    ∀ᵐ p ∂ν, ∀ t : Time, R p t ≠ 0 := by
  classical
  let d := fun (t : Time) (n : ℕ) => (Nat.ceil ((t : ℝ)*(2 : ℝ)^n) : Time) / (2 : Time)^n
  let R := fun (p : Time → Mass) (t : Time) =>
    limsup (fun n : ℕ => p (min (d t n) (t+1))) atTop
  let S : Set Time := range (fun a : ℕ × ℕ => (a.1 : Time) / (2 : Time)^a.2)
  let I (n : ℕ) := ↥(S ∩ Iic (n : Time))
  haveI hI (n : ℕ) : Countable (I n) := ((countable_range _).mono (inter_subset_left : S ∩ _ ⊆ S)).to_subtype
  let δ (k : ℕ) : Time := 1 / ((k : Time)+1)
  let E (n : ℕ) := {p : Time → Mass | ∀ k : ℕ, ∃ i : I n, p i.1 ≤ (δ k : Mass)}
  have hnull (n : ℕ) : ν (E n) = 0 := by
    let A : Set (Iic (n : Time) → Mass) := {p | ∀ k : ℕ, ∃ i : I n, p ⟨i.1,i.2.2⟩ ≤ (δ k : Mass)}
    let P := fun (p : Time → Mass) (r : Iic (n : Time)) => p r
    let Q := fun (w : Ω) (r : Iic (n : Time)) => Y.process r.1 w
    have hA : MeasurableSet A := by
      have he : A = ⋂ k : ℕ, ⋃ i : I n, {p | p ⟨i.1,i.2.2⟩ ≤ (δ k : Mass)} := by
        ext p
        simp [A]
      rw [he]
      exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun i =>
        measurableSet_le (measurable_pi_apply (⟨i.1,i.2.2⟩ : Iic (n : Time))) measurable_const
    have hP : Measurable P := measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hQ : Measurable Q := measurable_pi_lambda _ fun i => Y.measurable_coordinate _
    change ν (P ⁻¹' A) = 0
    rw [← Measure.map_apply hP hA, hLaw (n : Time), Measure.map_apply hQ hA]
    exact Kyprianou.Ch10.Grey.tilted_population_path_is_bounded_away_from_zero Y T hM hY ρ x
      (n : Time) (fun i : I n => i.1) (fun _ _ h => h) (fun i => i.2.2)
  have hgood : ∀ᵐ p ∂ν, ∀ n : ℕ, p ∉ E n := by
    apply ae_all_iff.mpr
    intro n
    rw [ae_iff]
    rw [show {a | ¬ a ∉ E n} = E n by ext a; simp]
    exact hnull n
  filter_upwards [hgood] with p hp
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hh : ¬ ∀ k : ℕ, ∃ i : I n, p i.1 ≤ (δ k : Mass) := hp n
  push Not at hh
  obtain ⟨k,hk⟩ := hh
  have hd := AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t
  have hnear : ∀ᶠ j : ℕ in atTop, d t j < min (n : Time) (t+1) :=
    hd.eventually (Iio_mem_nhds (lt_min hn (lt_add_of_pos_right t zero_lt_one)))
  have hval : ∀ᶠ j : ℕ in atTop, (δ k : Mass) ≤ p (min (d t j) (t+1)) := by
    filter_upwards [hnear] with j hj
    have h1 : d t j < (n : Time) := hj.trans_le (min_le_left _ _)
    have h2 : d t j ≤ t+1 := (hj.trans_le (min_le_right _ _)).le
    have hS : d t j ∈ S := ⟨(Nat.ceil ((t : ℝ)*(2 : ℝ)^j),j),rfl⟩
    rw [min_eq_left h2]
    exact (hk ⟨d t j,hS,h1.le⟩).le
  have hlow : (δ k : Mass) ≤ R p t := le_limsup_of_frequently_le' hval.frequently
  have hδ : 0 < (δ k : Mass) := ENNReal.coe_pos.mpr (by dsimp [δ]; positivity)
  exact (hδ.trans_le hlow).ne'
