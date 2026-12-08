-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.pair_deterministic_restart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:55:15.120793+00:00
-- url     : https://prove2.me/submissions/508a4b9d-9706-4ead-8e16-c96072d0692d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic
import Theorems.hex_b3.hex_14.Thm_Noba2018_Periodic_Bridges_pair_coordinate_vector_restricted_law
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    (P.restrict A).map (fun w u =>
      (L.X (s+u) w - L.X s w,count T (s+u) w - count T s w)) =
        P A • P.map (fun w u => (L.X u w,count T u w)) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let X := L.X
  let N := count T
  let J (u : ℝ≥0) (w : Ω) (t : ℝ≥0) : ℝ × ℕ :=
    (X (u+t) w-X u w,N (u+t) w-N u w)
  let Y (w : Ω) (t : ℝ≥0) : ℝ × ℕ := (X t w,N t w)
  have hX (u : ℝ≥0) : Measurable (X u) := (L.adapted u).mono (𝓕.le u) le_rfl
  have hN (u : ℝ≥0) : Measurable (N u) := hT.2.2.2.2.1.measurable
  have hJ : Measurable (J s) := measurable_pi_lambda _ fun _ =>
    ((hX _).sub (hX _)).prodMk ((hN _).sub (hN _))
  have hY : Measurable Y := measurable_pi_lambda _ fun _ => (hX _).prodMk (hN _)
  let μ := (P.restrict A).map (J s)
  let ν := P A • P.map Y
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hEq : μ univ = ν univ := by
    rw [show μ = (P.restrict A).map (J s) from rfl, Measure.map_apply hJ MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    simp [ν,Measure.smul_apply,smul_eq_mul,Measure.map_apply hY MeasurableSet.univ]
  change μ = ν
  apply ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders _ hEq
  intro C hC
  rcases (mem_measurableCylinders C).1 hC with ⟨I,B,hB,rfl⟩
  let S := insert (0:ℝ≥0) I
  let n := S.card
  have hnp : 0 < n := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let e : Fin n ≃o S := S.orderIsoOfFin rfl
  let t : ℕ → ℝ≥0
    | 0 => 0
    | j+1 => (e ⟨min j (n-1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩).val
  have ht0 : t 0 = 0 := rfl
  have ht : Monotone t := by
    intro i j hij
    cases i with
    | zero => change (0:ℝ≥0) ≤ _; simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        change (e _).val ≤ (e _).val
        apply e.monotone
        exact min_le_min_right _ (Nat.le_of_succ_le_succ hij)
  let ek (i : I) := e.symm ⟨i.val,Finset.mem_insert_of_mem i.property⟩
  have hCoord (i : I) : t ((ek i).val+1) = i.val := by
    change (e ⟨min (ek i).val (n-1),_⟩).val = _
    have h : min (ek i).val (n-1) = (ek i).val := min_eq_left (by omega)
    rw [show (⟨min (ek i).val (n-1),_⟩ : Fin n) = ek i from Fin.ext h]
    simp [ek]
  let f (z : Fin n → ℝ × ℕ) (i : I) := z (ek i)
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have h lawu : Measurable (fun w (i : Fin n) => J lawu w (t (i+1))) :=
    measurable_pi_lambda _ fun _ => ((hX _).sub (hX _)).prodMk ((hN _).sub (hN _))
  have h₀ : Measurable (fun w (i : Fin n) => Y w (t (i+1))) :=
    measurable_pi_lambda _ fun _ => (hX _).prodMk (hN _)
  have H := Noba2018.Periodic.Bridges.pair_coordinate_vector_restricted_law
    L r T hT hCount s t ht ht0 A hA n
  change (P.restrict A).map (fun w (i : Fin n) => J s w (t (i+1))) =
    P A • P.map (fun w (i : Fin n) => Y w (t (i+1))) at H
  have H' := congrArg (Measure.map f) H
  rw [Measure.map_map hf (h s),Measure.map_smul,Measure.map_map hf h₀] at H'
  have step {V : Ω → ℝ≥0 → ℝ × ℕ} (hV : Measurable V) (Q : Measure Ω) :
      Q.map V (cylinder I B) = Q.map (fun w (i : I) => V w i.val) B := by
    have hm : Measurable (fun w (i : I) => V w i.val) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp hV
    rw [Measure.map_apply hV (hB.cylinder I),Measure.map_apply hm hB]
    rfl
  change ((P.restrict A).map (J s)) (cylinder I B) = (P A • P.map Y) (cylinder I B)
  rw [Measure.smul_apply,step hJ,step hY]
  have equal := congrArg (fun Q : Measure (I → ℝ × ℕ) => Q B) H'
  simpa only [Function.comp_def,f,hCoord,Measure.smul_apply] using equal
