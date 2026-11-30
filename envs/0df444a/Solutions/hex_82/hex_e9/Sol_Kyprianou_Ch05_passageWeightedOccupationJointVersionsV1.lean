-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeightedOccupationJointVersionsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:06:32.968803+00:00
-- url     : https://prove2.me/submissions/1ef0998a-1aba-416b-9224-4f94610a2ca2

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_0f.hex_4e.Thm_Kyprianou_Ch05_killedStrictClockMeasurableVersionV1
import Theorems.hex_49.hex_bf.Thm_Kyprianou_Ch04_levyJointMeasurableVersionV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (alpha beta x : ℝ) (hx : 0 ≤ x) :
    ∃ F G : ℝ × Omega → ℝ, Measurable F ∧ Measurable G ∧
      (∀ p, 0 ≤ F p) ∧ (∀ p, 0 ≤ G p) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ,
        F (t,w) = (if x < Y t.toNNReal w ∧
            (t.toNNReal : WithTop NNReal) < death w
          then Real.exp (-alpha*t-beta*Y t.toNNReal w) else 0) ∧
        G (t,w) = (if PassageFinite Y death x w ∧
            ((passageFiniteTime Y death x w + t.toNNReal : NNReal) : WithTop NNReal) < death w
          then Real.exp (-alpha * ((passageFiniteTime Y death x w + t.toNNReal : NNReal) : ℝ)
            - beta * Y (passageFiniteTime Y death x w + t.toNNReal) w) else 0))  := by
  classical
  obtain ⟨C,hC,hCa⟩ := killedStrictClockMeasurableVersionV1 P Y death eta hKilled x hx
  obtain ⟨Z,hZ,hZa⟩ := Kyprianou.Ch04.levyJointMeasurableVersionV1 P Y hKilled.1.1
  let r : ℝ × Omega → NNReal := fun p => (C p.2).toNNReal + p.1.toNNReal
  let v : ℝ × Omega → ℝ := fun p => Z p.1.toNNReal p.2
  let u : ℝ × Omega → ℝ := fun p => Z (r p) p.2
  have hr : Measurable r := (hC.comp measurable_snd).ennreal_toNNReal.add
    measurable_fst.real_toNNReal
  have hv : Measurable v := hZ.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hu : Measurable u := hZ.comp (hr.prodMk measurable_snd)
  have hd : Measurable (fun p : ℝ × Omega => death p.2) :=
    hKilled.2.2.1.comp measurable_snd
  have ht : Measurable (fun p : ℝ × Omega => (p.1.toNNReal : WithTop NNReal)) := by fun_prop
  have hrc : Measurable (fun p : ℝ × Omega => (r p : WithTop NNReal)) := by fun_prop
  let F : ℝ × Omega → ℝ := fun p =>
    if x < v p ∧ (p.1.toNNReal : WithTop NNReal) < death p.2
    then Real.exp (-alpha*p.1-beta*v p) else 0
  let G : ℝ × Omega → ℝ := fun p =>
    if C p.2 ≠ ⊤ ∧ (r p : WithTop NNReal) < death p.2
    then Real.exp (-alpha*(r p : ℝ)-beta*u p) else 0
  have hF : Measurable F := Measurable.ite
    ((measurableSet_lt measurable_const hv).inter (measurableSet_lt ht hd))
    (by fun_prop) measurable_const
  have hG : Measurable G := Measurable.ite
    ((measurableSet_eq_fun (hC.comp measurable_snd)
      (measurable_const : Measurable (fun _ : ℝ × Omega => (⊤ : ENNReal)))).compl.inter
      (measurableSet_lt hrc hd)) (by fun_prop) measurable_const
  refine ⟨F,G,hF,hG,?_,?_,?_⟩
  · intro p; dsimp [F]; split_ifs <;> positivity
  · intro p; dsimp [G]; split_ifs <;> positivity
  · filter_upwards [hCa,hZa] with w hw hz
    intro t
    have hclock : (C w).toNNReal = passageFiniteTime Y death x w :=
      congrArg ENNReal.toNNReal hw
    have hfin : C w ≠ ⊤ ↔ PassageFinite Y death x w := by
      rw [hw]; rfl
    constructor
    · simp only [F,v,hz] <;> rfl
    · simp only [G,r,u,hclock,hfin,hz] <;> rfl
