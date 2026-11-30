-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedContactGeometricSurvival
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:21:20.428593+00:00
-- url     : https://prove2.me/submissions/7d9c20dc-3609-4f4a-85d0-c3c6ac29cb3d

import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Survival to the nth chronological contact has a geometric tail. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    ∀ n : Nat, P {w | T n w ≠ ⊤} = (P {w | T 1 w ≠ ⊤}) ^ n := by
  classical
  dsimp only
  let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
  have h := (Kyprianou.Ch06.WorkerC.markedContactIndexRegeneration P F X L
    hX hL hComplete hMarked).2
  change ∀ n : Nat, P {w | T n w ≠ ⊤} = (P {w | T 1 w ≠ ⊤}) ^ n
  intro n
  induction n with
  | zero =>
    have h0 (w : Omega) : T 0 w = 0 := by
      apply le_antisymm _ bot_le
      exact sInf_le ⟨0,Nat.zero_le _,rfl⟩
    simp [h0]
  | succ n ih =>
    have hr := h n 1 (by omega) Set.univ MeasurableSet.univ
      Set.univ MeasurableSet.univ
    have he : P {w | T (n+1) w ≠ ⊤} =
        P {w | T n w ≠ ⊤} * P {w | T 1 w ≠ ⊤} := by
      simpa only [mem_univ,and_true,true_and] using hr
    rw [he,ih,pow_succ]
