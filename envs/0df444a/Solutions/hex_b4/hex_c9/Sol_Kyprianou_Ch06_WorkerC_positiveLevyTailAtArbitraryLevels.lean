-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.positiveLevyTailAtArbitraryLevels
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:28:59.828174+00:00
-- url     : https://prove2.me/submissions/fbe82e66-9cd1-4dc4-8785-39b79c9c0eb5

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hPos : ∃ u : NNReal, ∃ δ : Real, 0 < δ ∧ 0 < P {w | δ < X u w}) :
    ∀ K : Real, ∃ v : NNReal, 0 < P {w | K < X v w} := by
  obtain ⟨u,δ,hδ,hp⟩ := hPos
  have hpower (n : Nat) : 0 < P {w | ((n+1 : Nat) : Real)*δ <
      X (((n+1 : Nat) : NNReal)*u) w} := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      let s : NNReal := ((n+1 : Nat) : NNReal)*u
      let D : Set Omega := {w | ((n+1 : Nat) : Real)*δ < X s w}
      have hD : @MeasurableSet Omega (F s) D :=
        measurableSet_lt measurable_const (hAdapted s)
      have h := hIndependent s 1 (fun _ => u) (fun _ => Ioi δ) D
        (fun _ => measurableSet_Ioi) hD
      have he : {w : Omega | w ∈ D ∧ ∀ i : Fin 1, X (s+u) w-X s w ∈ Ioi δ} =
          {w | w ∈ D ∧ δ < X (s+u) w-X s w} := by
        ext w
        simp
      have hbase : {w : Omega | ∀ i : Fin 1, X u w ∈ Ioi δ} =
          {w | δ < X u w} := by ext w; simp
      rw [he,hbase] at h
      have hpos : 0 < P {w | w ∈ D ∧ δ < X (s+u) w-X s w} := by
        rw [h]
        exact ENNReal.mul_pos (ne_of_gt ih) (ne_of_gt hp)
      apply hpos.trans_le
      apply measure_mono
      intro w hw
      have ht : (((n+1+1 : Nat) : NNReal)*u) = s+u := by
        dsimp [s]
        push_cast
        ring
      change ((n+1+1 : Nat) : Real)*δ < X (((n+1+1 : Nat) : NNReal)*u) w
      rw [ht]
      have h₁ : ((n+1 : Nat) : Real)*δ < X s w := hw.1
      have h₂ : δ < X (s+u) w-X s w := hw.2
      push_cast at h₁ ⊢
      linarith
  intro K
  obtain ⟨n,hn⟩ := exists_nat_gt (K/δ)
  have hn' : K < ((n+1 : Nat) : Real)*δ := by
    have h := (div_lt_iff₀ hδ).mp hn
    push_cast
    nlinarith
  exact ⟨((n+1 : Nat) : NNReal)*u,(hpower n).trans_le
    (measure_mono (fun w hw => hn'.trans hw))⟩
