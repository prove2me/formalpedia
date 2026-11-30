-- Prove2me | solution 1 for Kyprianou.Ch06.geometricTimeRandomWalkSignedFactorsWithTies
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:34:49.797127+00:00
-- url     : https://prove2.me/submissions/40e887a0-3dd2-4016-a6f2-2a29a76ad4fb

import Theorems.hex_f1.hex_67.Thm_Kyprianou_Ch06_geometricWalkSelectorsMeasurable
import Theorems.hex_41.hex_a2.Thm_Kyprianou_Ch06_geometricWalkJointLogAndRoots
import Theorems.hex_1b.hex_6f.Thm_Kyprianou_Ch06_geometricWalkFirstMaximumSplit
import Theorems.hex_85.hex_54.Thm_Kyprianou_Ch06_geometricWalkStrictWeakSignedLogAndRoots
import Theorems.hex_72.hex_e4.Thm_Kyprianou_Ch06_geometricWalkLastMaximumSplit
import Theorems.hex_28.hex_fe.Thm_Kyprianou_Ch06_geometricWalkWeakStrictSignedLogAndRoots
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    Measurable high ∧ Measurable low ∧ Measurable G ∧
    Measurable D ∧ Measurable Gfirst ∧ Measurable Dfirst ∧ Measurable N ∧

    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ Gamma omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Gamma omega) omega) : Complex)) ∂P) =
      Complex.exp (-
        ∑' n : Nat,
          ((↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (1 - (↑(s ^ (n + 1)) : Complex) *
              (∫ omega, Complex.exp (Complex.I *
                  (↑(theta * S (n + 1) omega) : Complex))
                ∂P))))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real),
        IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ Gamma omega) : Complex) *
              Complex.exp (Complex.I * (↑(theta * S (Gamma omega) omega) : Complex)) ∂P) =
          (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧

    (∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A ∧
        (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B} =
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A} *
      P {omega | (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B}) ∧
    (Measure.map (fun omega => (Gamma omega - Gfirst omega,
      S (Gamma omega) omega - S (Gfirst omega) omega)) P =
      Measure.map (fun omega => (D omega, S (D omega) omega)) P) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ Gfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Gfirst omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if 0 < S (n + 1) omega then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ D omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (D omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if S (n + 1) omega ≤ 0 then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ Gfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Gfirst omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ D omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (D omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {omega | (G omega, S (G omega) omega) ∈ A ∧
        (Gamma omega - G omega, S (Gamma omega) omega - S (G omega) omega) ∈ B} =
      P {omega | (G omega, S (G omega) omega) ∈ A} *
      P {omega | (Gamma omega - G omega, S (Gamma omega) omega - S (G omega) omega) ∈ B}) ∧
    (Measure.map (fun omega => (Gamma omega - G omega,
      S (Gamma omega) omega - S (G omega) omega)) P =
      Measure.map (fun omega => (Dfirst omega, S (Dfirst omega) omega)) P) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if 0 ≤ S (n + 1) omega then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ Dfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Dfirst omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if S (n + 1) omega < 0 then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ Dfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Dfirst omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) := by
  obtain ⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6⟩ :=
    Kyprianou.Ch06.geometricWalkSelectorsMeasurable
      P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  obtain ⟨h1_0, h1_1⟩ :=
    Kyprianou.Ch06.geometricWalkJointLogAndRoots
      P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  obtain ⟨h2_0, h2_1⟩ :=
    Kyprianou.Ch06.geometricWalkFirstMaximumSplit
      P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  obtain ⟨h3_0, h3_1, h3_2, h3_3⟩ :=
    Kyprianou.Ch06.geometricWalkStrictWeakSignedLogAndRoots
      P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  obtain ⟨h4_0, h4_1⟩ :=
    Kyprianou.Ch06.geometricWalkLastMaximumSplit
      P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  obtain ⟨h5_0, h5_1, h5_2, h5_3⟩ :=
    Kyprianou.Ch06.geometricWalkWeakStrictSignedLogAndRoots
      P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  exact ⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h1_0, h1_1, h2_0, h2_1, h3_0, h3_1, h3_2, h3_3, h4_0, h4_1, h5_0, h5_1, h5_2, h5_3⟩
