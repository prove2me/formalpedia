-- Prove2me | solution 1 for Kyprianou.Ch06.orderedPoissonSurvivingCountPrefixMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:05:17.124381+00:00
-- url     : https://prove2.me/submissions/3848861b-2115-495f-a0d4-95078be15643

import Theorems.hex_11.hex_0d.Thm_Kyprianou_Ch06_poissonCountPrefixSurvivalWeights
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Given monotone count paths from zero, the ordered count prefix is determined
by its successive increments. -/
private theorem prefix_iff (k : Nat) (a b : Fin (k+1) → Nat)
    (ha : Monotone a) (hb : Monotone b) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    (∀ i : Fin k, a i.succ - a i.castSucc = b i.succ - b i.castSucc) ↔
      ∀ i : Fin (k+1), a i = b i := by
  constructor
  · intro h i
    induction i using Fin.induction with
    | zero => rw [ha0,hb0]
    | succ j ih =>
      have h1 := ha (show j.castSucc ≤ j.succ by change j.val ≤ j.val + 1; omega)
      have h2 := hb (show j.castSucc ≤ j.succ by change j.val ≤ j.val + 1; omega)
      have h3 := h j
      omega
  · intro h i
    rw [h i.succ, h i.castSucc]

/-- The increment sum of a real-valued vector telescopes. -/
private theorem real_telescope (k : Nat) (f : Fin (k+1) → Real) :
    (∑ i : Fin k, (f i.succ - f i.castSucc)) = f (Fin.last k) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ f
  have h2 := Fin.sum_univ_castSucc f
  linarith

/-- Equality of all surviving count-prefix masses on an ordered grid. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (rho lambda : Real) (hrho : 0 < rho ∧ rho ≤ 1) (hlambda : 0 < lambda)
    (Ns Nf : NNReal → Omega → Nat)
    (hpath : ∀ᵐ w ∂P, Ns 0 w = 0 ∧ Nf 0 w = 0 ∧
      Monotone (fun t => Ns t w) ∧ Monotone (fun t => Nf t w))
    (hs : ∀ (k : Nat) (t : Fin (k+1) → NNReal) (c : Fin k → Nat), StrictMono t →
      P {w | ∀ i, Ns (t i.succ) w - Ns (t i.castSucc) w = c i} =
        ∏ i : Fin k, poissonMeasure
          (ENNReal.ofReal (lambda * rho * ((t i.succ - t i.castSucc : NNReal) : Real))).toNNReal {c i})
    (hf : ∀ (k : Nat) (t : Fin (k+1) → NNReal) (c : Fin k → Nat), StrictMono t →
      P {w | ∀ i, Nf (t i.succ) w - Nf (t i.castSucc) w = c i} =
        ∏ i : Fin k, poissonMeasure
          (ENNReal.ofReal (lambda * ((t i.succ - t i.castSucc : NNReal) : Real))).toNNReal {c i})
    (k : Nat) (t : Fin (k+1) → NNReal) (ht : StrictMono t) (ht0 : t 0 = 0)
    (a : Fin (k+1) → Nat) :
    P {w | ∀ i, Ns (t i) w = a i} *
      ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * (t (Fin.last k) : Real))) =
    P {w | ∀ i, Nf (t i) w = a i} *
      ENNReal.ofReal (rho ^ a (Fin.last k)) := by
  classical
  by_cases hgood : Monotone a ∧ a 0 = 0
  · let c : Fin k → Nat := fun i => a i.succ - a i.castSucc
    have eqPrefix (N : NNReal → Omega → Nat)
        (hN : ∀ᵐ w ∂P, N 0 w = 0 ∧ Monotone (fun s => N s w)) :
        P {w | ∀ i, N (t i) w = a i} =
          P {w | ∀ i : Fin k, N (t i.succ) w - N (t i.castSucc) w = c i} := by
      apply measure_congr
      filter_upwards [hN] with w hw
      apply propext
      change (∀ i, N (t i) w = a i) ↔ _
      exact (prefix_iff k (fun i => N (t i) w) a
        (hw.2.comp ht.monotone) hgood.1 (by rw [ht0, hw.1]) hgood.2).symm
    have hNs : ∀ᵐ w ∂P, Ns 0 w = 0 ∧ Monotone (fun t => Ns t w) :=
      hpath.mono fun _ hw => ⟨hw.1,hw.2.2.1⟩
    have hNf : ∀ᵐ w ∂P, Nf 0 w = 0 ∧ Monotone (fun t => Nf t w) :=
      hpath.mono fun _ hw => ⟨hw.2.1,hw.2.2.2⟩
    rw [eqPrefix Ns hNs, eqPrefix Nf hNf, hs k t c ht, hf k t c ht]
    have htime : (∑ i : Fin k, ((t i.succ - t i.castSucc : NNReal) : Real)) =
        (t (Fin.last k) : Real) := by
      have hsub (i : Fin k) : ((t i.succ - t i.castSucc : NNReal) : Real) = (t i.succ : Real) - (t i.castSucc : Real) := NNReal.coe_sub (ht.monotone (Fin.castSucc_le_succ i))
      simp_rw [hsub]
      simpa [ht0] using real_telescope k (fun i => (t i : Real))
    have hcount : (∑ i : Fin k, c i) = a (Fin.last k) := by
      apply Nat.cast_injective (R := Real)
      rw [Nat.cast_sum]
      have h := real_telescope k (fun i => (a i : Real))
      simp only [hgood.2, Nat.cast_zero, sub_zero] at h
      have hc (i : Fin k) : (c i : Real) = (a i.succ : Real) - (a i.castSucc : Real) := Nat.cast_sub (hgood.1 (Fin.castSucc_le_succ i))
      simp_rw [hc]
      exact h
    have h := Kyprianou.Ch06.poissonCountPrefixSurvivalWeights
      rho lambda hrho hlambda k (fun i => t i.succ - t i.castSucc) c
    rw [htime, hcount] at h
    exact h
  · have badPrefix (N : NNReal → Omega → Nat)
        (hN : ∀ᵐ w ∂P, N 0 w = 0 ∧ Monotone (fun s => N s w)) :
        P {w | ∀ i, N (t i) w = a i} = 0 := by
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [hN] with w hw
      apply propext
      change (∀ i, N (t i) w = a i) ↔ False
      refine ⟨fun he => hgood ?_, False.elim⟩
      exact ⟨fun i j hij => by rw [← he i, ← he j]; exact hw.2 (ht.monotone hij),
        by rw [← he 0, ht0, hw.1]⟩
    rw [badPrefix Ns (hpath.mono fun _ hw => ⟨hw.1,hw.2.2.1⟩),
      badPrefix Nf (hpath.mono fun _ hw => ⟨hw.2.1,hw.2.2.2⟩),zero_mul,zero_mul]
