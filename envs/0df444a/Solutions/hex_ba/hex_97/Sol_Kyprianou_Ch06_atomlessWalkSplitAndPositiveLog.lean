-- Prove2me | solution 1 for Kyprianou.Ch06.atomlessWalkSplitAndPositiveLog
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:21:38.764803+00:00
-- url     : https://prove2.me/submissions/1e41f976-7c09-461c-8865-e4f67d8164de

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Theorems.hex_1b.hex_6f.Thm_Kyprianou_Ch06_geometricWalkFirstMaximumSplit
import Theorems.hex_85.hex_54.Thm_Kyprianou_Ch06_geometricWalkStrictWeakSignedLogAndRoots
import Theorems.hex_f1.hex_67.Thm_Kyprianou_Ch06_geometricWalkSelectorsMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false


private theorem noTies {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w - S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hAtom : ∀ x : Real, P {w | S 1 w = x} = 0) :
    ∀ᵐ w ∂P, Function.Injective (fun n => S n w) := by
  let mu := P.map (S 1)
  letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  have hm (x : Real) : mu {x} = 0 := by
    rw [Measure.map_apply (hS 1) (measurableSet_singleton x)]
    exact hAtom x
  have hsum (l : Nat) : (Measure.pi (fun _ : Fin (l+1) => mu))
      {v | ∑ i, v i = (0:Real)} = 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l+1) => Real) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (l+1) => mu) 0
    let B : Set (Real × (Fin l → Real)) := {z | z.1 + ∑ i, z.2 i = 0}
    have hB : MeasurableSet B := measurableSet_eq_fun (by fun_prop) measurable_const
    have hpre : e ⁻¹' B = {v | ∑ i, v i = (0:Real)} := by
      ext v
      change (v 0 + ∑ i : Fin l, v ((0 : Fin (l+1)).succAbove i) = 0) ↔ _
      rw [← Fin.sum_univ_succAbove]
      rfl
    rw [← hpre, ← Measure.map_apply e.measurable hB, he.map_eq]
    rw [Measure.prod_apply_symm hB]
    have hz (v : Fin l → Real) : mu ((fun x : Real => (x,v)) ⁻¹' B) = 0 := by
      have hset : (fun x : Real => (x,v)) ⁻¹' B = {-∑ i, v i} := by
        ext x
        simp [B, add_eq_zero_iff_eq_neg]
      rw [hset, hm]
    simp_rw [hz, lintegral_zero]
  have hlt (a b : Nat) (hab : a < b) : P {w | S a w = S b w} = 0 := by
    let l := b-a-1
    have hb : a+(l+1)=b := by dsimp [l]; omega
    let I (n : Nat) (w : Omega) := S (n+1) w - S n w
    let V : Set (Fin (l+1) → Real) := {v | ∑ i, v i = (0:Real)}
    have hV : MeasurableSet V := measurableSet_eq_fun (by fun_prop) measurable_const
    have hI (i : Nat) : Measurable (I i) := (hS _).sub (hS _)
    have hr (A : Fin (a+(l+1)) → Set Real) (hA : ∀ i, MeasurableSet (A i)) :
        P (univ ∩ {w | ∀ i : Fin (a+(l+1)), I i.val w ∈ A i}) =
          P univ * ∏ i, mu (A i) := by
      simp only [univ_inter, measure_univ, one_mul, mu, Measure.map_apply (hS 1) (hA _)]
      exact hRect _ A hA
    have h := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu univ a (l+1)
      hr univ V MeasurableSet.univ hV
    simp only [univ_inter, mem_univ, true_and, measure_univ, one_mul] at h
    have hset : {w | (fun j : Fin (l+1) => I (a+j.val) w) ∈ V} = {w | S a w = S b w} := by
      ext w
      change (∑ j : Fin (l+1), I (a+j.val) w) = 0 ↔ S a w = S b w
      rw [Fin.sum_univ_eq_sum_range (fun j : Nat => I (a+j) w)]
      have ht : (∑ j ∈ Finset.range (l+1), I (a+j) w) = S b w-S a w := by
        rw [← hb]
        exact Finset.sum_range_sub (fun j => S (a+j) w) (l+1)
      rw [ht, sub_eq_zero, eq_comm]
    rw [← hset, h, hsum]
  have ha (a b : Nat) : ∀ᵐ w ∂P, S a w = S b w → a=b := by
    by_cases h : a=b
    · simp [h]
    · have hz : P {w | S a w = S b w} = 0 := by
        rcases lt_or_gt_of_ne h with hab|hba
        · exact hlt a b hab
        · simpa only [eq_comm] using hlt b a hba
      filter_upwards [ae_iff.mpr (by simpa using hz :
        P {w | ¬ S a w ≠ S b w} = 0)] with w hw
      exact fun he => (hw he).elim
  change ∀ᵐ w ∂P, ∀ a b : Nat, S a w = S b w → a=b
  exact ae_all_iff.mpr fun a => ae_all_iff.mpr (ha a)


/-- Atomlessness identifies the first and last maximum and gives the positive signed logarithm. -/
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
    (∀ x : Real, P {omega | S 1 omega = x} = 0) →
    (∀ A B : Set (Nat × Real),
      MeasurableSet A → MeasurableSet B →
      P {omega | (G omega, S (G omega) omega) ∈ A ∧
        (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B} =
        P {omega | (G omega, S (G omega) omega) ∈ A} *
        P {omega | (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B}) ∧
    (∀ A : Set (Nat × Real), MeasurableSet A →
      P {omega | (Gamma omega - G omega,
        S (Gamma omega) omega - S (G omega) omega) ∈ A} =
      P {omega | (D omega, S (D omega) omega) ∈ A}) ∧
    -- (iv) Spitzer's positive-side factor, including s=1
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega,
        (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I *
            (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      Complex.exp (-
        ∑' n : Nat,
          ((↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (↑(P {omega | 0 < S (n + 1) omega}).toReal : Complex) -
          (↑(q ^ (n + 1) * s ^ (n + 1) /
            (n + 1 : Real)) : Complex) *
            (∫ omega,
              if 0 < S (n + 1) omega then
                Complex.exp (Complex.I *
                  (↑(theta * S (n + 1) omega) : Complex))
              else (0 : Complex) ∂P)))) := by
  dsimp only
  intro hAtom
  let high (w : Omega) := sSup ((fun n : Nat => S n w) '' {n : Nat | n ≤ Gamma w})
  let low (w : Omega) := sInf ((fun n : Nat => S n w) '' {n : Nat | n ≤ Gamma w})
  let G (w : Omega) := sSup {n : Nat | n ≤ Gamma w ∧ S n w = high w}
  let D (w : Omega) := sSup {n : Nat | n ≤ Gamma w ∧ S n w = low w}
  let F (w : Omega) := sInf {n : Nat | n ≤ Gamma w ∧ S n w = high w}
  have ht := noTies P S hSMeas hIncrements hAtom
  have he : G =ᵐ[P] F := by
    filter_upwards [ht] with w hw
    let R : Set Nat := {n | n ≤ Gamma w}
    have hR : R.Finite := Set.finite_le_nat _
    have hRne : R.Nonempty := ⟨0,Nat.zero_le _⟩
    let I : Set Nat := {n | n ≤ Gamma w ∧ S n w = high w}
    have hI : I.Finite := hR.subset fun _ h => h.1
    have hmem : high w ∈ (fun n => S n w) '' R :=
      (hRne.image _).csSup_mem (hR.image _)
    have hIne : I.Nonempty := by
      obtain ⟨j,hj,h⟩ := hmem
      exact ⟨j,hj,h⟩
    exact hw ((hIne.csSup_mem hI).2.trans (hIne.csInf_mem hI).2.symm)
  obtain ⟨hind,hmap⟩ := Kyprianou.Ch06.geometricWalkFirstMaximumSplit
    P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  obtain ⟨hH,hL,hG,hD,hF,hDf,hN⟩ := Kyprianou.Ch06.geometricWalkSelectorsMeasurable
    P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  obtain ⟨hpos,hneg,_,_⟩ := Kyprianou.Ch06.geometricWalkStrictWeakSignedLogAndRoots
    P S Gamma p hp hSMeas hGammaMeas hZero hIncrements hGeo hGeoIndependent
  have h1 (A : Set (Nat × Real)) :
      P {w | (G w,S (G w) w) ∈ A} = P {w | (F w,S (F w) w) ∈ A} := by
    apply measure_congr
    filter_upwards [he] with w hw
    apply propext
    change ((G w,S (G w) w) ∈ A ↔ (F w,S (F w) w) ∈ A)
    rw [hw]
  have h2 (B : Set (Nat × Real)) :
      P {w | (Gamma w-G w,S (Gamma w) w-S (G w) w) ∈ B} =
        P {w | (Gamma w-F w,S (Gamma w) w-S (F w) w) ∈ B} := by
    apply measure_congr
    filter_upwards [he] with w hw
    apply propext
    change ((Gamma w-G w,S (Gamma w) w-S (G w) w) ∈ B ↔ (Gamma w-F w,S (Gamma w) w-S (F w) w) ∈ B)
    rw [hw]
  refine ⟨?_,?_,?_⟩
  · intro A B hA hB
    change P {w | (G w,S (G w) w) ∈ A ∧
      (Gamma w-G w,S (Gamma w) w-S (G w) w) ∈ B} = _
    have hj : P {w | (G w,S (G w) w) ∈ A ∧
      (Gamma w-G w,S (Gamma w) w-S (G w) w) ∈ B} =
      P {w | (F w,S (F w) w) ∈ A ∧
      (Gamma w-F w,S (Gamma w) w-S (F w) w) ∈ B} := by
      apply measure_congr
      filter_upwards [he] with w hw
      apply propext
      change ((G w,S (G w) w) ∈ A ∧ (Gamma w-G w,S (Gamma w) w-S (G w) w) ∈ B) ↔ ((F w,S (F w) w) ∈ A ∧ (Gamma w-F w,S (Gamma w) w-S (F w) w) ∈ B)
      rw [hw]
    change _ = P {w | (G w,S (G w) w) ∈ A} *
      P {w | (Gamma w-G w,S (Gamma w) w-S (G w) w) ∈ B}
    rw [hj,h1 A,h2 B]
    exact hind A B hA hB
  · intro A hA
    change P {w | (Gamma w-G w,S (Gamma w) w-S (G w) w) ∈ A} =
      P {w | (D w,S (D w) w) ∈ A}
    rw [h2]
    have hm (K : Omega → Nat) (hK : Measurable K) : Measurable (fun w => S (K w) w) :=
      (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hSMeas).comp
        (hK.prodMk measurable_id)
    have hleft : Measurable (fun w => (Gamma w-F w,S (Gamma w) w-S (F w) w)) :=
      (hGammaMeas.sub hF).prodMk ((hm Gamma hGammaMeas).sub (hm F hF))
    have hright : Measurable (fun w => (D w,S (D w) w)) := hD.prodMk (hm D hD)
    have hp := congrArg (fun m : Measure (Nat × Real) => m A) hmap
    rw [Measure.map_apply hleft hA,Measure.map_apply hright hA] at hp
    exact hp
  · intro s theta hs hs1
    change (∫ w, (↑(s ^ G w) : Complex) *
      Complex.exp (Complex.I * (↑(theta * S (G w) w) : Complex)) ∂P) = _
    have hint : (∫ w, (↑(s ^ G w) : Complex) *
      Complex.exp (Complex.I * (↑(theta * S (G w) w) : Complex)) ∂P) =
      ∫ w, (↑(s ^ F w) : Complex) *
      Complex.exp (Complex.I * (↑(theta * S (F w) w) : Complex)) ∂P := by
      apply integral_congr_ae
      filter_upwards [he] with w hw
      rw [hw]
    rw [hint]
    rw [hpos s theta hs hs1]
    congr 2
    apply tsum_congr
    intro n
    let A : Set Omega := {w | 0 < S (n+1) w}
    have hA : MeasurableSet A := measurableSet_lt measurable_const (hSMeas _)
    let f : Omega → Complex := fun w => Complex.exp
      (Complex.I * (↑(theta * S (n+1) w) : Complex))
    have hf : Measurable f := by dsimp [f]; fun_prop
    have hfi : Integrable f P := (integrable_const (1:Real)).mono'
      hf.aestronglyMeasurable (Eventually.of_forall fun w => by
        simp [f,Complex.norm_exp,Complex.mul_re])
    have hif : (∫ w, if 0<S (n+1) w then 1-(↑(s^(n+1)) : Complex)*f w else 0 ∂P) =
      (↑(P A).toReal : Complex) - (↑(s^(n+1)) : Complex) *
        (∫ w, if 0<S (n+1) w then f w else 0 ∂P) := by
      have heq : (fun w => if 0<S (n+1) w then 1-(↑(s^(n+1)) : Complex)*f w else 0) =
        A.indicator (fun _ => (1:Complex)) -
        (fun w => (↑(s^(n+1)) : Complex) * A.indicator f w) := by
        funext w
        by_cases h : 0<S (n+1) w <;> simp [A,h]
      rw [heq]
      change (∫ w, A.indicator (fun _ => (1:Complex)) w - (↑(s^(n+1)) : Complex)*A.indicator f w ∂P) = _
      rw [integral_sub ((integrable_const _).indicator hA)
        ((hfi.indicator hA).const_mul _),integral_const_mul,integral_indicator hA,
        integral_const]
      simp [measureReal_def,Measure.restrict_apply,Complex.real_smul,A,Set.indicator]
    change (↑((1-p)^(n+1)/(n+1 : Real)) : Complex) *
      (∫ w, if 0<S (n+1) w then 1-(↑(s^(n+1)) : Complex)*f w else 0 ∂P) = _
    rw [hif]
    dsimp only [A,f]
    push_cast
    ring
