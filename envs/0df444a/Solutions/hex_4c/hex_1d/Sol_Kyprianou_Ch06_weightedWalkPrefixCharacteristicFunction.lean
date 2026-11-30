-- Prove2me | solution 1 for Kyprianou.Ch06.weightedWalkPrefixCharacteristicFunction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:11:41.327983+00:00
-- url     : https://prove2.me/submissions/6608bac4-172a-4489-a0c0-af51070e8c4e

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
set_option autoImplicit false

/-- The weighted increment rectangle law determines the characteristic
function of the walk on every count atom. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hzero : ∀ᵐ w ∂P, S 0 w = 0)
    (A : Set Omega) (hA : MeasurableSet A) (k : Nat)
    (h : ∀ B : Fin k → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i : Fin k, S (i.val+1) w - S i.val w ∈ B i}) =
        P A * ∏ i : Fin k, P {w | S 1 w ∈ B i}) :
    ∀ theta : Real,
      (∫ w in A, Complex.exp (Complex.I * (↑(theta * S k w) : Complex)) ∂P) =
        ((P A).toReal : Complex) *
          (∫ w, Complex.exp (Complex.I * (↑(theta * S 1 w) : Complex)) ∂P)^k := by
  let V : Omega → Fin k → Real := fun w i => S (i.val+1) w - S i.val w
  have hV : Measurable V := measurable_pi_lambda _ fun i => (hS _).sub (hS _)
  let mu := P.map (S 1)
  let _ : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  have he : (P.restrict A).map V = P A • Measure.pi (fun _ : Fin k => mu) := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin k => {s : Set Real | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B,hB,rfl⟩
      have hm (i : Fin k) : MeasurableSet (B i) := hB i (mem_univ i)
      have hb : MeasurableSet (Set.pi univ B) := MeasurableSet.pi (to_countable univ) fun i _ => hm i
      rw [Measure.map_apply hV hb, Measure.restrict_apply (hV hb),
        Measure.smul_apply, Measure.pi_pi]
      simp only [smul_eq_mul,mu,Measure.map_apply (hS 1) (hm _)]
      simpa [V,Set.inter_comm,Set.preimage,Set.mem_univ_pi] using h B hm
    · rw [Measure.map_apply hV MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,
        Measure.smul_apply,Measure.pi_univ]
      simp
  intro theta
  let f : Real → Complex := fun x => Complex.exp (Complex.I * (↑(theta*x) : Complex))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have ht (w : Omega) : (∑ i : Fin k, V w i) = S k w - S 0 w := by
    change (∑ i : Fin k, (fun n : Nat => S (n+1) w - S n w) i) = _
    rw [Fin.sum_univ_eq_sum_range (fun n : Nat => S (n+1) w - S n w) k]
    exact Finset.sum_range_sub (fun n => S n w) k
  have hprod (v : Fin k → Real) : f (∑ i, v i) = ∏ i, f (v i) := by
    dsimp [f]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum]
  have hfirst : (∫ w in A, f (S k w) ∂P) =
      ∫ w in A, (∏ i, f (V w i)) ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hzero] with w hw
    rw [← hprod, ht, hw, sub_zero]
  change (∫ w in A, f (S k w) ∂P) = _
  rw [hfirst]
  have hmeas : Measurable (fun v : Fin k → Real => ∏ i, f (v i)) := by fun_prop
  rw [← integral_map hV.aemeasurable hmeas.aestronglyMeasurable, he,
    integral_smul_measure,integral_fintype_prod_eq_pow]
  rw [Fintype.card_fin, integral_map (hS 1).aemeasurable hf.aestronglyMeasurable]
  rfl
