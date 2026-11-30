-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.randomIndexRegenerationStratum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:59:47.08767+00:00
-- url     : https://prove2.me/submissions/4373e5b4-52dc-48ba-bec5-6debb788b0d0

import Theorems.hex_0c.hex_77.Thm_Kyprianou_Ch06_WorkerC_independentRestrictedProjectionFactor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Algebra.Order.Sub.Prod
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

/-- On each pair of renewal-count strata, killed contact regeneration
and renewal-count regeneration factor jointly from the observed past. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (N : NNReal → Omega → Nat)
    (T : Nat → Omega → WithTop NNReal) (Y : Nat → Omega → NNReal × NNReal)
    (hN : ∀ r, Measurable (N r)) (hT : ∀ j, Measurable (T j))
    (hY : ∀ j, Measurable (Y j))
    (hI : IndepFun (fun w r => N r w) (fun w j => (T j w,Y j w)) P)
    (s t : NNReal) (n k : Nat) (B : Set (NNReal × NNReal)) (hB : MeasurableSet B)
    (hCount : ∀ H : Set (Iic s → Nat), MeasurableSet H →
      P {w | (fun r : Iic s => N r.1 w) ∈ H ∧ N (s+t) w-N s w = k} =
        P {w | (fun r : Iic s => N r.1 w) ∈ H} * P {w | N (s+t) w-N s w = k})
    (hContact : ∀ D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal)), MeasurableSet D →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D ∧
        Y (n+k) w-Y n w ∈ B} =
        P {w | T n w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D} *
          P {w | T k w ≠ ⊤ ∧ Y k w ∈ B})
    (J : Set ((Iic s → Nat) × (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))))
    (hJ : MeasurableSet J) :
    P {w | N s w = n ∧ N (s+t) w-N s w = k ∧ T (n+k) w ≠ ⊤ ∧
      Y (n+k) w-Y n w ∈ B ∧
      ((fun r : Iic s => N r.1 w),(fun j : Fin (n+1) => (T j.val w,Y j.val w))) ∈ J} =
      (P {w | N (s+t) w-N s w = k} * P {w | T k w ≠ ⊤ ∧ Y k w ∈ B}) *
        P {w | N s w = n ∧ T n w ≠ ⊤ ∧
          ((fun r : Iic s => N r.1 w),(fun j : Fin (n+1) => (T j.val w,Y j.val w))) ∈ J} := by
  classical
  let U (w : Omega) (r : NNReal) := N r w
  let V (w : Omega) (j : Nat) := (T j w,Y j w)
  let f (z : NNReal → Nat) (r : Iic s) := z r.1
  let g (z : Nat → WithTop NNReal × (NNReal × NNReal)) (j : Fin (n+1)) := z j.val
  let E0 : Set (NNReal → Nat) := {z | z s = n}
  let E : Set (NNReal → Nat) := E0 ∩ {z | z (s+t)-z s = k}
  let K0 : Set (Nat → WithTop NNReal × (NNReal × NNReal)) := {z | (z n).1 ≠ ⊤}
  let K : Set (Nat → WithTop NNReal × (NNReal × NNReal)) :=
    {z | (z (n+k)).1 ≠ ⊤ ∧ (z (n+k)).2-(z n).2 ∈ B}
  have hU : Measurable U := measurable_pi_lambda _ hN
  have hV : Measurable V := measurable_pi_lambda _ (fun j => (hT j).prodMk (hY j))
  have hf : Measurable f := measurable_pi_lambda _ (fun r => measurable_pi_apply r.1)
  have hg : Measurable g := measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
  have hE0 : MeasurableSet E0 := measurableSet_eq_fun (measurable_pi_apply s) measurable_const
  have hE : MeasurableSet E := hE0.inter
    (measurableSet_eq_fun ((measurable_pi_apply (s+t)).sub (measurable_pi_apply s)) measurable_const)
  have hK0 : MeasurableSet K0 := (measurableSet_eq_fun (measurable_pi_apply n).fst measurable_const).compl
  have hK : MeasurableSet K :=
    (measurableSet_eq_fun (measurable_pi_apply (n+k)).fst measurable_const).compl.inter
      ((((measurable_pi_apply (n+k)).snd.fst.sub (measurable_pi_apply n).snd.fst).prodMk
        ((measurable_pi_apply (n+k)).snd.snd.sub (measurable_pi_apply n).snd.snd)) hB)
  let p := P {w | N (s+t) w-N s w = k}
  let q := P {w | T k w ≠ ⊤ ∧ Y k w ∈ B}
  have h1 : ∀ A : Set (Iic s → Nat), MeasurableSet A →
      P (U ⁻¹' E ∩ (f ∘ U) ⁻¹' A) = p * P (U ⁻¹' E0 ∩ (f ∘ U) ⁻¹' A) := by
    intro A hA
    let C : Set (Iic s → Nat) := A ∩ {z | z ⟨s,mem_Iic.mpr le_rfl⟩ = n}
    have hC : MeasurableSet C := hA.inter
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
    have h := hCount C hC
    have he : U ⁻¹' E ∩ (f ∘ U) ⁻¹' A =
        {w | (fun r : Iic s => N r.1 w) ∈ C ∧ N (s+t) w-N s w = k} := by
      ext w
      simp [U,E,E0,f,C,Function.comp_def,and_assoc,and_left_comm,and_comm]
    have he0 : U ⁻¹' E0 ∩ (f ∘ U) ⁻¹' A =
        {w | (fun r : Iic s => N r.1 w) ∈ C} := by
      ext w
      simp [U,E0,f,C,Function.comp_def,and_comm]
    rw [he,he0,h,mul_comm]
  have h2 : ∀ D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal)), MeasurableSet D →
      P (V ⁻¹' K ∩ (g ∘ V) ⁻¹' D) = q * P (V ⁻¹' K0 ∩ (g ∘ V) ⁻¹' D) := by
    intro D hD
    have he : V ⁻¹' K ∩ (g ∘ V) ⁻¹' D =
        {w | T (n+k) w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D ∧
          Y (n+k) w-Y n w ∈ B} := by
      ext w
      simp [V,K,g,Function.comp_def,and_assoc,and_left_comm,and_comm]
    have he0 : V ⁻¹' K0 ∩ (g ∘ V) ⁻¹' D =
        {w | T n w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D} := rfl
    rw [he,he0,hContact D hD,mul_comm]
  have h := Kyprianou.Ch06.WorkerC.independentRestrictedProjectionFactor
    P U V hU hV hI f g hf hg E E0 K K0 hE hE0 hK hK0 p q h1 h2 J hJ
  have hleft : U ⁻¹' E ∩ V ⁻¹' K ∩ (fun w => (f (U w),g (V w))) ⁻¹' J =
      {w | N s w = n ∧ N (s+t) w-N s w = k ∧ T (n+k) w ≠ ⊤ ∧
        Y (n+k) w-Y n w ∈ B ∧
        ((fun r : Iic s => N r.1 w),(fun j : Fin (n+1) => (T j.val w,Y j.val w))) ∈ J} := by
    ext w
    simp [U,V,E,E0,K,f,g,and_assoc,and_left_comm,and_comm]
  have hright : U ⁻¹' E0 ∩ V ⁻¹' K0 ∩ (fun w => (f (U w),g (V w))) ⁻¹' J =
      {w | N s w = n ∧ T n w ≠ ⊤ ∧
        ((fun r : Iic s => N r.1 w),(fun j : Fin (n+1) => (T j.val w,Y j.val w))) ∈ J} := by
    ext w
    simp [U,V,E0,K0,f,g,and_assoc]
  rw [hleft,hright] at h
  exact h
