-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.normalisedSurvivalIncrementLaws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:21:39.688819+00:00
-- url     : https://prove2.me/submissions/d4b0c8dd-de09-4b45-8f4b-985ec107bbc6

import Theorems.hex_f1.hex_f7.Thm_Kyprianou_Ch06_WorkerC_conditionedKilledIncrementRegeneration
import Theorems.hex_ef.hex_dd.Thm_Kyprianou_Ch06_WorkerC_finiteLadderIncrementsFromStoppedRegeneration
import Mathlib.Probability.Process.FiniteDimensionalLaws
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The normalised survival law has stationary independent increments on
the coordinate product; this statement asserts no raw-product path regularity. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (Y : NNReal → Omega → NNReal × NNReal) (S : NNReal → Set Omega)
    (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (F t) inferInstance (Y t))
    (hS : ∀ t, @MeasurableSet Omega (F t) (S t))
    (hAnti : Antitone S) (hPos : ∀ t, P (S t) ≠ 0)
    (hReg : ∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (F s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ S s) * P (S t ∩ Y t ⁻¹' B))
    (Q : Measure (NNReal → NNReal × NNReal)) [IsProbabilityMeasure Q]
    (h0 : ∀ᵐ w ∂P, Y 0 w = (0,0))
    (hLaw : ∀ H : NNReal, Q.map (fun z t => z (min t H)) =
      ((P (S H))⁻¹ • P.restrict (S H)).map (fun w t => Y (min t H) w)) :
    (∀ s t : NNReal, Q.map (fun z => z (s+t) - z s) = Q.map (fun z => z t)) ∧
    (∀ (k : Nat) (times : Fin (k+1) → NNReal), StrictMono times →
      ∀ A : Fin k → Set (NNReal × NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, z (times i.succ) - z (times i.castSucc) ∈ A i} =
        ∏ i : Fin k, Q {z | z (times i.succ) - z (times i.castSucc) ∈ A i}) := by
  classical
  let R (H : NNReal) := (P (S H))⁻¹ • P.restrict (S H)
  have hYm (t : NNReal) : Measurable (Y t) := (hY t).mono (hFm t) le_rfl
  have htransfer (H : NNReal) (C : Set (NNReal → NNReal × NNReal)) (hC : MeasurableSet C) :
      Q ((fun z t => z (min t H)) ⁻¹' C) =
        R H ((fun w t => Y (min t H) w) ⁻¹' C) := by
    rw [← Measure.map_apply (measurable_pi_lambda _ fun t => measurable_pi_apply (min t H)) hC,
      hLaw H, Measure.map_apply (measurable_pi_lambda _ fun t => hYm (min t H)) hC]
  have hcond (H : NNReal) :=
    Kyprianou.Ch06.WorkerC.conditionedKilledIncrementRegeneration P F Y S hF hFm hY hS hAnti hPos hReg H
  have hinc (H a b : NNReal) (hab : a ≤ b) (hb : b ≤ H)
      (D : Set Omega) (hD : @MeasurableSet Omega (F a) D)
      (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      R H (D ∩ {w | Y b w - Y a w ∈ B}) =
        R H D * ((P (S (b-a)))⁻¹ * P (S (b-a) ∩ Y (b-a) ⁻¹' B)) := by
    have he := (hcond H).2 a (b-a) (by rw [add_tsub_cancel_of_le hab]; exact hb) D hD B hB
    simpa only [add_tsub_cancel_of_le hab] using he
  have hmass (H a b : NNReal) (hab : a ≤ b) (hb : b ≤ H)
      (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      R H {w | Y b w - Y a w ∈ B} =
        (P (S (b-a)))⁻¹ * P (S (b-a) ∩ Y (b-a) ⁻¹' B) := by
    letI : IsProbabilityMeasure (R H) := (hcond H).1
    simpa using hinc H a b hab hb univ (@MeasurableSet.univ Omega (F a)) B hB
  have hclamp (H a b : NNReal) (hab : a ≤ b) (B : Set (NNReal × NNReal))
      (hB : MeasurableSet B) (D : Set Omega) (hD : @MeasurableSet Omega (F (min a H)) D) :
      R H (D ∩ {w | Y (min b H) w - Y (min a H) w ∈ B}) =
        R H D * R H {w | Y (min b H) w - Y (min a H) w ∈ B} := by
    rw [hinc H _ _ (min_le_min_right H hab) (min_le_right _ _) D hD B hB,
      hmass H _ _ (min_le_min_right H hab) (min_le_right _ _) B hB]
  have hraw (H a b : NNReal) (ha : a ≤ H) (hb : b ≤ H)
      (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      Q {z | z b - z a ∈ B} = R H {w | Y b w - Y a w ∈ B} := by
    have hm := htransfer H {z | z b - z a ∈ B}
      (((measurable_pi_apply b).fst.sub (measurable_pi_apply a).fst).prodMk
        ((measurable_pi_apply b).snd.sub (measurable_pi_apply a).snd) hB)
    simpa only [preimage_setOf_eq,min_eq_left ha,min_eq_left hb] using hm
  constructor
  · intro s t
    ext B hB
    have hdiff : Measurable (fun (z : NNReal → NNReal × NNReal) => z (s+t) - z s) :=
      ((measurable_pi_apply (s+t)).fst.sub (measurable_pi_apply s).fst).prodMk
        ((measurable_pi_apply (s+t)).snd.sub (measurable_pi_apply s).snd)
    rw [Measure.map_apply hdiff hB,Measure.map_apply (measurable_pi_apply t) hB]
    change Q {z | z (s+t) - z s ∈ B} = Q {z | z t ∈ B}
    rw [hraw (s+t) s (s+t) (le_self_add) le_rfl B hB,
      hmass (s+t) s (s+t) le_self_add le_rfl B hB,add_tsub_cancel_left]
    have he := htransfer t {z | z t ∈ B} ((measurable_pi_apply t) hB)
    simp only [preimage_setOf_eq,min_self] at he
    rw [he]
    change _ = ((P (S t))⁻¹ • P.restrict (S t)) (Y t ⁻¹' B)
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hYm t hB),inter_comm]
  · intro k times ht A hA
    let H := times (Fin.last k)
    have hle (j : Fin (k+1)) : times j ≤ H := ht.monotone (Fin.le_last j)
    let g : Nat → NNReal := fun j => times ⟨min j k,Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hg : Monotone g := fun _ _ hab => ht.monotone (min_le_min_right k hab)
    let C (j : Nat) : Set (NNReal × NNReal) := if hj : j < k then A ⟨j,hj⟩ else univ
    have hC (j : Nat) : MeasurableSet (C j) := by
      by_cases hj : j < k
      · simpa [C,hj] using hA ⟨j,hj⟩
      · simp [C,hj]
    letI : IsProbabilityMeasure (R H) := (hcond H).1
    have hp := Kyprianou.Ch06.WorkerC.finiteLadderIncrementsFromStoppedRegeneration
      (R H) (fun u => F (min u H)) (fun _ _ hab => hF (min_le_min_right H hab))
      (fun u => Y (min u H)) (fun u => hY (min u H))
      (fun a b hab D hD B hB => hclamp H a b hab B hB D hD)
      0 univ MeasurableSet.univ (by exact g) hg zero_le C hC k
    have he (i : Fin k) : g i.val = times i.castSucc ∧ g (i.val+1) = times i.succ := by
      constructor
      · simp only [g,min_eq_left i.isLt.le]
        rfl
      · simp only [g,min_eq_left (Nat.succ_le_of_lt i.isLt)]
        rfl
    have hset : {w | ∀ j : Nat, j < k →
        Y (min (g (j+1)) H) w - Y (min (g j) H) w ∈ C j} =
      {w | ∀ i : Fin k, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} := by
      ext w
      constructor
      · intro hw i
        simpa [C,i.isLt,(he i).1,(he i).2,min_eq_left (hle i.castSucc),min_eq_left (hle i.succ)]
          using hw i.val i.isLt
      · intro hw j hj
        have h := hw (⟨j,hj⟩ : Fin k)
        change Y (min (g (j+1)) H) w - Y (min (g j) H) w ∈ C j
        rw [show g j = times (⟨j,hj⟩ : Fin k).castSucc from (he ⟨j,hj⟩).1,
          show g (j+1) = times (⟨j,hj⟩ : Fin k).succ from (he ⟨j,hj⟩).2,
          min_eq_left (hle _),min_eq_left (hle _)]
        simpa [C,hj] using h
    simp only [univ_inter,measure_univ,one_mul] at hp
    rw [hset,← Fin.prod_univ_eq_prod_range] at hp
    have hprod : R H {w | ∀ i : Fin k, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} =
        ∏ i : Fin k, R H {w | Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} := by
      rw [hp]
      apply Finset.prod_congr rfl
      intro i _
      simp [C,i.isLt,(he i).1,(he i).2,min_eq_left (hle i.castSucc),min_eq_left (hle i.succ)]
    have hJoint : MeasurableSet {z : NNReal → NNReal × NNReal |
        ∀ i : Fin k, z (times i.succ) - z (times i.castSucc) ∈ A i} := by
      rw [show {z : NNReal → NNReal × NNReal | ∀ i : Fin k, z (times i.succ) - z (times i.castSucc) ∈ A i} =
        (⋂ i : Fin k, {z : NNReal → NNReal × NNReal | z (times i.succ) - z (times i.castSucc) ∈ A i}) from by ext z; simp]
      apply MeasurableSet.iInter
      intro i
      exact (((measurable_pi_apply (times i.succ)).fst.sub (measurable_pi_apply (times i.castSucc)).fst).prodMk
        ((measurable_pi_apply (times i.succ)).snd.sub (measurable_pi_apply (times i.castSucc)).snd)) (hA i)
    have htr := htransfer H _ hJoint
    simp only [preimage_setOf_eq,min_eq_left (hle _)] at htr
    rw [htr,hprod]
    exact Finset.prod_congr rfl (fun i _ => (hraw H _ _ (hle _) (hle _) _ (hA i)).symm)
