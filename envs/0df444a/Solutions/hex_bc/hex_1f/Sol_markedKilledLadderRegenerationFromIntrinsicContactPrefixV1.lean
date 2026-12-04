-- Prove2me | solution 1 for markedKilledLadderRegenerationFromIntrinsicContactPrefixV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:09:59.904159+00:00
-- url     : https://prove2.me/submissions/12dd42ba-a2e5-47fa-b5f2-a8ba1863e9ef

import Theorems.hex_c8.hex_ec.Thm_Kyprianou_Ch06_WorkerC_markedContactPathIndependence
import Theorems.hex_4f.hex_ca.Thm_Kyprianou_Ch06_WorkerC_exponentialMarkedRenewalCount
import Theorems.hex_4a.hex_3c.Thm_Kyprianou_Ch06_WorkerC_scaledRenewalCountPastFactor
import Theorems.hex_44.hex_22.Thm_Kyprianou_Ch06_WorkerC_randomIndexRegenerationFiltration
import Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (hPrefix :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    ∀ (n k : Nat) (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))),
      MeasurableSet D → ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D ∧
        Y (n+k) w - Y n w ∈ B} =
      P {w | T n w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D} *
        P {w | T k w ≠ ⊤ ∧ Y k w ∈ B}) :
    let A (r : NNReal) (w : Omega) :=
      ((inverseLocalTime L r w).untopD 0,
       (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    let S (r : NNReal) := {w | inverseLocalTime L r w ≠ ⊤}
    ∃ (G : NNReal → MeasurableSpace Omega) (Z : NNReal → Omega → NNReal × NNReal)
      (R : NNReal → Set Omega),
      Monotone G ∧ (∀ r, G r ≤ m) ∧
      (∀ r, @Measurable Omega (NNReal × NNReal) (G r) inferInstance (Z r)) ∧
      (∀ r, MeasurableSet[G r] (R r)) ∧
      (∀ r, Z r =ᵐ[P] A r) ∧ (∀ r, R r =ᵐ[P] S r) ∧
      (∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
        ∀ B : Set (NNReal × NNReal), MeasurableSet B →
          P (D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B}) =
            P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) := by
  classical
  dsimp only
  let d0 := TopologicalSpace.denseSeq NNReal
  let d (n : Nat) : NNReal := if d0 n = 0 then 1 else d0 n
  have hd0 : Dense (range d0) := TopologicalSpace.denseRange_denseSeq NNReal
  have hp : Dense (Ioi (0 : NNReal)) := by
    intro x
    rw [closure_Ioi]
    exact mem_Ici.mpr (show (0 : NNReal) ≤ x from zero_le)
  have hd : Dense (range d) := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨x,⟨n,hn⟩,hx⟩ := hd0.exists_mem_open (hU.inter isOpen_Ioi)
      (hp.inter_open_nonempty U hU hne)
    refine ⟨x,hx.1,⟨n,?_⟩⟩
    simp [d,hn,ne_of_gt (show 0 < x from hx.2)]
  have hpos (n : Nat) : 0 < d n := by
    by_cases h : d0 n = 0
    · simp [d,h]
    · simp [d,h,pos_iff_ne_zero]
  obtain ⟨rate,M,Tv,Yv,hr,hM,hExp,hMI,hTv,hYv,hInd,hAE⟩ :=
    Kyprianou.Ch06.WorkerC.markedContactPathIndependence P X hX L hMarked d hd hpos
  let C (w : Omega) := {r | X r w = runningMaximum X r w}
  let T (n : Nat) (w : Omega) :=
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
  let Y (n : Nat) (w : Omega) : NNReal × NNReal :=
    ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
  have hTeq : Tv =ᵐ[P] fun w n => T n w := by
    filter_upwards [hAE] with w hw
    exact funext hw.1
  have hYeq : Yv =ᵐ[P] fun w n => Y n w := by
    filter_upwards [hAE] with w hw
    funext n
    rw [hw.2.1 n,hw.1 n]
  have hT (n : Nat) : Measurable (T n) :=
    (measurable_pi_apply n).comp (hTv.congr_ae hTeq)
  have hY (n : Nat) : Measurable (Y n) :=
    (measurable_pi_apply n).comp (hYv.congr_ae hYeq)
  have hPairEq : (fun w => (Tv w,Yv w)) =ᵐ[P] fun w => (fun n => T n w,fun n => Y n w) := by
    filter_upwards [hTeq,hYeq] with w ht hy
    exact Prod.ext ht hy
  let a : NNReal := rate.toNNReal
  have ha : 0 < a := Real.toNNReal_pos.mpr hr
  have hExp' (i : Nat) (t : NNReal) : P {w | t < M i w} =
      ENNReal.ofReal (Real.exp (-(a : Real) * (t : Real))) := by
    simpa [a,Real.coe_toNNReal rate hr.le] using hExp i t
  obtain ⟨K,hK,hGood,hStat0,_⟩ :=
    Kyprianou.Ch06.WorkerC.exponentialMarkedRenewalCount P M hM hMI a ha hExp'
  let N0 (r : NNReal) (w : Omega) := K (fun i => M i w) r
  let N (r : NNReal) (w : Omega) := if Monotone (fun u => N0 u w) then N0 r w else 0
  have hNeq : (fun w r => N0 r w) =ᵐ[P] fun w r => N r w := by
    filter_upwards [hGood] with w hw
    funext r
    simp [N,N0,hw.2.1]
  have hN (r : NNReal) : Measurable (N r) :=
    (measurable_pi_apply r).comp ((hK.comp (measurable_pi_lambda _ hM)).congr_ae hNeq)
  have hI : IndepFun (fun w r => N r w) (fun w n => (T n w,Y n w)) P := by
    have hi := hInd.congr EventuallyEq.rfl hPairEq
    have hZip : Measurable (fun z : (Nat → WithTop NNReal) × (Nat → NNReal × NNReal) =>
        fun n => (z.1 n,z.2 n)) :=
      measurable_pi_lambda _ fun n => ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
    exact (hi.comp hK hZip).congr hNeq EventuallyEq.rfl
  have hNm (w : Omega) : Monotone (fun r => N r w) := by
    by_cases h : Monotone (fun r => N0 r w)
    · simpa [N,h] using h
    · intro u v huv
      simp [N,h]
  have hTm (w : Omega) : Monotone (fun n => T n w) := by
    intro a b hab
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact sInf_le ⟨t,hab.trans ht,rfl⟩
  have hTh : ∀ᵐ w ∂P, ∀ t n, n < N t w ↔
      (∑ i ∈ Finset.range (n+1), M i w) ≤ t := by
    filter_upwards [hGood,hNeq] with w hw he
    intro t n
    rw [← congrFun he t]
    exact hw.2.2.1 t n
  have hStat (s t : NNReal) (k : Nat) :
      P {w | N (s+t) w-N s w = k} = P {w | N t w = k} := by
    calc
      _ = P {w | N0 (s+t) w-N0 s w = k} := by
        apply measure_congr
        filter_upwards [hNeq] with w he
        change (N (s+t) w-N s w = k) = (N0 (s+t) w-N0 s w = k)
        rw [← congrFun he (s+t),← congrFun he s]
      _ = P {w | N0 t w-N0 0 w = k} :=
        (hStat0 s t).measure_mem_eq (measurableSet_singleton k)
      _ = _ := by
        apply measure_congr
        filter_upwards [hNeq,hGood] with w he hw
        change (N0 t w-N0 0 w = k) = (N t w = k)
        rw [← congrFun he t,show N0 0 w = 0 from hw.1,Nat.sub_zero]
  have hCount (s t : NNReal) (k : Nat) (H : Set (Iic s → Nat)) (hH : MeasurableSet H) :
      P {w | (fun r : Iic s => N r.1 w) ∈ H ∧ N (s+t) w-N s w = k} =
        P {w | (fun r : Iic s => N r.1 w) ∈ H} * P {w | N (s+t) w-N s w = k} :=
    Kyprianou.Ch06.WorkerC.scaledRenewalCountPastFactor P M hM hMI a ha hExp' N hN hTh s t
      ((fun w (r : Iic s) => N r.1 w) ⁻¹' H) ⟨H,hH,rfl⟩ k
  obtain ⟨G,hG,hGm,hZ,hR,_,hReg⟩ :=
    Kyprianou.Ch06.WorkerC.randomIndexRegenerationFiltration P N T Y hN hT hY hI hNm hTm hStat hCount
      (fun n k B hB D hD => hPrefix n k D hD B hB)
  let Z (r : NNReal) (w : Omega) := Y (N r w) w
  let R (r : NNReal) := {w | T (N r w) w ≠ ⊤}
  have hInv : ∀ᵐ w ∂P, ∀ r, inverseLocalTime L r w = T (N r w) w := by
    filter_upwards [hAE,hGood,hNeq] with w hw hg he
    intro r
    obtain ⟨hlo,hhi⟩ := hg.2.2.2 r
    rw [← congrFun he r]
    exact Kyprianou.Ch06.WorkerC.markedInverseCountThreshold L w
      (fun t => (C w ∩ Ioc 0 t).ncard) (fun i => M i w)
      (fun t => (hw.2.2 t).2) r (N0 r w) hlo hhi
  have hT0 (w : Omega) : T 0 w = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨0,Nat.zero_le _,rfl⟩
  have hHeight0 (w : Omega) : runningMaximum X 0 w = X 0 w := by
    simp [runningMaximum]
  refine ⟨G,Z,R,hG,hGm,hZ,hR,?_,?_,hReg⟩
  · intro r
    filter_upwards [hInv,hAE] with w hw hc
    have ht := hw r
    change Y (N r w) w = _
    rw [ht]
    apply Prod.ext
    · rfl
    change (X ((T (N r w) w).untopD 0) w).toNNReal =
      (runningMaximum X ((T (N r w) w).untopD 0) w).toNNReal
    by_cases hn : N r w = 0
    · simp [hn,hT0,hHeight0]
    by_cases htop : T (N r w) w = ⊤
    · simp [htop,hHeight0]
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp htop
    have hmem := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained
      (C w) (fun t => (hc.2.2 t).1) (N r w) (Nat.pos_of_ne_zero hn) u hu.symm
    rw [← hu]
    simpa only [WithTop.untopD_coe] using congrArg Real.toNNReal (show X u w = runningMaximum X u w from hmem.2.1)
  · intro r
    filter_upwards [hInv] with w hw
    change (T (N r w) w ≠ ⊤) = (inverseLocalTime L r w ≠ ⊤)
    rw [hw r]
