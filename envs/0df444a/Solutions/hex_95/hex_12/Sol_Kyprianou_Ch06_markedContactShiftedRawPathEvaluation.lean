-- Prove2me | solution 1 for Kyprianou.Ch06.markedContactShiftedRawPathEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:08:28.446862+00:00
-- url     : https://prove2.me/submissions/28314e50-46bd-4a6a-9c57-b9005e5427de

import Theorems.hex_03.hex_50.Thm_Kyprianou_Ch06_WorkerC_markedContactRestartEvaluation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_9d.hex_71.Thm_Kyprianou_Ch06_regenerationTransfersPathFunctionalEquality
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The chronological contact restart can be evaluated by the same raw
path functional as the fresh contact sequence. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hReg : LocalTimeRegeneration P F X L)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (n k : ℕ) (hk : 0 < k)
    (U : Omega → WithTop NNReal) (hU : IsStopTime F U)
    (Hraw : (NNReal → ℝ) → Nat → WithTop NNReal)
    (Yraw : (NNReal → ℝ) → Nat → NNReal × NNReal)
    (hHraw : Measurable Hraw) (hYraw : Measurable Yraw) :
    let C (w : Omega) := {r | X r w = runningMaximum X r w}
    let T (n : ℕ) (w : Omega) := sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
      {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y (n : ℕ) (w : Omega) :=
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    (U =ᵐ[P] T n) →
    (∀ᵐ w ∂P, ∀ j, Hraw (fun t => X t w) j = T j w ∧
      Yraw (fun t => X t w) j = Y j w) →
    ∀ᵐ w ∂P, T n w ≠ ⊤ →
      let z := fun t => X ((T n w).untopD 0+t) w-X ((T n w).untopD 0) w
      (Hraw z k ≠ ⊤ ↔ T (n+k) w ≠ ⊤) ∧
      (T (n+k) w ≠ ⊤ → Yraw z k = Y (n+k) w-Y n w) := by
  classical
  dsimp only
  intro hUeq hRaw
  let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
  let R (n : Nat) (w : Omega) := (T n w).untopD 0
  let Y (n : Nat) (w : Omega) : NNReal × NNReal := (R n w,(X (R n w) w).toNNReal)
  obtain ⟨rate,hrate,M,hM,hTail,hPrefix,hRect,hCount⟩ := hMarked
  have hpos : ∀ᵐ w ∂P, ∀ i, 0 < M i w := by
    apply ae_all_iff.mpr
    intro i
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hM i))).2
    simpa using hTail i 0
  have hclock : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite ∧
      L t w = ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w := by
    filter_upwards [hCount] with w hw
    intro t
    obtain ⟨hf,he⟩ := hw t
    have hs : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} =
        C w ∩ Ioc 0 t := by ext u; simp [C,and_assoc,and_left_comm,and_comm]
    refine ⟨hs ▸ hf,?_⟩
    rw [he,← hs,Set.ncard_eq_toFinset_card _ hf]
  have hT0 (w : Omega) : T 0 w = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨0,Nat.zero_le _,rfl⟩
  have hMono (w : Omega) : Monotone (fun n => T n w) := by
    intro a b hab
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact sInf_le ⟨t,hab.trans ht,rfl⟩
  have hcoe (n : Nat) (w : Omega) (hn : T n w ≠ ⊤) :
      T n w = (R n w : WithTop NNReal) := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hn
    change T n w = (↑((T n w).untopD 0) : WithTop NNReal)
    rw [← hu,WithTop.untopD_coe]
  have hContact : ∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ →
      X (R n w) w = runningMaximum X (R n w) w ∧ (C w ∩ Ioc 0 (R n w)).ncard = n := by
    filter_upwards [hclock] with w hw
    intro n hn
    by_cases hz : n = 0
    · subst n
      have he : R 0 w = 0 := by simp [R,hT0]
      rw [he]
      simp [runningMaximum]
    · obtain ⟨_,hmem,hcard,_⟩ := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained
        (C w) (fun t => (hw t).1) n (Nat.pos_of_ne_zero hz) (R n w) (hcoe n w hn)
      exact ⟨hmem,hcard⟩
  obtain ⟨G,hG,hEval⟩ := WorkerC.markedContactRestartEvaluation k hk
  let H (z : NNReal → ℝ × ℝ × NNReal) : NNReal × NNReal :=
    ((G z).1.untopD 0,(G z).2.toNNReal)
  have hH : Measurable H := ((WithTop.measurable_untopD 0).comp hG.fst).prodMk
    (measurable_real_toNNReal.comp hG.snd)
  let J (z : NNReal → ℝ × ℝ × NNReal) : WithTop NNReal × (NNReal × NNReal) :=
    ((G z).1,if (G z).1 = ⊤ then 0 else H z)
  let K (z : NNReal → ℝ) : WithTop NNReal × (NNReal × NNReal) :=
    (Hraw z k,if Hraw z k = ⊤ then 0 else Yraw z k)
  have hJ : Measurable J := hG.fst.prodMk
    (Measurable.ite (hG.fst (measurableSet_singleton ⊤)) measurable_const hH)
  have hK : Measurable K := ((measurable_pi_apply k).comp hHraw).prodMk
    (Measurable.ite (((measurable_pi_apply k).comp hHraw) (measurableSet_singleton ⊤))
      measurable_const ((measurable_pi_apply k).comp hYraw))
  have hBad : P {w | U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
      runningMaximum X ((U w).untopD 0) w} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hContact,hUeq] with w hw hu
    apply propext
    change (U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠ runningMaximum X ((U w).untopD 0) w) ↔ False
    rw [show U w = T n w from hu]
    exact iff_false_intro (fun h => h.2 (hw n h.1).1)
  have hOrig : ∀ᵐ w ∂P, K (fun t => X t w) = J (OriginalLocalTimeTriple X L w) := by
    filter_upwards [hclock,hpos,hX.2.2.2.2,hX.2.1,hRaw] with w hc hp hx hz hraw
    let z := OriginalLocalTimeTriple X L w
    have he := hEval (fun t => X t w) (fun t => L t w) (C w) (fun i => M i w)
      (fun t => (hc t).1) hp (fun t => (hc t).2) (fun t => (hx t).1)
      0 0 (hT0 w) (by simp) z
      (by intro r; simp [z,OriginalLocalTimeTriple,hz])
      (by intro r; simp [z,OriginalLocalTimeTriple])
    have h1 : T k w = (G z).1 := by simpa [T] using he.1
    have h2 (hf : T k w ≠ ⊤) : H z = Y k w := by
      have he2 := he.2 (R k w) (by simpa [T] using hcoe k w hf)
      change ((G z).1.untopD 0,(G z).2.toNNReal) = _
      rw [← h1,he2,hz,sub_zero]
    change (Hraw (fun t => X t w) k,if Hraw (fun t => X t w) k = ⊤ then 0 else
      Yraw (fun t => X t w) k) = ((G z).1,if (G z).1 = ⊤ then 0 else H z)
    have hrt : Hraw (fun t => X t w) k = T k w := (hraw k).1
    have hry : Yraw (fun t => X t w) k = Y k w := (hraw k).2
    rw [hrt,hry,← h1]
    by_cases hkf : T k w = ⊤
    · rw [if_pos hkf,if_pos hkf]
    · rw [if_neg hkf,if_neg hkf,h2 hkf]
  have hTransfer := regenerationTransfersPathFunctionalEquality P F X L hReg U hU hBad K J hK hJ hOrig
  filter_upwards [hclock,hpos,hContact,hX.2.2.2.2,hX.2.1,hUeq,hTransfer]
    with w hc hp hct hx hz hu htransfer
  intro hn
  have hu' : U w = T n w := hu
  have huf : U w ≠ ⊤ := hu' ▸ hn
  have ht := htransfer huf
  rw [hu'] at ht
  let u := R n w
  let z := ShiftedLocalTimeTriple X L (T n) w
  let path := fun t => X (u+t) w-X u w
  have hZeq : ShiftedLocalTimeTriple X L U w = z := by
    unfold z ShiftedLocalTimeTriple
    rw [hu']
  rw [hZeq] at ht
  change K path = J z at ht
  have he := hEval (fun t => X t w) (fun t => L t w) (C w) (fun i => M i w)
    (fun t => (hc t).1) hp (fun t => (hc t).2) (fun t => (hx t).1)
    n u (hcoe n w hn) (hct n hn).2 z
    (by intro r; dsimp only [z,ShiftedLocalTimeTriple]; rw [if_neg (show T n w ≠ ⊤ from hn)])
    (by intro r; dsimp only [z,ShiftedLocalTimeTriple]; rw [if_neg (show T n w ≠ ⊤ from hn)])
  have h1 : T (n+k) w = (u : WithTop NNReal) + (G z).1 := he.1
  have hsurv : (G z).1 ≠ ⊤ ↔ T (n+k) w ≠ ⊤ := by
    rw [h1]
    by_cases htop : (G z).1 = ⊤
    · rw [htop,WithTop.add_top]
    · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← ha]
      exact iff_of_true WithTop.coe_ne_top (by
        rw [← WithTop.coe_add]
        exact WithTop.coe_ne_top)
  have htime : Hraw path k = (G z).1 := congrArg Prod.fst ht
  refine ⟨?_,?_⟩
  · change Hraw path k ≠ ⊤ ↔ _
    rw [htime]
    exact hsurv
  · intro hf
    have hfr : Hraw path k ≠ ⊤ := by rw [htime]; exact hsurv.mpr hf
    have hvraw := congrArg Prod.snd ht
    change (if Hraw path k = ⊤ then 0 else Yraw path k) =
      (if (G z).1 = ⊤ then 0 else H z) at hvraw
    rw [if_neg hfr,if_neg (hsurv.mpr hf)] at hvraw
    change Yraw path k = _
    rw [hvraw]
    let v := R (n+k) w
    have huv : u ≤ v := WithTop.coe_le_coe.mp (by rw [← hcoe n w hn,← hcoe (n+k) w hf]; exact hMono w (Nat.le_add_right n k))
    have hg : (G z).1 = ((v-u : NNReal) : WithTop NNReal) := by
      obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (hsurv.mpr hf)
      have h := (hcoe (n+k) w hf).symm.trans h1
      rw [← hr,← WithTop.coe_add] at h
      have heq := WithTop.coe_injective h
      change v = u+r at heq
      rw [heq,add_tsub_cancel_left]
      exact hr.symm
    have hv := he.2 v (hcoe (n+k) w hf)
    have hb (r : NNReal) : BddAbove ((fun t => X t w) '' Icc 0 r) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun t => X t w) (fun t => (hx t).1) (fun t => by
          rcases (hx t).2 with h | h
          · subst t; exact ⟨X 0 w,by simp⟩
          · exact h) r
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun y ⟨t,ht,hy⟩ => hy ▸ hb ⟨⟨t,ht⟩,rfl⟩⟩
    have hu0 : 0 ≤ X u w := by
      rw [(hct n hn).1,← hz]
      exact le_csSup (hb u) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    have hheight : X u w ≤ X v w := by
      rw [(hct (n+k) hf).1]
      exact le_csSup (hb v) ⟨u,⟨zero_le,huv⟩,rfl⟩
    change ((G z).1.untopD 0,(G z).2.toNNReal) =
      (v-u,(X v w).toNNReal-(X u w).toNNReal)
    rw [hg,WithTop.untopD_coe,hv]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hheight),
      NNReal.coe_sub (Real.toNNReal_mono hheight),
      Real.coe_toNNReal _ (hu0.trans hheight),Real.coe_toNNReal _ hu0]
