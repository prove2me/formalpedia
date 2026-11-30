-- Prove2me | solution 1 for Kyprianou.Ch06.greedyDelayedEpochsTwoFiltrations
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:48:50.42762+00:00
-- url     : https://prove2.me/submissions/286efff2-db45-4927-b5ca-a084bfe7526d

import Theorems.hex_0d.hex_00.Thm_Kyprianou_Ch06_randomDelayedInverseStoppingTimeModification
import Theorems.hex_1a.hex_65.Thm_Kyprianou_Ch06_randomStrictDelayedContactStoppingTime
import Theorems.hex_b2.hex_63.Thm_Kyprianou_Ch06_delayedInverseIsFirstStrictContact
import Theorems.hex_12.hex_61.Thm_AvramDividend_Classical_nnreal_stopping_time_add_const
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The greedy delayed inverse epochs have versions in both the clock
filtration and any filtration observing deterministic delayed contacts. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F) (hFR : IsRightContinuousFiltration F)
    (hG : IsFiltration G) (hGR : IsRightContinuousFiltration G)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hp : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      Continuous (fun t => L t w) ∧ HasLocalTimeSupportAtMaximum X L w)
    (hC : ∀ a : NNReal, IsStopTime G (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})))
    (d : NNReal) :
    ∃ T U : ℕ → Omega → WithTop NNReal,
      (∀ n, IsStopTime F (T n)) ∧ (∀ n, IsStopTime G (U n)) ∧
      T 0 = (fun _ => 0) ∧ U 0 = (fun _ => 0) ∧
      (∀ n w, T n w+(d:WithTop NNReal) ≤ T (n+1) w) ∧
      ∀ᵐ w ∂P, (∀ n, T n w = U n w) ∧
        ∀ n, T (n+1) w = if T n w = ⊤ then ⊤ else
          inverseLocalTime L (L ((T n w).untopD 0+d) w) w := by
  classical
  have hadd (H : NNReal → MeasurableSpace Omega) (hH : IsFiltration H)
      (S : Omega → WithTop NNReal) (hs : IsStopTime H S) :
      IsStopTime H (fun w => S w+(d:WithTop NNReal)) := by
    let HH : Filtration NNReal m := ⟨H,hH.1,hH.2⟩
    exact AvramDividend.Classical.nnreal_stopping_time_add_const
      (show IsStoppingTime HH S from hs) d
  have hmax (S R : Omega → WithTop NNReal) (hs : IsStopTime F S)
      (hr : IsStopTime F R) : IsStopTime F (fun w => max (S w) (R w)) := by
    intro t
    have he : {w | max (S w) (R w) ≤ (t:WithTop NNReal)} =
        {w | S w ≤ (t:WithTop NNReal)} ∩ {w | R w ≤ (t:WithTop NNReal)} := by
      ext w
      change max (S w) (R w) ≤ (t:WithTop NNReal) ↔ S w ≤ (t:WithTop NNReal) ∧ R w ≤ (t:WithTop NNReal)
      exact max_le_iff
    rw [he]
    exact (hs t).inter (hr t)
  have hzero (H : NNReal → MeasurableSpace Omega) :
      IsStopTime H (fun _ => 0) := by
    intro t
    have he : {w : Omega | (0:WithTop NNReal) ≤ (t:WithTop NNReal)} = univ := by
      ext w
      change (0:WithTop NNReal) ≤ (t:WithTop NNReal) ↔ True
      exact iff_true_intro (WithTop.coe_le_coe.mpr (show (0:NNReal) ≤ t from zero_le))
    rw [he]
    exact @MeasurableSet.univ Omega (H t)
  have hpath : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      ∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t :=
    hp.mono fun _ hw => ⟨hw.1,fun _ => hw.2.1.continuousAt.continuousWithinAt⟩
  let SType := {S : Omega → WithTop NNReal // IsStopTime F S}
  have hStep (S : SType) :
      ∃ R : SType, (∀ w, S.1 w+(d:WithTop NNReal) ≤ R.1 w) ∧
      R.1 =ᵐ[P] fun w => if S.1 w = ⊤ then ⊤ else
        inverseLocalTime L (L ((S.1 w).untopD 0+d) w) w := by
    let A (w : Omega) := S.1 w+(d:WithTop NNReal)
    have hStop : IsStopTime F A := hadd F hF S.1 S.2
    obtain ⟨V,hV,hVeq⟩ :=
      randomDelayedInverseStoppingTimeModification P F hF hFR L hA hpath A hStop
    refine ⟨⟨fun w => max (A w) (V w),hmax A V hStop hV⟩,fun w => le_max_left _ _,?_⟩
    filter_upwards [hVeq,hp] with w hv hw
    change V w = (if A w = ⊤ then ⊤ else inverseLocalTime L (L ((A w).untopD 0) w) w) at hv
    by_cases hs : S.1 w = ⊤
    · have hA : A w = ⊤ := by
        change S.1 w + (d:WithTop NNReal) = ⊤
        rw [hs,top_add]
      rw [if_pos hs,hA,max_eq_left le_top]
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hs
      have hAu : A w = ((u+d:NNReal):WithTop NNReal) := by
        unfold A
        rw [← hu,WithTop.coe_add]
      rw [hAu,if_neg (WithTop.coe_ne_top)] at hv
      rw [WithTop.untopD_coe] at hv
      rw [hAu,hv,if_neg hs,← hu,WithTop.untopD_coe]
      apply max_eq_right
      unfold inverseLocalTime
      apply le_sInf
      rintro _ ⟨v,hv',rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt fun h => (not_lt_of_ge (hw.1 h.le)) hv')
  let T' : ℕ → SType := Nat.rec ⟨fun _ => 0,hzero F⟩
    (fun _ S => Classical.choose (hStep S))
  let T (n : ℕ) := (T' n).1
  have hTs (n : ℕ) : IsStopTime F (T n) := (T' n).2
  have hT0 : T 0 = (fun _ => 0) := rfl
  have hTstep (n : ℕ) : (∀ w, T n w+(d:WithTop NNReal) ≤ T (n+1) w) ∧
      T (n+1) =ᵐ[P] fun w => if T n w = ⊤ then ⊤ else
        inverseLocalTime L (L ((T n w).untopD 0+d) w) w :=
    Classical.choose_spec (hStep (T' n))
  let C (w : Omega) := MaximumContactTimes X w
  let next (A : Omega → WithTop NNReal) (w : Omega) :=
    sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
      {t | A w+(d:WithTop NNReal) < (t:WithTop NNReal) ∧ t ∈ C w})
  let U : ℕ → Omega → WithTop NNReal := Nat.rec (fun _ => 0)
    (fun _ A => next A)
  have hUs (n : ℕ) : IsStopTime G (U n) := by
    induction n with
    | zero => exact hzero G
    | succ n ih =>
      exact randomStrictDelayedContactStoppingTime G hG hGR C hC
        (fun w => U n w+(d:WithTop NNReal)) (hadd G hG (U n) ih)
  have hAll : ∀ᵐ w ∂P, ∀ n, T (n+1) w =
      if T n w = ⊤ then ⊤ else inverseLocalTime L (L ((T n w).untopD 0+d) w) w :=
    ae_all_iff.mpr (fun n => (hTstep n).2)
  refine ⟨T,U,hTs,hUs,hT0,rfl,fun n w => (hTstep n).1 w,?_⟩
  filter_upwards [hAll,hp] with w hw hpw
  refine ⟨?_,hw⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hw n]
    change _ = next (U n) w
    by_cases ht : T n w = ⊤
    · rw [if_pos ht]
      have hUtop : U n w = ⊤ := ih.symm.trans ht
      unfold next
      rw [hUtop,top_add]
      have he : {t : NNReal | (⊤:WithTop NNReal) < (t:WithTop NNReal) ∧ t ∈ C w} = ∅ := by
        ext t
        change ((⊤:WithTop NNReal) < (t:WithTop NNReal) ∧ t ∈ C w) ↔ False
        exact iff_false_intro (fun h => (not_lt_of_ge le_top) h.1)
      rw [he,image_empty,sInf_empty]
    · rw [if_neg ht]
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ht
      have hUu : U n w = (u:WithTop NNReal) := ih.symm.trans hu.symm
      rw [← hu,WithTop.untopD_coe,delayedInverseIsFirstStrictContact X L w (u+d) hpw.1 hpw.2.2]
      unfold next C
      rw [hUu,← WithTop.coe_add]
      simp only [WithTop.coe_lt_coe]
