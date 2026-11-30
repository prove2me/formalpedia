-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.nontrivialFlatRegenerativeClockImmediateIncrease
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:21:34.984193+00:00
-- url     : https://prove2.me/submissions/65c83b7c-4ff3-4148-ba31-ab9d23b8bccd

import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_a2.hex_d4.Thm_Kyprianou_Ch06_WorkerC_continuousClockInverseInterval
import Theorems.hex_b5.hex_ac.Thm_Kyprianou_Ch06_WorkerC1_firstIncreaseFromFlatClockIsContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, Measurable[F t] (L t))
    (hpaths : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧
      Monotone (fun t => L t w) ∧ L 0 w = 0 ∧
      ∀ a b : NNReal, a ≤ b →
        MaximumContactTimes X w ∩ Ioc a b = ∅ → L a w = L b w)
    (hNontrivial : ∃ t, 0 < P {w | L t w ≠ 0})
    (hReg : LocalTimeRegeneration P F X L) :
    ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → 0 < L t w := by
  classical
  obtain ⟨G,_,hStop,hInv⟩ := WorkerC.inverseClockStopVersionWithoutCompleteness F hF.1 hF.2 L hL
  let T : Omega → WithTop NNReal := fun w => G (0,w)
  let R : Omega → NNReal := fun w => (T w).untopD 0
  have hT : IsStopTime F T := hStop 0
  have hGood : ∀ᵐ w ∂P, T w ≠ ⊤ →
      X (R w) w = runningMaximum X (R w) w ∧
      L (R w) w = 0 ∧ ∀ t : NNReal, 0 < t → 0 < L (R w+t) w := by
    filter_upwards [hpaths,hX.2.2.2.2] with w hw hc
    obtain ⟨hcont,hmono,hz,hflat⟩ := hw
    intro hfin
    have hcoe : T w = (R w : WithTop NNReal) := by
      obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
      dsimp [R]
      rw [← hr,WithTop.untopD_coe]
      rfl
    have hinv : inverseLocalTime L 0 w = (R w : WithTop NNReal) :=
      (hInv w hmono 0).symm.trans hcoe
    have he := WorkerC.continuousClockInverseInterval L w hmono hcont hz 0 (R w) hinv
    have hzero : L (R w) w = 0 := by
      by_contra hn
      have hp : R w ∈ {t : NNReal | 0 < L t w} := bot_lt_iff_ne_bot.mpr hn
      rw [he] at hp
      exact (lt_irrefl _) (show R w < R w from hp)
    have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
      obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hc u).1) (fun u => by
          rcases (hc u).2 with h | h
          · subst u; exact ⟨X 0 w,by simp⟩
          · exact h) t
      exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    refine ⟨WorkerC1.firstIncreaseFromFlatClockIsContact X L w (fun t => (hc t).1)
      hb hmono hflat (R w) hinv hzero, hzero, ?_⟩
    intro t ht
    have hmem : R w+t ∈ Ioi (R w) := lt_add_of_pos_right _ ht
    rw [← he] at hmem
    exact hmem
  have hContact : P {w | T w ≠ ⊤ ∧ X (R w) w ≠ runningMaximum X (R w) w} = 0 := by
    have he : ∀ᵐ w ∂P, ¬(T w ≠ ⊤ ∧ X (R w) w ≠ runningMaximum X (R w) w) := by
      filter_upwards [hGood] with w hw
      exact fun h => h.2 (hw h.1).1
    simpa only [not_not] using ae_iff.mp he
  obtain ⟨t,ht⟩ := hNontrivial
  have hFinPos : 0 < P {w | T w ≠ ⊤} := by
    have hs : ∀ᵐ w ∂P, w ∈ {w | L t w ≠ 0} → w ∈ {w | T w ≠ ⊤} := by
      filter_upwards [hpaths] with w hw h
      have hle : inverseLocalTime L 0 w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t,bot_lt_iff_ne_bot.mpr h,rfl⟩
      change T w ≠ ⊤
      rw [show T w = inverseLocalTime L 0 w from hInv w hw.2.1 0]
      exact ne_top_of_le_ne_top (WithTop.coe_ne_top) hle
    exact ht.trans_le (measure_mono_ae hs)
  have hNull (r : NNReal) (hr : 0 < r) : P {w | L r w = 0} = 0 := by
    let B : Set (NNReal → Real × Real × NNReal) := {f | (f r).2.2 = 0}
    have hB : MeasurableSet B :=
      measurableSet_eq_fun ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply r))
        measurable_const
    have hreg := hReg T hT hContact Set.univ
      (@MeasurableSet.univ Omega (InformationAtStop F T)) B hB
    have hleft : P {w | T w ≠ ⊤ ∧ w ∈ (Set.univ : Set Omega) ∧
        ShiftedLocalTimeTriple X L T w ∈ B} = 0 := by
      have he : ∀ᵐ w ∂P, ¬(T w ≠ ⊤ ∧ w ∈ (Set.univ : Set Omega) ∧ ShiftedLocalTimeTriple X L T w ∈ B) := by
        filter_upwards [hGood] with w hw h
        obtain ⟨_,hz,hpos⟩ := hw h.1
        have hb : L (R w+r) w - L (R w) w = 0 := by
          simpa [B,ShiftedLocalTimeTriple,h.1,R] using h.2.2
        rw [hz,tsub_zero] at hb
        exact (ne_of_gt (hpos r hr)) hb
      simpa only [not_not] using ae_iff.mp he
    have horig : {w | OriginalLocalTimeTriple X L w ∈ B} =ᵐ[P]
        {w : Omega | L r w = 0} := by
      filter_upwards [hpaths] with w hw
      change (L r w - L 0 w = 0) = (L r w = 0)
      rw [hw.2.2.1,tsub_zero]
    rw [hleft,measure_congr horig] at hreg
    have hprod : P {w | T w ≠ ⊤} * P {w | L r w = 0} = 0 := by
      simpa using hreg.symm
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hFinPos)
  have hrat : ∀ᵐ w ∂P, ∀ q : ℚ≥0, 0 < q → 0 < L (q : NNReal) w := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < q
    · have hn := hNull (q : NNReal) (by exact_mod_cast hq)
      have he : ∀ᵐ w ∂P, L (q : NNReal) w ≠ 0 := by
        apply ae_iff.mpr
        simpa only [not_not] using hn
      filter_upwards [he] with w hw _
      exact bot_lt_iff_ne_bot.mpr hw
    · exact Filter.Eventually.of_forall (fun _ h => (hq h).elim)
  filter_upwards [hrat,hpaths] with w hw hp
  intro t ht
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (show (0 : Real) < (t : Real) by exact_mod_cast ht)
  let qn : ℚ≥0 := ⟨q,le_of_lt (by exact_mod_cast hq)⟩
  have hqn : 0 < qn := by exact_mod_cast (show (0 : ℚ) < q from by exact_mod_cast hq)
  have hqnt : (qn : NNReal) ≤ t := by
    exact_mod_cast (show (qn : Real) ≤ (t : Real) from hqt.le)
  exact (hw qn hqn).trans_le (hp.2.1 hqnt)
