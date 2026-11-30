-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bothOpenNotRegularImpliesClosedRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:15:35.623468+00:00
-- url     : https://prove2.me/submissions/c0a4f751-c9e3-449a-ad82-fc4fc6480ff1

import Theorems.hex_18.hex_7e.Thm_Kyprianou_Ch03_rawRightGermIndepFuturePathV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Immediate entrance is equivalent to arbitrarily early strictly positive hits. -/
theorem entrance_zero_iff_early {Omega : Type} (X : NNReal → Omega → Real)
    (w : Omega) (B : Set Real) :
    firstEntranceTime X 0 B w = 0 ↔
      ∀ r : NNReal, 0 < r → ∃ t : NNReal, 0 < t ∧ t < r ∧ X t w ∈ B := by
  constructor
  · intro hz r hr
    by_contra! h
    have hl : (r : WithTop NNReal) ≤ firstEntranceTime X 0 B w := by
      apply le_sInf
      rintro _ ⟨t, ⟨ht, hB⟩, rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! ht'
      exact h t ht ht' (by simpa only [zero_add] using hB)
    rw [hz] at hl
    exact (not_le_of_gt hr) (WithTop.coe_le_coe.mp hl)
  · intro h
    apply le_antisymm
    · by_contra! hb
      obtain ⟨v, hv, hvq⟩ := exists_between hb
      have hvt : v ≠ ⊤ := ne_of_lt (hvq.trans_le le_top)
      obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hvt
      have hr : 0 < r := WithTop.coe_lt_coe.mp hv
      obtain ⟨t, ht, htr, hB⟩ := h r hr
      have hle : firstEntranceTime X 0 B w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t, ⟨ht, by simpa only [zero_add] using hB⟩, rfl⟩
      exact (not_le_of_gt (WithTop.coe_lt_coe.mpr htr |>.trans hvq)) hle
    · exact bot_le

/-- The positive rational entrance germ is measurable in every positive past horizon. -/
theorem rational_germ_measurable {Omega : Type} (Y : NNReal → Omega → Real)
    (s : NNReal) (hs : 0 < s) :
    MeasurableSet[PerfCorrMSQ.natFiltr Y s]
      {w | ∀ ε : NNReal, 0 < ε →
        ∃ q : ℚ≥0, 0 < (q : NNReal) ∧ (q : NNReal) < ε ∧ 0 < Y (q : NNReal) w} := by
  let δ (n : Nat) : NNReal := 1 / ((n : NNReal) + 1)
  have hδ (n : Nat) : 0 < δ n := by dsimp [δ]; positivity
  have ha : Antitone δ := by
    intro a b hab
    dsimp [δ]
    gcongr
  obtain ⟨N, hN⟩ : ∃ N : Nat, δ N < s := exists_nat_one_div_lt hs
  have heq :
      {w | ∀ ε : NNReal, 0 < ε →
        ∃ q : ℚ≥0, 0 < (q : NNReal) ∧ (q : NNReal) < ε ∧ 0 < Y (q : NNReal) w} =
      ⋂ n : Nat, ⋃ q : ℚ≥0, {w | 0 < (q : NNReal) ∧
        (q : NNReal) < δ (N+n) ∧ 0 < Y (q : NNReal) w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h n
      exact h (δ (N+n)) (hδ _)
    · intro h ε hε
      obtain ⟨n, hn⟩ : ∃ n : Nat, δ n < ε := exists_nat_one_div_lt hε
      obtain ⟨q,hq,hqn,hY⟩ := h n
      exact ⟨q,hq,hqn.trans_le (ha (Nat.le_add_left n N)) |>.trans hn,hY⟩
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  by_cases hq : 0 < (q : NNReal) ∧ (q : NNReal) < δ (N+n)
  · have ht : (q : NNReal) ≤ s :=
      hq.2.le.trans ((ha (Nat.le_add_right N n)).trans hN.le)
    have hc : Measurable[PerfCorrMSQ.natFiltr Y s] (Y (q : NNReal)) := by
      apply measurable_iff_comap_le.mpr
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le (q : NNReal) (le_iSup_of_le ht le_rfl)
    simp only [hq.1,hq.2,true_and]
    exact measurableSet_lt measurable_const hc
  · have he : {w : Omega | 0 < (q : NNReal) ∧
          (q : NNReal) < δ (N+n) ∧ 0 < Y (q : NNReal) w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hq ⟨h.1,h.2.1⟩
    rw [he]
    exact @MeasurableSet.empty Omega (PerfCorrMSQ.natFiltr Y s)

/-- Blumenthal zero-one for the strictly positive open entrance event. -/
theorem positive_entrance_zero_one {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 0 ∨
      P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 1 := by
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  let E : Set Omega := {w | ∀ ε : NNReal, 0 < ε →
    ∃ q : ℚ≥0, 0 < (q : NNReal) ∧ (q : NNReal) < ε ∧ 0 < Y (q : NNReal) w}
  have hnorm := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  have heq : {w | firstEntranceTime X 0 (Ioi 0) w = 0} =ᵐ[P] E := by
    filter_upwards [hnorm,hX.2.2.2.2] with w hn hc
    apply propext
    change firstEntranceTime X 0 (Ioi 0) w = 0 ↔ w ∈ E
    rw [entrance_zero_iff_early]
    constructor
    · intro h ε hε
      obtain ⟨t, ht, htε, hpos⟩ := h ε hε
      obtain ⟨q, htq, hqε, hqpos⟩ :=
        AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
          (fun u => X u w) t ε htε hpos (hc t).1
      exact ⟨q, ht.trans htq, hqε, by simpa [Y, hn (q : NNReal)] using hqpos⟩
    · intro h ε hε
      obtain ⟨q,hq,hqε,hpos⟩ := h ε hε
      exact ⟨q,hq,hqε, by simpa [Y, hn (q : NNReal)] using hpos⟩
  rw [measure_congr heq]
  have hG : MeasurableSet[⨅ s : NNReal, ⨅ (_ : 0 < s), PerfCorrMSQ.natFiltr Y s] E := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro s
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro hs
    exact rational_germ_measurable Y s hs
  let U : Omega → (NNReal → Real) := fun w t => Y t w
  have hI := Kyprianou.Ch03.rawRightGermIndepFuturePathV1 P Y
    (Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX) 0
  have hI' : Indep (⨅ s : NNReal, ⨅ (_ : 0 < s), PerfCorrMSQ.natFiltr Y s)
      (MeasurableSpace.comap U inferInstance) P := by
    simpa [U,Y] using hI
  have hle : PerfCorrMSQ.natFiltr Y 1 ≤ MeasurableSpace.comap U inferInstance := by
    unfold PerfCorrMSQ.natFiltr
    apply iSup_le
    intro t
    apply iSup_le
    intro _
    apply measurable_iff_comap_le.mp
    have hU : Measurable[MeasurableSpace.comap U inferInstance] U :=
      measurable_iff_comap_le.mpr le_rfl
    exact (measurable_pi_apply t).comp hU
  have hE := hle E (rational_germ_measurable Y 1 zero_lt_one)
  have hh := (Indep_iff _ _ P).mp hI' E E hG hE
  rw [Set.inter_self] at hh
  by_cases h0 : P E = 0
  · exact Or.inl h0
  · right
    have hfin : P E ≠ ⊤ := measure_ne_top P E
    have hp := ENNReal.toReal_pos h0 hfin
    have h := congrArg ENNReal.toReal hh
    rw [ENNReal.toReal_mul] at h
    have hr : (P E).toReal = 1 := by nlinarith
    rw [← ENNReal.ofReal_toReal hfin, hr, ENNReal.ofReal_one]

/-- Two irregular open half-lines force a holding interval, hence closed regularity. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hpos : ¬ IsRegularFor P X 0 (Set.Ioi 0))
    (hneg : ¬ IsRegularFor P X 0 (Set.Iio 0)) :
    IsRegularFor P X 0 (Set.Ici 0) := by
  have hp : P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 0 :=
    (positive_entrance_zero_one P X hX).resolve_right hpos
  let Z : NNReal → Omega → Real := fun t w => -X t w
  have hZ := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have heq (w : Omega) : firstEntranceTime Z 0 (Ioi 0) w =
      firstEntranceTime X 0 (Iio 0) w := by
    unfold firstEntranceTime
    congr 2
    ext t
    simp [Z]
  have hn : P {w | firstEntranceTime X 0 (Iio 0) w = 0} = 0 := by
    have hn := positive_entrance_zero_one P Z hZ
    simp only [heq] at hn
    exact hn.resolve_right hneg
  have hpAE : ∀ᵐ w ∂P, firstEntranceTime X 0 (Ioi 0) w ≠ 0 := by
    rw [ae_iff]; simpa only [not_not] using hp
  have hnAE : ∀ᵐ w ∂P, firstEntranceTime X 0 (Iio 0) w ≠ 0 := by
    rw [ae_iff]; simpa only [not_not] using hn
  have hAE : ∀ᵐ w ∂P, firstEntranceTime X 0 (Ici 0) w = 0 := by
    filter_upwards [hpAE,hnAE] with w hwP hwN
    have hp0 : 0 < firstEntranceTime X 0 (Ioi 0) w := bot_lt_iff_ne_bot.mpr hwP
    have hn0 : 0 < firstEntranceTime X 0 (Iio 0) w := bot_lt_iff_ne_bot.mpr hwN
    apply (entrance_zero_iff_early X w (Ici 0)).mpr
    intro r hr
    have hr' : (0 : WithTop NNReal) < r := WithTop.coe_pos.mpr hr
    obtain ⟨v,hv,hvlt⟩ := exists_between (lt_min hr' (lt_min hp0 hn0))
    have hvt : v ≠ ⊤ := ne_of_lt (hvlt.trans_le le_top)
    obtain ⟨t,rfl⟩ := WithTop.ne_top_iff_exists.mp hvt
    have ht : 0 < t := WithTop.coe_pos.mp hv
    have htr := WithTop.coe_lt_coe.mp (lt_min_iff.mp hvlt).1
    have htP := (lt_min_iff.mp (lt_min_iff.mp hvlt).2).1
    have htN := (lt_min_iff.mp (lt_min_iff.mp hvlt).2).2
    have hnonneg : 0 ≤ X t w := by
      by_contra! h
      have hl : firstEntranceTime X 0 (Iio 0) w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t, ⟨ht, by simpa only [zero_add, Set.mem_Iio] using h⟩, rfl⟩
      exact (not_le_of_gt htN) hl
    exact ⟨t,ht,htr,hnonneg⟩
  unfold IsRegularFor
  have he : {w | firstEntranceTime X 0 (Ici 0) w = 0} =ᵐ[P] Set.univ := by
    filter_upwards [hAE] with w hw
    apply propext
    change (firstEntranceTime X 0 (Ici 0) w = 0) ↔ True
    simp only [hw]
  rw [measure_congr he,measure_univ]
