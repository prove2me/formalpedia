-- Prove2me | solution 1 for rogozinFinitePassagePartitionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:01:58.992761+00:00
-- url     : https://prove2.me/submissions/79c6292b-9bff-42a0-ae6f-c89d868e3ced

import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
open MeasureTheory Set Filter Kyprianou.Ch07 Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private lemma rbInfStrictValue (f : NNReal → ℝ) (b : ℝ)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (hT : sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | 0 < t ∧ b < f t}) ≠ ⊤) :
    b ≤ f ((sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ b < f t})).untopD 0) := by
  let S : Set (WithTop NNReal) :=
    (fun u : NNReal => (u : WithTop NNReal)) '' {u : NNReal | 0 < u ∧ b < f u}
  let T := sInf S
  change T ≠ ⊤ at hT
  change b ≤ f (T.untopD 0)
  let t := T.untopD 0
  have htt : (t : WithTop NNReal) = T := by
    cases h : T
    · exact (hT h).elim
    · change ((T.untopD 0 : NNReal) : WithTop NNReal) = _
      rw [h, WithTop.untopD, WithTop.recTopCoe_coe]; rfl
  by_contra! hbad
  have hev : ∀ᶠ u in 𝓝[Ici t] t, f u < b :=
    (hr t).eventually (gt_mem_nhds hbad)
  obtain ⟨e,he,hev''⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let a : NNReal := t + ⟨e/2,by positivity⟩
  have hta : t < a := by
    change (t:ℝ) < (t:ℝ)+e/2
    linarith
  have hlt : T < (a : WithTop NNReal) := htt ▸ WithTop.coe_lt_coe.mpr hta
  have hw : ∃ u ∈ S, u < (a : WithTop NNReal) := by
    by_contra! hno
    exact (not_le_of_gt hlt) (le_sInf hno)
  obtain ⟨u',⟨u,hu,rfl⟩,hau⟩ := hw
  have htu : t ≤ u := by
    apply WithTop.coe_le_coe.mp
    rw [htt]
    exact sInf_le (Set.mem_image_of_mem _ hu)
  have huA : u < a := WithTop.coe_lt_coe.mp hau
  have hball : u ∈ Metric.ball t e := by
    change dist (u:ℝ) (t:ℝ) < e
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htu))]
    have he' : (u:ℝ) < (t:ℝ)+e/2 := by exact_mod_cast huA
    linarith
  exact (not_lt_of_ge (hev'' ⟨hball,htu⟩).le) hu.2

private lemma rbActualContactBounds {Ω : Type} (X : NNReal → Ω → ℝ) (x : ℝ) (w : Ω)
    (hr : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
    (firstUpOfOne X x w ≠ ⊤ →
      1 ≤ x + X ((firstUpOfOne X x w).untopD 0) w) ∧
    (firstDownOfZero X x w ≠ ⊤ →
      x + X ((firstDownOfZero X x w).untopD 0) w ≤ 0) := by
  constructor
  · intro h
    exact rbInfStrictValue (fun u => x+X u w) 1
      (fun t => continuousWithinAt_const.add (hr t)) h
  · intro h
    have he : (sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ 0 < -(x + X t w)})) = firstDownOfZero X x w := by
      unfold firstDownOfZero
      apply congrArg (fun S : Set NNReal => sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S))
      ext t
      constructor
      · intro ht
        exact ⟨ht.1, by linarith [ht.2]⟩
      · intro ht
        exact ⟨ht.1, by linarith [ht.2]⟩
    have h' : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ 0 < -(x + X t w)}) ≠ ⊤ := he.trans_ne h
    have r := rbInfStrictValue (fun u => -(x+X u w)) 0
      (fun t => (continuousWithinAt_const.add (hr t)).neg) h'
    rw [he] at r
    linarith

private lemma rbFirstUpShift {Ω : Type} (X : NNReal → Ω → ℝ) (x : ℝ) :
    firstUpOfOne X x = firstEntranceTime X 0 (Ioi (1-x)) := by
  funext w
  unfold firstUpOfOne firstEntranceTime
  apply congrArg (fun S : Set NNReal => sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S))
  ext t
  constructor
  · intro ht
    exact ⟨ht.1, by
      change 1-x < 0+X t w
      have h' : 1 < x+X t w := ht.2
      linarith⟩
  · intro ht
    exact ⟨ht.1, by
      have h' : 1-x < 0+X t w := ht.2
      linarith⟩

private lemma rbFirstDownShift {Ω : Type} (X : NNReal → Ω → ℝ) (x : ℝ) :
    firstDownOfZero X x = firstEntranceTime (fun t w => -X t w) 0 (Ioi x) := by
  funext w
  unfold firstDownOfZero firstEntranceTime
  apply congrArg (fun S : Set NNReal => sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S))
  ext t
  constructor
  · intro ht
    exact ⟨ht.1, by
      change x < 0 + -X t w
      have h' : x+X t w < 0 := ht.2
      linarith⟩
  · intro ht
    exact ⟨ht.1, by
      have h' : x < 0 + -X t w := ht.2
      linarith⟩

private lemma rbPartitionPhysical {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {U D : Ω → WithTop NNReal}
    (hU : AEMeasurable U P) (hD : AEMeasurable D P)
    (A : Set Ω) (hA : MeasurableSet A)
    (hNotie : ∀ᵐ w ∂P, U w ≠ ⊤ → U w ≠ D w) :
    P {w | U w ≠ ⊤ ∧ w ∈ A} =
      P {w | w ∈ A ∧ U w < D w} + P {w | D w < U w ∧ U w ≠ ⊤ ∧ w ∈ A} := by
  let u := hU.mk U
  let d := hD.mk D
  let R : Set Ω := {w | w ∈ A ∧ u w < d w}
  let L : Set Ω := {w | d w < u w ∧ u w ≠ ⊤ ∧ w ∈ A}
  have hu : Measurable u := hU.measurable_mk
  have hd : Measurable d := hD.measurable_mk
  have hne : MeasurableSet {w | u w ≠ ⊤} := (hu (measurableSet_singleton ⊤)).compl
  have hL : MeasurableSet L := (measurableSet_lt hd hu).inter (hne.inter hA)
  have hdRL : Disjoint R L := by
    rw [Set.disjoint_left]
    intro w hwR hwL
    exact (asymm hwR.2 hwL.1)
  have eR : {w | w ∈ A ∧ U w < D w} =ᵐ[P] R := by
    filter_upwards [hU.ae_eq_mk, hD.ae_eq_mk] with w huw hdw
    change (w ∈ A ∧ U w < D w) = (w ∈ A ∧ u w < d w)
    rw [huw,hdw]
  have eL : {w | D w < U w ∧ U w ≠ ⊤ ∧ w ∈ A} =ᵐ[P] L := by
    filter_upwards [hU.ae_eq_mk, hD.ae_eq_mk] with w huw hdw
    change (D w < U w ∧ U w ≠ ⊤ ∧ w ∈ A) = (d w < u w ∧ u w ≠ ⊤ ∧ w ∈ A)
    rw [huw,hdw]
  have e : {w | U w ≠ ⊤ ∧ w ∈ A} =ᵐ[P] (R ∪ L : Set Ω) := by
    filter_upwards [hU.ae_eq_mk, hD.ae_eq_mk, hNotie] with w huw hdw hn
    change (U w ≠ ⊤ ∧ w ∈ A) =
      ((w ∈ A ∧ u w < d w) ∨ (d w < u w ∧ u w ≠ ⊤ ∧ w ∈ A))
    change U w = u w at huw
    change D w = d w at hdw
    rw [← huw, ← hdw]
    apply propext
    constructor
    · rintro ⟨hfin, hw⟩
      rcases lt_or_gt_of_ne (hn hfin) with h | h
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr ⟨h,hfin,hw⟩
    · rintro (⟨hw, h⟩ | ⟨_, h, hw⟩)
      · exact ⟨ne_top_of_lt h,hw⟩
      · exact ⟨h,hw⟩
  rw [measure_congr e, measure_congr eR, measure_congr eL, measure_union hdRL hL]

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)

    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega))) :
    ∀ x y : ℝ, 0 < x → x < 1 →
      (P {w | let T := firstUpOfOne X x w
      T ≠ ⊤ ∧ x + X (T.untopD 0) w ≤ 1+y} = upperExitOvershootLaw P X x (Iic y) +
        P {w | let T := firstUpOfOne X x w
      firstDownOfZero X x w < T ∧ T ≠ ⊤ ∧
      x + X (T.untopD 0) w ≤ 1+y}) ∧
      (P {w | let T := firstDownOfZero X x w
      T ≠ ⊤ ∧ -(x + X (T.untopD 0) w) ≤ y} = lowerExitOvershootLaw P X x (Iic y) +
        P {w | let T := firstDownOfZero X x w
      firstUpOfOne X x w < T ∧ T ≠ ⊤ ∧
      -(x + X (T.untopD 0) w) ≤ y}) := by
  intro x y _hx _hx1
  let U := firstUpOfOne X x
  let D := firstDownOfZero X x
  let AU : Set Omega := {w | x + X ((U w).untopD 0) w ≤ 1+y}
  let AD : Set Omega := {w | -(x + X ((D w).untopD 0) w) ≤ y}
  have hU : AEMeasurable U P := by
    unfold U
    rw [rbFirstUpShift]
    exact strictUpperEntranceAEMeasurable P X hX (1-x)
  have hD : AEMeasurable D P := by
    unfold D
    rw [rbFirstDownShift]
    exact strictUpperEntranceAEMeasurable P _ (Kyprianou.Ch07.realLevyProcessNegation P X hX) x
  have hAU : MeasurableSet AU := by
    have e : AU = (fun w => x + X ((U w).untopD 0) w - 1) ⁻¹' Iic y := by
      ext w
      simp only [AU, Set.mem_ofPred_eq, mem_preimage, mem_Iic]
      constructor <;> intro h <;> linarith
    rw [e]
    exact (hExitLawMeasurability x).1 measurableSet_Iic
  have hAD : MeasurableSet AD := (hExitLawMeasurability x).2 measurableSet_Iic
  have hTie : ∀ᵐ w ∂P, U w ≠ ⊤ → D w ≠ ⊤ → U w ≠ D w := by
    filter_upwards [hX.2.2.2.2] with w hw
    intro hu hd e
    have v := rbActualContactBounds X x w (fun t => (hw t).1)
    have h1 : 1 ≤ x + X ((U w).untopD 0) w := v.1 hu
    have h0 : x + X ((D w).untopD 0) w ≤ 0 := v.2 hd
    rw [e] at h1
    linarith
  have hun : ∀ᵐ w ∂P, U w ≠ ⊤ → U w ≠ D w := by
    filter_upwards [hTie] with w hw
    intro hu e
    exact hw hu (e ▸ hu) e
  have hdn : ∀ᵐ w ∂P, D w ≠ ⊤ → D w ≠ U w := by
    filter_upwards [hTie] with w hw
    intro hd e
    exact hw (e ▸ hd) hd e.symm
  have eqU := rbPartitionPhysical P hU hD AU hAU hun
  have eqD := rbPartitionPhysical P hD hU AD hAD hdn
  constructor
  · unfold upperExitOvershootLaw
    rw [Measure.map_apply (hExitLawMeasurability x).1 measurableSet_Iic,
      Measure.restrict_apply ((hExitLawMeasurability x).1 measurableSet_Iic)]
    have hSet : ((fun w => x + X ((U w).untopD 0) w - 1) ⁻¹' Iic y) = AU := by
      ext w
      simp only [AU, Set.mem_ofPred_eq, mem_preimage, mem_Iic]
      constructor <;> intro h <;> linarith
    change P {w | U w ≠ ⊤ ∧ w ∈ AU} =
      P (((fun w => x + X ((U w).untopD 0) w - 1) ⁻¹' Iic y) ∩ {w | U w < D w}) +
        P {w | D w < U w ∧ U w ≠ ⊤ ∧ w ∈ AU}
    rw [hSet]
    exact eqU
  · unfold lowerExitOvershootLaw
    rw [Measure.map_apply (hExitLawMeasurability x).2 measurableSet_Iic,
      Measure.restrict_apply ((hExitLawMeasurability x).2 measurableSet_Iic)]
    exact eqD
