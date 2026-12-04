-- Prove2me | solution 1 for rogozinRawPathStrictPassageTerminalBoundEventV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:41:07.21542+00:00
-- url     : https://prove2.me/submissions/cd6633cb-fee5-4ae3-80d1-c11934100135

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_e2.hex_23.Thm_Kyprianou_Ch03_expClockRationalBetweenV1
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private noncomputable def rbDelta (n : ℕ) : NNReal := ((n : NNReal)+1)⁻¹

private lemma rbDeltaPos (n : ℕ) : 0 < rbDelta n := by
  unfold rbDelta
  positivity

private lemma rbDeltaSmall (e : ℝ) (he : 0 < e) :
    ∃ n : ℕ, (rbDelta n : ℝ) < e := by
  obtain ⟨n,hn⟩ := exists_nat_gt e⁻¹
  refine ⟨n,?_⟩
  have hn' : e⁻¹ < (n:ℝ)+1 := by linarith
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have hProd : 1 < ((n:ℝ)+1)*e := by
    apply (div_lt_iff₀ he).mp
    simpa only [one_div] using hn'
  change ↑(((n:NNReal)+1)⁻¹ : NNReal) < e
  rw [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  have hd : (1:ℝ)/((n:ℝ)+1) < e := (div_lt_iff₀ hpos).2 (by simpa only [mul_comm] using hProd)
  simpa only [one_div] using hd


private lemma rbDistLt (t r : NNReal) (tr : t ≤ r) (e : ℝ) (he : 0 < e)
    (hr : r < t+e.toNNReal) : dist r t < e := by
  change dist (r:ℝ) (t:ℝ) < e
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast tr))]
  have h : (r:ℝ) < (t:ℝ) + (e.toNNReal:ℝ) := by exact_mod_cast hr
  rw [Real.coe_toNNReal _ he.le] at h
  linarith

private lemma rbRightLT (f : NNReal → ℝ) (t : NNReal)
    (hR : ContinuousWithinAt f (Ici t) t) (b : ℝ) (h : f t < b) :
    ∃ e : ℝ, 0 < e ∧ ∀ r : NNReal, t ≤ r → dist r t < e → f r < b := by
  obtain ⟨e,he,hB⟩ := Metric.mem_nhdsWithin_iff.mp (hR.eventually (gt_mem_nhds h))
  exact ⟨e,he,fun r hr hd => hB ⟨hd,hr⟩⟩

private lemma rbRightGT (f : NNReal → ℝ) (t : NNReal)
    (hR : ContinuousWithinAt f (Ici t) t) (b : ℝ) (h : b < f t) :
    ∃ e : ℝ, 0 < e ∧ ∀ r : NNReal, t ≤ r → dist r t < e → b < f r := by
  obtain ⟨e,he,hB⟩ := Metric.mem_nhdsWithin_iff.mp (hR.eventually (lt_mem_nhds h))
  exact ⟨e,he,fun r hr hd => hB ⟨hd,hr⟩⟩

theorem solution (a b : ℝ) :
    ∃ S : Set (ℝ × (NNReal → ℝ)), MeasurableSet S ∧
      ∀ (x : ℝ) (f : NNReal → ℝ),
        (∀ t : NNReal, ContinuousWithinAt f (Ici t) t) →
        ((x,f) ∈ S ↔
          let T := Kyprianou.Ch06.firstEntranceTime (fun t (_ : Unit) => f t) x (Ioi a) ()
          T ≠ ⊤ ∧ x + f (T.untopD 0) ≤ b) := by
  let Q (q : ℚ) := (q:ℝ).toNNReal
  let F (q : ℚ) (z : ℝ × (NNReal → ℝ)) : ENNReal :=
    if 0 < Q q ∧ a < z.1 + z.2 (Q q) then (Q q : ENNReal) else ⊤
  let A (z : ℝ × (NNReal → ℝ)) : ENNReal := ⨅ q : ℚ, F q z
  have hMeasEval (q : ℚ) : Measurable (fun z : ℝ × (NNReal → ℝ) => z.1 + z.2 (Q q)) :=
    measurable_fst.add ((measurable_pi_apply (Q q)).comp measurable_snd)
  have hMeasA : Measurable A := by
    unfold A
    apply Measurable.iInf
    intro q
    by_cases hq : 0 < Q q
    · simp only [F, hq, true_and]
      exact Measurable.ite (measurableSet_lt measurable_const (hMeasEval q))
        measurable_const measurable_const
    · simp only [F, hq, false_and, if_false]
      exact measurable_const
  let S : Set (ℝ × (NNReal → ℝ)) :=
    {z | A z ≠ ⊤} ∩
      ⋂ n : ℕ, ⋃ q : ℚ, {z | A z < (Q q : ENNReal) ∧
        (Q q : ENNReal) < A z + (rbDelta n : ENNReal) ∧
        z.1 + z.2 (Q q) < b + (rbDelta n : ℝ)}
  refine ⟨S, ?_, ?_⟩
  · apply (hMeasA (measurableSet_singleton (⊤ : ENNReal))).compl.inter
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iUnion
    intro q
    exact (measurableSet_lt hMeasA measurable_const).inter
      ((measurableSet_lt measurable_const (hMeasA.add_const _)).inter
        (measurableSet_lt (hMeasEval q) measurable_const))
  intro x f hR
  let T := Kyprianou.Ch06.firstEntranceTime (fun t (_ : Unit) => f t) x (Ioi a) ()
  have hTDef : T = sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ a < x + f t}) := rfl
  let h (t : NNReal) := x + f t
  have hRh (t : NNReal) : ContinuousWithinAt h (Ici t) t :=
    continuousWithinAt_const.add (hR t)
  have hEq : A (x,f) = (show ENNReal from T) := by
    apply le_antisymm
    · change (show WithTop NNReal from A (x,f)) ≤ T
      rw [hTDef]
      apply le_sInf
      rintro _ ⟨t,⟨ht0,ht⟩,rfl⟩
      obtain ⟨e,he,hE⟩ := rbRightGT h t (hRh t) a ht
      have hBound (n : ℕ) : A (x,f) ≤ (↑(t+rbDelta n):ENNReal) := by
        let v : NNReal := min (t+rbDelta n) (t+e.toNNReal)
        have hv : t < v := lt_min (lt_add_of_pos_right _ (rbDeltaPos n))
          (lt_add_of_pos_right _ (Real.toNNReal_pos.mpr he))
        obtain ⟨q,hqt,hqv⟩ := (Kyprianou.Ch03.expClockRationalBetweenV1 (t:WithTop NNReal) v).mp
          (WithTop.coe_lt_coe.mpr hv)
        have hqt' : t < Q q := WithTop.coe_lt_coe.mp hqt
        have hh := hE _ hqt'.le (rbDistLt t (Q q) hqt'.le e he (hqv.trans_le (min_le_right _ _)))
        have hr : F q (x,f) = (Q q : ENNReal) := if_pos ⟨ht0.trans hqt',hh⟩
        exact (iInf_le (fun j => F j (x,f)) q).trans
          (by rw [hr]; exact ENNReal.coe_le_coe.mpr (hqv.le.trans (min_le_left _ _)))
      generalize hA : A (x,f) = R at *
      cases R using ENNReal.recTopCoe with
      | top => exact ((ne_top_of_le_ne_top ENNReal.coe_ne_top (hBound 0)) rfl).elim
      | coe r =>
        apply WithTop.coe_le_coe.mpr
        by_contra! hr
        have hr' : (t:ℝ) < (r:ℝ) := by exact_mod_cast hr
        obtain ⟨n,hn⟩ := rbDeltaSmall ((r:ℝ)-(t:ℝ)) (sub_pos.mpr hr')
        have hh : r ≤ t + rbDelta n := ENNReal.coe_le_coe.mp (hBound n)
        have hh' : (r:ℝ) ≤ (t:ℝ) + (rbDelta n:ℝ) := by exact_mod_cast hh
        linarith
    · unfold A
      apply le_iInf
      intro q
      unfold F
      split_ifs with hq
      · change T ≤ (Q q : WithTop NNReal)
        rw [hTDef]
        exact sInf_le (mem_image_of_mem _ hq)
      · exact le_top
  change (A (x,f) ≠ ⊤ ∧ _) ↔ (T ≠ ⊤ ∧ h (T.untopD 0) ≤ b)
  rw [hEq]
  cases hTV : T with
  | top =>
    change ((⊤:ENNReal) ≠ ⊤ ∧ _) ↔ ((⊤:WithTop NNReal) ≠ ⊤ ∧ _)
    simp
  | coe t =>
    rw [WithTop.untopD_coe]
    have hSimp : A (x,f) = (t:ENNReal) := hEq.trans hTV
    constructor
    · rintro ⟨_,hS⟩
      refine ⟨WithTop.coe_ne_top, ?_⟩
      change h t ≤ b
      by_contra! ht
      let c := (b+h t)/2
      have hc : b < c ∧ c < h t := by dsimp [c]; constructor <;> linarith
      obtain ⟨e,he,hB⟩ := rbRightGT h t (hRh t) c hc.2
      obtain ⟨n,hn⟩ := rbDeltaSmall (min e (c-b)) (lt_min he (sub_pos.mpr hc.1))
      obtain ⟨q,hq0⟩ := mem_iUnion.mp (mem_iInter.mp hS n)
      rcases hq0 with ⟨hq1,hq2,hq3⟩
      rw [hSimp] at hq1 hq2
      have htq : t < Q q := ENNReal.coe_lt_coe.mp hq1
      have hq2' : Q q < t+rbDelta n := ENNReal.coe_lt_coe.mp (by simpa only [ENNReal.coe_add] using hq2)
      have hd : dist (Q q) t < e := by
        apply rbDistLt _ _ htq.le e he
        apply hq2'.trans_le
        apply add_le_add_right
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal _ he.le]
        exact (hn.trans_le (min_le_left _ _)).le
      have hC := hB _ htq.le hd
      have hN := hn.trans_le (min_le_right e (c-b))
      change h (Q q) < b+(rbDelta n:ℝ) at hq3
      linarith
    · rintro ⟨_,hB⟩
      change h t ≤ b at hB
      refine ⟨ENNReal.coe_ne_top, mem_iInter.mpr ?_⟩
      intro n
      have hd : (0:ℝ) < (rbDelta n:ℝ) := by exact_mod_cast rbDeltaPos n
      obtain ⟨e,he,hE⟩ := rbRightLT h t (hRh t) (b+(rbDelta n:ℝ)) (by linarith)
      let v : NNReal := min (t+rbDelta n) (t+e.toNNReal)
      have hv : t < v := lt_min (lt_add_of_pos_right _ (rbDeltaPos n))
        (lt_add_of_pos_right _ (Real.toNNReal_pos.mpr he))
      obtain ⟨q,hq1,hq2⟩ := (Kyprianou.Ch03.expClockRationalBetweenV1 (t:WithTop NNReal) v).mp
        (WithTop.coe_lt_coe.mpr hv)
      have htq : t < Q q := WithTop.coe_lt_coe.mp hq1
      have hqe := hE _ htq.le (rbDistLt _ _ htq.le e he (hq2.trans_le (min_le_right _ _)))
      refine mem_iUnion.mpr ⟨q, ?_⟩
      change A (x,f) < (Q q:ENNReal) ∧ _ ∧ _
      rw [hSimp, ← ENNReal.coe_add]
      exact ⟨ENNReal.coe_lt_coe.mpr htq,ENNReal.coe_lt_coe.mpr (hq2.trans_le (min_le_left _ _)),hqe⟩
