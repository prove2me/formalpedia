-- Prove2me | solution 1 for translatedClosedHittingTimeHasJointMeasurableVersionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:38:18.01984+00:00
-- url     : https://prove2.me/submissions/3c954e02-33a5-4111-bb6e-8dfc86d5678e

import Mathlib
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hFC : F.IsRightContinuous)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (K : Set ℝ) (hK : IsClosed K) :
    ∃ T : ℝ × Ω → WithTop NNReal, Measurable T ∧ ∀ x,
      (fun w => T (x,w)) =ᵐ[P] Kyprianou.Ch03.firstHittingTime X {y | y-x ∈ K} := by
  have delayedTranslatedOpenSetHasJointVersionV1
      {Ω : Type} [MeasurableSpace Ω] (X : NNReal → Ω → ℝ)
      (hm : ∀ t, Measurable (X t)) (d : NNReal) (O : Set ℝ) (hO : IsOpen O) :
      ∃ E : ℝ × Ω → WithTop NNReal, Measurable E ∧
        ∀ (x : ℝ) (w : Ω),
          (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) →
          E (x,w) = sInf {u : WithTop NNReal | ∃ t : NNReal,
            d ≤ t ∧ X t w - x ∈ O ∧ u = (t : WithTop NNReal)} := by
    classical
    let Q (q : ℚ) (z : ℝ × Ω) : WithTop NNReal :=
      if d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal z.2 - z.1 ∈ O then
        ((q:ℝ).toNNReal : WithTop NNReal) else ⊤
    have hQ (q : ℚ) : Measurable (Q q) := by
      by_cases hq : d ≤ (q:ℝ).toNNReal
      · simp only [Q,hq,true_and]
        have h : MeasurableSet {z : ℝ × Ω | X (q:ℝ).toNNReal z.2 - z.1 ∈ O} := by
          exact hO.measurableSet.preimage (((hm _).comp measurable_snd).sub measurable_fst)
        exact Measurable.ite h measurable_const measurable_const
      · simp only [Q,hq,false_and,if_false]
        exact measurable_const
    refine ⟨fun z => ⨅ q, Q q z,Measurable.iInf hQ,?_⟩
    intro x w hw
    let T : WithTop NNReal := ⨅ q, Q q (x,w)
    change T = sInf _
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨t,ht,htx,rfl⟩
      by_contra! hbad
      have hB : ∃ b : NNReal, t < b ∧ (b : WithTop NNReal) < T := by
        by_cases he : T = ⊤
        · exact ⟨t+1, by simp, by rw [he]; exact WithTop.coe_lt_top _⟩
        · lift T to NNReal using he with z hz
          obtain ⟨b,htb,hbz⟩ := exists_between (WithTop.coe_lt_coe.mp hbad)
          exact ⟨b,htb,WithTop.coe_lt_coe.mpr hbz⟩
      obtain ⟨b,htb,hbT⟩ := hB
      have hGood : ∀ᶠ u in nhdsWithin t (Ici t), X u w - x ∈ O :=
        ((hw t).sub continuousWithinAt_const).tendsto (hO.mem_nhds htx)
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hGood
      have htbr : (t : ℝ) < (b : ℝ) := by exact_mod_cast htb
      have hmid : (t : ℝ) < min ((t : ℝ) + δ) (b : ℝ) :=
        lt_min (by linarith) htbr
      obtain ⟨q,hqt,hqb⟩ := exists_rat_btwn hmid
      have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hqt
      let u := Real.toNNReal (q : ℝ)
      have hu : (u : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqpos.le
      have hut : t < u := by exact_mod_cast (show (t : ℝ) < (u : ℝ) by rw [hu]; exact hqt)
      have hdist : dist u t < δ := by
        rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
        linarith [min_le_left ((t : ℝ)+δ) (b : ℝ)]
      have hux : X u w - x ∈ O := hBall ⟨hdist,hut.le⟩
      have hub : u < b := by
        exact_mod_cast (show (u : ℝ) < (b : ℝ) by rw [hu]; exact hqb.trans_le (min_le_right _ _))
      have hle : T ≤ (u : WithTop NNReal) := by
        calc
          T ≤ Q q (x,w) := iInf_le _ _
          _ = (u : WithTop NNReal) := by
            change (if d ≤ u ∧ X u w - x ∈ O then (u : WithTop NNReal) else ⊤) = _
            rw [if_pos ⟨ht.trans hut.le,hux⟩]
      exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr hub).trans hbT)
    · apply le_iInf
      intro q
      by_cases hq : d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal w - x ∈ O
      · simp only [Q,hq,if_true]
        apply sInf_le
        exact ⟨_,hq.1,hq.2,rfl⟩
      · simp only [Q,hq,if_false]
        exact le_top



  have translatedThickeningMembershipV1 (K : Set ℝ) (x z d : ℝ) :
      z ∈ Metric.thickening d {y | y - x ∈ K} ↔ z - x ∈ Metric.thickening d K := by
    rw [Metric.mem_thickening_iff, Metric.mem_thickening_iff]
    constructor
    · rintro ⟨y,hy,hd⟩
      exact ⟨y-x,hy,by rwa [Real.dist_eq,show z-x-(y-x)=z-y by ring,← Real.dist_eq]⟩
    · rintro ⟨y,hy,hd⟩
      refine ⟨y+x,?_,?_⟩
      · change y+x-x ∈ K
        simpa using hy
      · rwa [Real.dist_eq,show z-(y+x)=z-x-y by ring,← Real.dist_eq]


  have hJE := fun m n : ℕ => delayedTranslatedOpenSetHasJointVersionV1 X hm
    (1 / ((m : NNReal)+1)) (Metric.thickening (1/((n:ℝ)+1)) K) Metric.isOpen_thickening
  choose E hE hE' using hJE
  let T (z : ℝ × Ω) : WithTop NNReal := ⨅ m, ⨆ n, E m n z
  refine ⟨T,Measurable.iInf (fun m => Measurable.iSup (hE m)),?_⟩
  intro x
  have hk : IsClosed {y : ℝ | y-x ∈ K} := hK.preimage (continuous_id.sub continuous_const)
  have ha := Kyprianou.Ch03.closedHitDelayedApproxAEEqV1 P F X hX hF _ hk
    (fun j n => Kyprianou.Ch03.delayedOpenHitStoppingV1 P F X hX hF hFC
      (1 / ((j:NNReal)+1)) _ Metric.isOpen_thickening)
  filter_upwards [hr,ha] with w hwr hw
  rw [hw]
  unfold T
  congr with j
  congr with n
  rw [hE' j n x w hwr]
  congr 1
  ext z
  constructor
  · rintro ⟨t,ht,hz,rfl⟩
    exact ⟨t,⟨ht,(translatedThickeningMembershipV1 K x (X t w) _).mpr hz⟩,rfl⟩
  · rintro ⟨t,⟨ht,hz⟩,rfl⟩
    exact ⟨t,ht,(translatedThickeningMembershipV1 K x (X t w) _).mp hz,rfl⟩
