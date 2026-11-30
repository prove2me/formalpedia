-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyMeshLimitClockProperties
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:30:49.630549+00:00
-- url     : https://prove2.me/submissions/4ada53c2-45fb-42d3-a82d-b9e8b88bab3e

import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      MeasurableSet[F t] A)
    (d c : Nat → NNReal)
    (T : Nat → Nat → Omega → WithTop NNReal)
    (L : NNReal → Omega → NNReal)
    (hd : ∀ n, 0 < d n)
    (hc : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hConv : ∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
      ∃ N : Nat, ∀ n ≥ N, ∀ t : NNReal, t ≤ b →
        dist (c n * ({i : Nat | T n i w ≤ (t : WithTop NNReal)}.ncard : NNReal))
          (L t w) < e) :
    (∀ t, Measurable[F t] (L t)) ∧
    (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧
      Monotone (fun t => L t w) ∧ L 0 w = 0 ∧
      ∀ a b : NNReal, a ≤ b →
        MaximumContactTimes X w ∩ Ioc a b = ∅ → L a w = L b w) := by
  classical
  let N (n : Nat) (t : NNReal) (w : Omega) :=
    {i : Nat | T n i w ≤ (t : WithTop NNReal)}.ncard
  let A (n : Nat) (t : NNReal) (w : Omega) := c n * (N n t w : NNReal)
  have hstep (n i : Nat) (w : Omega) :
      T n i w + (d n : WithTop NNReal) ≤ T n (i+1) w := by
    rw [hRec]
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact hr.1.le
  have hmono (n : Nat) (w : Omega) : Monotone (fun i => T n i w) :=
    monotone_nat_of_le_succ fun i => (le_add_of_nonneg_right (zero_le : 0 ≤ (d n : WithTop NNReal))).trans (hstep n i w)
  have hbound (n i : Nat) (w : Omega) : (((i : NNReal) * d n : NNReal) : WithTop NNReal) ≤ T n i w := by
    induction i with
    | zero => simp [hT0]
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,WithTop.coe_add]
      exact (add_le_add_left ih _).trans (hstep n i w)
  have hpref (n : Nat) (t : NNReal) (w : Omega) (i : Nat) :
      T n i w ≤ (t : WithTop NNReal) ↔ i < N n t w := by
    have hex : ∃ k : Nat, ¬ T n k w ≤ (t : WithTop NNReal) := by
      obtain ⟨k,hk⟩ := exists_nat_gt (t / d n)
      have ht : t < (k : NNReal) * d n := (div_lt_iff₀ (hd n)).mp hk
      exact ⟨k,fun h => (not_lt_of_ge (WithTop.coe_le_coe.mp ((hbound n k w).trans h))) ht⟩
    let k := Nat.find hex
    have he : {j : Nat | T n j w ≤ (t : WithTop NNReal)} = Iio k := by
      ext j
      change T n j w ≤ (t : WithTop NNReal) ↔ j < k
      constructor
      · intro hj
        by_contra! hkj
        exact Nat.find_spec hex ((hmono n w hkj).trans hj)
      · intro hj
        exact not_not.mp (Nat.find_min hex hj)
    unfold N
    rw [he,ncard_Iio_nat]
    exact Set.ext_iff.mp he i
  have hNp (n : Nat) (t : NNReal) (w : Omega) : 0 < N n t w :=
    (hpref n t w 0).mp (by rw [hT0]; exact WithTop.coe_le_coe.mpr zero_le)
  have hNm (n : Nat) (w : Omega) : Monotone (fun t => N n t w) := by
    intro a b hab
    by_contra! h
    have ha := (hpref n a w (N n b w)).mpr h
    exact (lt_irrefl _) ((hpref n b w _).mp (ha.trans (WithTop.coe_le_coe.mpr hab)))
  have hNz (n : Nat) (w : Omega) : N n 0 w = 1 := by
    apply le_antisymm _ (hNp n 0 w)
    by_contra! h
    have hle := (hpref n 0 w 1).mpr h
    have h := (hbound n 1 w).trans hle
    have h' : ((d n : NNReal) : WithTop NNReal) ≤ ((0 : NNReal) : WithTop NNReal) := by simpa using h
    exact (not_le_of_gt (hd n)) (WithTop.coe_le_coe.mp h')
  have hNmbl (n : Nat) (t : NNReal) : Measurable[F t] (N n t) := by
    apply measurable_of_Ici
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have he : (N n t) ⁻¹' Ici (k+1) = {w | T n k w ≤ (t : WithTop NNReal)} := by
        ext w
        exact (hpref n t w k).symm
      rw [he]
      exact hStop n k t
  have hAm (n : Nat) (t : NNReal) : Measurable[F t] (A n t) := by
    exact measurable_const.mul ((measurable_of_countable (f := fun k : Nat => (k : NNReal))).comp (hNmbl n t))
  have hlim : ∀ᵐ w ∂P, ∀ t, Tendsto (fun n => A n t w) atTop (nhds (L t w)) := by
    filter_upwards [hConv] with w hw
    intro t
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨k,hk⟩ := hw t e he
    exact ⟨k,fun n hn => hk n hn t le_rfl⟩
  constructor
  · intro t
    let μ : @Measure Omega (F t) := P.trim (hF.1.2 t)
    letI : μ.IsComplete := ⟨fun E hE => hComplete t E (measure_eq_zero_of_trim_eq_zero (hF.1.2 t) hE)⟩
    have hμlim : ∀ᵐ w ∂μ, Tendsto (fun n => A n t w) atTop (nhds (L t w)) := by
      have hp : ∀ᵐ w ∂P, Tendsto (fun n => A n t w) atTop (nhds (L t w)) :=
        hlim.mono fun w hw => hw t
      rw [ae_iff] at hp ⊢
      exact (trim_measurableSet_eq (hF.1.2 t) (hComplete t _ hp)).trans hp
    exact @measurable_of_tendsto_metrizable_ae Omega NNReal (F t) _ _ _ _ μ _ _ _ (fun n => hAm n t) hμlim
  have hMr := (WorkerC.runningMaximumAdaptedRightContinuous P (fun _ => m) X hX
    ⟨monotone_const,fun _ => le_rfl⟩
    (fun _ E hE => hF.1.2 0 E (hComplete 0 E hE)) hX.1).2
  filter_upwards [hConv,hlim,hX.2.2.2.2,hMr] with w hconv hlimw hrc hmax
  have hatt (n i : Nat) (hf : T n i w ≠ ⊤) :
      (T n i w).untopD 0 ∈ MaximumContactTimes X w := by
    cases i with
    | zero => simp [hT0,MaximumContactTimes,runningMaximum]
    | succ i =>
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      rw [← hu,WithTop.untopD_coe]
      by_contra hn
      have hn' : X u w ≠ runningMaximum X u w := hn
      have hcont := (hrc u).1.sub (hmax u)
      have hp := hcont.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds (show X u w-runningMaximum X u w ∉ ({0} : Set Real) from by simpa [sub_eq_zero] using hn'))
      obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
      obtain ⟨b,hub,hvb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨u+1,by simp⟩
      have hle : (b : WithTop NNReal) ≤ T n (i+1) w := by
        rw [hRec]
        apply le_sInf
        rintro _ ⟨r,hr,rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra! hrb
        have hru : (u : WithTop NNReal) ≤ (r : WithTop NNReal) :=
          hu.trans_le (by rw [hRec]; exact sInf_le ⟨r,hr,rfl⟩)
        have hru' := WithTop.coe_le_coe.mp hru
        have hh := hsub ⟨hvb ⟨hru',hrb⟩,hru'⟩
        have hc : X r w = runningMaximum X r w := hr.2
        exact hh (by simp [hc])
      exact (not_le_of_gt hub) (WithTop.coe_le_coe.mp (hle.trans_eq hu.symm))
  have hAmono (n : Nat) : Monotone (fun t => A n t w) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNm n w hab) (zero_le : 0 ≤ c n)
  have hLmono : Monotone (fun t => L t w) := by
    intro a b hab
    exact le_of_tendsto_of_tendsto (hlimw a) (hlimw b) (Eventually.of_forall fun n => hAmono n hab)
  have hLz : L 0 w = 0 := by
    have he : (fun n => A n 0 w) = c := by
      funext n
      simp [A,hNz]
    exact tendsto_nhds_unique (hlimw 0) (he ▸ hc)
  have hflat (a b : NNReal) (hab : a ≤ b) (hno : MaximumContactTimes X w ∩ Ioc a b = ∅) :
      L a w = L b w := by
    have hNab (n : Nat) : N n a w = N n b w := by
      apply le_antisymm (hNm n w hab)
      by_contra! hn
      let k := N n a w
      have hb := (hpref n b w k).mpr hn
      have ha : ¬ T n k w ≤ (a : WithTop NNReal) := fun h => (lt_irrefl _) ((hpref n a w k).mp h)
      have hf := ne_of_lt (hb.trans_lt (WithTop.coe_lt_top b))
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      have hmem : u ∈ MaximumContactTimes X w := by
        simpa only [← hu,WithTop.untopD_coe] using hatt n k hf
      have hai : a < u := WithTop.coe_lt_coe.mp (by simpa only [← hu] using (not_le.mp ha))
      have hbi : u ≤ b := WithTop.coe_le_coe.mp (hu.trans_le hb)
      have hh : u ∈ MaximumContactTimes X w ∩ Ioc a b := ⟨hmem,hai,hbi⟩
      rw [hno] at hh
      exact hh
    have he : (fun n => A n a w) = fun n => A n b w := by
      funext n
      simp [A,hNab n]
    exact tendsto_nhds_unique (hlimw a) (he.symm ▸ hlimw b)
  refine ⟨?_,hLmono,hLz,hflat⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro e he
  obtain ⟨j,hj⟩ := hconv (t+1) (e/4) (by positivity)
  obtain ⟨l,hl⟩ := Metric.tendsto_atTop.mp hc (e/4) (by positivity)
  let n := max j l
  have hn : j ≤ n := le_max_left _ _
  have hcn : (c n : Real) < e/4 := by
    have hh := hl n (le_max_right _ _)
    change |(c n : Real)-0| < e/4 at hh
    simpa [abs_of_nonneg (c n).coe_nonneg] using hh
  let k := N n t w
  have hkpos : 0 < k := hNp n t w
  have htk : (t : WithTop NNReal) < T n k w := by
    apply lt_of_not_ge
    intro h
    exact (lt_irrefl _) ((hpref n t w k).mp h)
  have hupper : ∀ᶠ s in nhds t, N n s w ≤ k := by
    by_cases htop : T n k w = ⊤
    · exact Eventually.of_forall fun s => by
        by_contra! hs
        have hh := (hpref n s w k).mpr hs
        rw [htop] at hh
        exact WithTop.not_top_le_coe s hh
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp htop
      have htu : t < u := WithTop.coe_lt_coe.mp (htk.trans_eq hu.symm)
      filter_upwards [Iio_mem_nhds htu] with s hs
      by_contra! hn
      have hh := (hpref n s w k).mpr hn
      exact (not_le_of_gt hs) (WithTop.coe_le_coe.mp (hu.trans_le hh))
  have hlower : ∀ᶠ s in nhds t, k-1 ≤ N n s w := by
    by_cases hk : k ≤ 1
    · exact Eventually.of_forall fun s => by omega
    · let i := k-2
      have hi : i+1 < k := by omega
      have hs := (hpref n t w (i+1)).mpr hi
      have hle := (hstep n i w).trans hs
      have hfin : T n i w ≠ ⊤ := by
        intro hh
        rw [hh,WithTop.top_add] at hle
        exact WithTop.not_top_le_coe t hle
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hut : u < t := by
        rw [← hu,← WithTop.coe_add] at hle
        exact (lt_add_of_pos_right _ (hd n)).trans_le (WithTop.coe_le_coe.mp hle)
      filter_upwards [Ioi_mem_nhds hut] with s hsu
      have hle' : T n i w ≤ (s : WithTop NNReal) :=
        hu.symm.trans_le (WithTop.coe_le_coe.mpr hsu.le)
      have hh := (hpref n s w i).mp hle'
      omega
  have hnear : ∀ᶠ s in nhds t, dist (L s w) (L t w) < e := by
    filter_upwards [hupper,hlower,Iio_mem_nhds (show t < t+1 by simp)] with s hU hD hs
    have h1 := hj n hn s hs.le
    have h2 := hj n hn t (by simp)
    change dist (A n s w) (L s w) < e/4 at h1
    change dist (A n t w) (L t w) < e/4 at h2
    have h3 : dist (A n s w) (A n t w) ≤ (c n : Real) := by
      change |(c n : Real) * (N n s w : Real) - (c n : Real) * (N n t w : Real)| ≤ (c n : Real)
      have hu : (N n s w : Real) ≤ (k : Real) := by exact_mod_cast hU
      have hd' : (k : Real) ≤ (N n s w : Real) + 1 := by exact_mod_cast (show k ≤ N n s w + 1 by omega)
      have hk : (N n t w : Real) = (k : Real) := rfl
      rw [hk]
      exact abs_le.mpr ⟨by nlinarith [mul_nonneg (c n).coe_nonneg (show 0 ≤ (N n s w : Real)+1-k by linarith)],
        by nlinarith [mul_nonneg (c n).coe_nonneg (show 0 ≤ (k : Real)-(N n s w : Real) by linarith)]⟩
    have ht := dist_triangle (L s w) (A n s w) (L t w)
    have hs' := dist_triangle (A n s w) (A n t w) (L t w)
    rw [dist_comm (L s w) (A n s w)] at ht
    linarith
  exact Metric.eventually_nhds_iff.mp hnear
