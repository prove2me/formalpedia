-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.driverChronologicalPathSelectors
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:36:18.656734+00:00
-- url     : https://prove2.me/submissions/385c3456-b920-4a8f-bfd8-354071c29eaf

import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Theorems.hex_54.hex_be.Thm_levy_foundations_compoundDriverArrivalStrictMono
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Theorems.hex_74.hex_4a.Thm_levy_foundations_compoundDriverFirstArrivalPos
import Theorems.hex_f2.hex_fa.Thm_AvramDividend_Classical_avram_a06_compoundPoissonCadlagAE_public
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_bc.hex_17.Thm_AvramDividend_Classical_avram_bv_jump8_turn9_measurable_exact_cadlag_selectors
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Recover chronological times from countable measurable candidates with exact support. -/
theorem chronologicalSelectors
    {S : Type} [MeasurableSpace S]
    (C : Nat → S → NNReal) (M : Nat → S → Real)
    (hC : ∀ k, Measurable (C k)) (hM : ∀ k, Measurable (M k)) :
    ∃ A : Nat → S → NNReal, (∀ k, Measurable (A k)) ∧
      ∀ (w : S) (T : Nat → NNReal), StrictMono T → 0 < T 0 →
        (∀ k, ∃ j, C j w = T k ∧ M j w ≠ 0) →
        (∀ j, 0 < C j w → M j w ≠ 0 → ∃ k, C j w = T k) →
        ∀ k, A k w = T k := by
  classical
  let next (a : S → NNReal) (w : S) : NNReal :=
    (⨅ j : Nat, if a w < C j w ∧ M j w ≠ 0
      then (C j w : WithTop NNReal) else ⊤).untopD 0
  have hm (a : S → NNReal) (ha : Measurable a) : Measurable (next a) := by
    apply Measurable.untopD
    apply Measurable.iInf; intro j
    apply Measurable.ite
    · exact (measurableSet_lt ha (hC j)).inter
        (measurableSet_eq_fun (hM j) measurable_const).compl
    · exact (show Measurable (fun x : NNReal => (x : WithTop NNReal)) by fun_prop).comp (hC j)
    · exact measurable_const
  let A : Nat → S → NNReal := Nat.rec (next (fun _ => 0)) (fun _ a => next a)
  refine ⟨A, ?_, ?_⟩
  · intro k
    induction k with
    | zero => exact hm _ measurable_const
    | succ k hk => exact hm _ hk
  · intro w T hT hT0 hc hsound
    have hnext (a : S → NNReal) (k : Nat) (ha : a w < T k)
        (hl : ∀ i < k, T i ≤ a w) : next a w = T k := by
      have hInf : (⨅ j : Nat, if a w < C j w ∧ M j w ≠ 0
          then (C j w : WithTop NNReal) else ⊤) = (T k : WithTop NNReal) := by
        apply le_antisymm
        · obtain ⟨j,hj,hmark⟩ := hc k
          exact (iInf_le _ j).trans (by simp [hj,ha,hmark] <;> exact le_rfl)
        · apply le_iInf
          intro j; split_ifs with h
          · obtain ⟨i,hi⟩ := hsound j (lt_of_le_of_lt bot_le h.1) h.2
            rw [hi]
            apply WithTop.coe_le_coe.mpr
            apply hT.monotone
            by_contra! hlt
            exact (not_le_of_gt h.1) (hi ▸ hl i hlt)
          · exact le_top
      exact congrArg (WithTop.untopD 0) hInf
    intro k; induction k with
    | zero =>
      exact hnext (fun _ => 0) 0 hT0 (fun i hi => (Nat.not_lt_zero i hi).elim)
    | succ k hk =>
      change next (A k) w = T (k+1)
      apply hnext
      · rw [hk]; exact hT (Nat.lt_succ_self k)
      · intro i hi
        rw [hk]
        exact hT.monotone (Nat.le_of_lt_succ hi)
/-- The first arrival strictly after a time determines the jump count. -/
theorem count_eq_of_interval (T : Nat → Real)
    (hT : StrictMono T) (hdiv : Tendsto T atTop atTop)
    (n : Nat) (s : Real) (hlo : ∀ i < n, T i ≤ s) (hhi : s < T n) :
    LevyFoundations.jumpCount T s = n := by
  apply le_antisymm
  · by_contra! h
    exact (not_le_of_gt hhi) ((levy_foundations_jumpCountLtIff T hT hdiv n s).mp h)
  · by_contra! h
    have hh := hlo (LevyFoundations.jumpCount T s) h
    exact (lt_irrefl _) ((levy_foundations_jumpCountLtIff T hT hdiv _ s).mpr hh)
/-- At a positive time the left limit of a drift-free step path is its sum before that time. -/
theorem step_path_jump (T Y : Nat → Real)
    (hT : StrictMono T) (hdiv : Tendsto T atTop atTop) (h0 : 0 < T 0)
    (t : NNReal) (ht : 0 < t) :
    let f : NNReal → Real := fun u => LevyFoundations.piecewisePath 0 0 T Y (u : Real)
    (∃ k, T k = (t : Real) ∧ f t - Function.leftLim f t = Y k) ∨
      ((∀ k, T k ≠ (t : Real)) ∧ f t - Function.leftLim f t = 0) := by
  classical
  let f : NNReal → Real := fun u => LevyFoundations.piecewisePath 0 0 T Y (u : Real)
  change (∃ k, T k = (t : Real) ∧ f t - Function.leftLim f t = Y k) ∨
    ((∀ k, T k ≠ (t : Real)) ∧ f t - Function.leftLim f t = 0)
  let n := sInf {k : Nat | (t : Real) ≤ T k}
  have hne : ({k : Nat | (t : Real) ≤ T k} : Set Nat).Nonempty := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_atTop.mp hdiv) (t : Real))
    exact ⟨k,hk k le_rfl⟩
  have hn : (t : Real) ≤ T n := Nat.sInf_mem hne
  have hprev (i : Nat) (hi : i < n) : T i < (t : Real) := by
    by_contra! h
    exact (not_le_of_gt hi) (Nat.sInf_le h)
  let a : Real := if n = 0 then 0 else T (n-1)
  have ha0 : 0 ≤ a := by
    dsimp [a]
    split_ifs <;> [exact le_rfl; exact h0.le.trans (hT.monotone (Nat.zero_le _))]
  have ha : a < (t : Real) := by
    dsimp [a]
    split_ifs with h
    · exact_mod_cast ht
    · exact hprev _ (Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide))
  have ha' : a.toNNReal < t := by
    exact NNReal.coe_lt_coe.mp (by simpa [Real.toNNReal_of_nonneg ha0] using ha)
  have hlo (i : Nat) (hi : i < n) : T i ≤ a := by
    dsimp [a]
    split_ifs with h
    · omega
    · exact hT.monotone (by omega)
  have hleft : Tendsto f (𝓝[<] t) (𝓝 (∑ i ∈ Finset.range n, Y i)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [inter_mem_nhdsWithin (Iio t) (Ioi_mem_nhds ha')] with s hs
    have hsn : (s : Real) < (t : Real) := NNReal.coe_lt_coe.mpr hs.1
    have has : a < (s : Real) := by
      have h := NNReal.coe_lt_coe.mpr hs.2
      simpa [Real.toNNReal_of_nonneg ha0] using h
    have hc := count_eq_of_interval T hT hdiv n (s : Real)
      (fun i hi => (hlo i hi).trans has.le) (hsn.trans_le hn)
    simp [f,LevyFoundations.piecewisePath,hc]
  letI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hlim : Function.leftLim f t = ∑ i ∈ Finset.range n, Y i :=
    leftLim_eq_of_tendsto hleft
  by_cases h : T n = (t : Real)
  · left; refine ⟨n,h,?_⟩
    have hc := count_eq_of_interval T hT hdiv (n+1) (t : Real)
      (fun i hi => by
        rw [← h]
        exact hT.monotone (Nat.le_of_lt_succ hi))
      (by rw [← h]; exact hT (Nat.lt_succ_self n))
    rw [hlim]
    simp [f, LevyFoundations.piecewisePath,hc,Finset.sum_range_succ]
  · right
    have hlt : (t : Real) < T n := lt_of_le_of_ne hn (Ne.symm h)
    refine ⟨?_,?_⟩
    · intro k hk
      by_cases hkn : k < n
      · exact (ne_of_lt (hprev k hkn)) hk
      · exact (not_le_of_gt hlt) ((hT.monotone (Nat.le_of_not_gt hkn)).trans_eq hk)
    · have hc := count_eq_of_interval T hT hdiv n (t : Real)
        (fun i hi => (hprev i hi).le) hlt
      rw [hlim]
      simp [f, LevyFoundations.piecewisePath,hc]
/-- All actual arrival times and all marks can be recovered measurably from the path. -/
theorem solution
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real) (hr : 0 < r)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q)
    (hF : F {0} = 0) :
    ∃ (A : Nat → (NNReal → Real) → NNReal)
      (M : Nat → (NNReal → Real) → Real),
      (∀ k, Measurable (A k)) ∧ (∀ k, Measurable (M k)) ∧
      ∀ᵐ w ∂Q, ∀ k,
        A k (fun t : NNReal => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w) =
          (LevyFoundations.arrival tau k w).toNNReal ∧
        M k (fun t : NNReal => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w) =
          Y k w := by
  obtain ⟨C,M,hC,hM,hCM⟩ :=
    AvramDividend.Classical.avram_bv_jump8_turn9_measurable_exact_cadlag_selectors
  obtain ⟨A,hA,hExact⟩ := chronologicalSelectors C M hC hM
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let B (k : Nat) (f : NNReal → Real) : Real :=
    E (f,A k f) - E (f,if k = 0 then 0 else A (k-1) f)
  refine ⟨A,B,hA,?_,?_⟩
  · intro k
    apply Measurable.sub
    · exact hE.comp (measurable_id.prodMk (hA k))
    · apply hE.comp
      apply measurable_id.prodMk
      split_ifs
      · exact measurable_const
      · exact hA _
  have hmark : ∀ᵐ w ∂Q, ∀ k, Y k w ≠ 0 := by
    apply ae_all_iff.mpr; intro k
    rw [ae_iff]
    have h := (hd.law_mark k).measure_eq (p := fun y : Real => y = 0)
      (measurableSet_singleton 0)
    simp only [not_not]
    exact h.trans hF
  filter_upwards [levy_foundations_compoundDriverArrivalStrictMono hd hr,
    levy_foundations_compoundDriverArrivalDiverges hd hr,
    levy_foundations_compoundDriverFirstArrivalPos hd hr,
    AvramDividend.Classical.avram_a06_compoundPoissonCadlagAE_public hd hr 0,
    hmark] with w hT hdiv h0 hc hY
  let T : Nat → Real := fun k => LevyFoundations.arrival tau k w
  let S : Nat → NNReal := fun k => (T k).toNNReal
  let f : NNReal → Real := fun t => LevyFoundations.compoundPoisson 0 tau Y (t : Real) w
  have hpos (k : Nat) : 0 < T k := h0.trans_le (hT.monotone (Nat.zero_le k))
  have hS (k : Nat) : (S k : Real) = T k := Real.coe_toNNReal _ (hpos k).le
  have hmono : StrictMono S := by
    intro i j hij
    exact NNReal.coe_lt_coe.mp (by rw [hS,hS]; exact hT hij)
  have hS0 : 0 < S 0 := Real.toNNReal_pos.mpr h0
  have hright (t : NNReal) : ContinuousWithinAt f (Ici t) t := by
    have hh := (hc (t : Real)).1
    exact hh.comp NNReal.continuous_coe.continuousWithinAt
      (fun u hu => NNReal.coe_le_coe.mpr hu)
  have hleft (t : NNReal) (ht : 0 < t) :
      ∃ l : Real, Tendsto f (𝓝[<] t) (𝓝 l) := by
    obtain ⟨l,hl⟩ := (hc (t : Real)).2
    refine ⟨l,hl.comp ?_⟩
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => NNReal.coe_lt_coe.mpr hu)
  obtain ⟨hmarks,hcover⟩ := hCM f hright hleft
  have hjump (k : Nat) : f (S k) - Function.leftLim f (S k) = Y k w := by
    have hp : 0 < S k := Real.toNNReal_pos.mpr (hpos k)
    have hh := step_path_jump T (fun i => Y i w) hT hdiv h0 (S k) hp
    rcases hh with ⟨j,hj,hval⟩ | ⟨hn,_⟩
    · rw [hS k] at hj
      have he := hT.injective hj
      simpa [he, f, T, LevyFoundations.compoundPoisson] using hval
    · exact False.elim (hn k (hS k).symm)
  have hArr : ∀ k, A k f = S k := by
    apply hExact f S hmono hS0
    · intro k
      have hp : 0 < S k := Real.toNNReal_pos.mpr (hpos k)
      obtain ⟨j,hj⟩ := hcover (S k) hp (by rw [hjump]; exact hY k)
      refine ⟨j,hj,?_⟩
      have h := hmarks j (hj.symm ▸ hp)
      rw [hj,hjump] at h
      exact h ▸ hY k
    · intro j hp hm
      have hj := step_path_jump T (fun i => Y i w) hT hdiv h0 (C j f) hp
      rcases hj with ⟨k,hk,hv⟩ | ⟨_,hz⟩
      · exact ⟨k,NNReal.coe_injective (by rw [hS]; exact hk.symm)⟩
      · exact False.elim (hm ((hmarks j hp).trans hz))
  have hfcount (k : Nat) : f (S k) = ∑ i ∈ Finset.range (k+1), Y i w := by
    have hc' := count_eq_of_interval T hT hdiv (k+1) (T k)
      (fun i hi => hT.monotone (Nat.le_of_lt_succ hi)) (hT (Nat.lt_succ_self k))
    change LevyFoundations.piecewisePath 0 0 T (fun i => Y i w) (S k : Real) = _
    rw [hS]
    simp [LevyFoundations.piecewisePath,hc']
  have hfzero : f 0 = 0 := by
    have hc' := count_eq_of_interval T hT hdiv 0 0
      (fun i hi => (Nat.not_lt_zero i hi).elim) h0
    change LevyFoundations.piecewisePath 0 0 T (fun i => Y i w) 0 = _
    simp [LevyFoundations.piecewisePath,hc']
  intro k; change A k f = S k ∧ B k f = Y k w
  refine ⟨hArr k,?_⟩
  simp only [B,hEval f hright,hArr]
  cases k with
  | zero => simp [hfcount,hfzero]
  | succ k => simp [hfcount,Finset.sum_range_succ]
