-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_uniform_sampling_horizon
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:11:17.241566+00:00
-- url     : https://prove2.me/submissions/e60ccd34-955c-4431-bfdf-83e5f787187d

import Definitions.hex_3c.hex_ad.Def_AdaptiveRefresh_Main_RAMGapSampling
import Theorems.hex_d7.hex_a1.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_gap_tail
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace AdaptiveRefresh.Main.RAMImplementation.SamplingHorizon
def tapeCoordinateSpace (i : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap (fun ω => ω i) inferInstance

theorem tapeCoordinateSpace_le (i : ℕ) : tapeCoordinateSpace i ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  (measurable_pi_apply i).comap_le

/-- Information in analytical state i consists of coordinates 0 through i-1. -/
def tapePast : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq i := ⨆ j ∈ Set.Iio i, tapeCoordinateSpace j
  mono' i j hij := iSup_le fun k => iSup_le fun hk =>
    le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hk hij) le_rfl)
  le' i := iSup_le fun k => iSup_le fun _ => tapeCoordinateSpace_le k

/-- Pay for the expected output size with the first part of the instruction
budget, and use the remaining threshold to choose the failure probability. -/
theorem gapCollector_failure_of_slack (q : ℝ) (length threshold slack : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hthreshold : 2 * (1-q) * (length : ℝ) + (slack : ℝ) ≤ (threshold : ℝ)) :
    (2 : ℝ)⁻¹ ^ threshold * (2-q)^length ≤ (2 : ℝ)⁻¹ ^ slack := by
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : 0 < Real.log 2 := by linarith
  have hl : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  have hmul := mul_le_mul_of_nonneg_right hthreshold hlog.le
  have hpay := mul_le_mul_of_nonneg_left hhalf
    (show 0 ≤ 2*(1-q)*(length:ℝ) by positivity)
  have hexp : -(threshold:ℝ)*Real.log 2 + (length:ℝ)*(1-q) ≤ -(slack:ℝ)*Real.log 2 := by
    nlinarith only [hmul,hpay]
  have hbase : 2-q ≤ Real.exp (1-q) := by linarith [Real.add_one_le_exp (1-q)]
  have hrewrite (n : ℕ) : (2:ℝ)⁻¹^n = Real.exp (-(n:ℝ)*Real.log 2) := by
    have hp : (2:ℝ)^n = Real.exp ((n:ℝ)*Real.log 2) := by
      simpa [Real.exp_log (show 0 < (2:ℝ) by norm_num)] using (Real.exp_nat_mul (Real.log 2) n).symm
    rw [inv_pow, hp, ← Real.exp_neg, neg_mul]
  calc
    _ ≤ (2:ℝ)⁻¹^threshold * Real.exp (1-q)^length := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hq.2]) hbase _) (by positivity)
    _ = Real.exp (-(threshold:ℝ)*Real.log 2 + (length:ℝ)*(1-q)) := by
      rw [hrewrite, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by rw [hrewrite]; exact Real.exp_le_exp.mpr hexp

theorem gapCollector_failure_capacity (q : ℝ) (length threshold m a : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hthreshold : 2 * (1-q) * (length : ℝ) +
      ((a * ((max 2 m).log2+1) : ℕ) : ℝ) ≤ (threshold : ℝ)) :
    (2 : ℝ)⁻¹ ^ threshold * (2-q)^length ≤ (((max 2 m : ℕ) : ℝ)⁻¹)^a := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hp : M < 2^(M.log2+1) := Nat.lt_log2_self
  have hp' : (M:ℝ) ≤ (2:ℝ)^(M.log2+1) := by exact_mod_cast hp.le
  have hi : ((2:ℝ)^(M.log2+1))⁻¹ ≤ (M:ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (by omega)) hp'
  refine (gapCollector_failure_of_slack q length threshold (a*(M.log2+1)) hq hthreshold).trans ?_
  rw [Nat.mul_comm, pow_mul, inv_pow]
  exact pow_le_pow_left₀ (by positivity) hi a

/-- Information available in tape coordinates at and after the start of a call. -/
def tapeFuture (i : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  ⨆ j ∈ Set.Ici i, tapeCoordinateSpace j

theorem continuousTapeLaw_future_indep (i : ℕ) :
    Indep (tapePast i) (tapeFuture i) continuousTapeLaw := by
  have ht : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => ω k) continuousTapeLaw := by
    unfold continuousTapeLaw
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  have hs : Disjoint (Set.Iio i) (Set.Ici i) := by
    exact Set.disjoint_left.mpr (fun j hj hk => (not_lt_of_ge (show i ≤ j from hk)) (show j < i from hj))
  exact indep_iSup_of_disjoint (m := tapeCoordinateSpace) tapeCoordinateSpace_le ht.iIndep hs

/-- An adaptive call has the same failure bound as its fixed-parameter versions.
The countable alternatives encode its start index and its parameters. Once an
alternative is chosen, its failure test examines only the unread tape. -/
theorem failure_of_adaptive_tape_call {ι : Type*} [Countable ι]
    (readAt : ι → ℕ) (chosen bad : ι → Set (ℕ → ℝ)) (δ : ENNReal)
    (hchosen : ∀ i, MeasurableSet[tapePast (readAt i)] (chosen i))
    (hbad : ∀ i, MeasurableSet[tapeFuture (readAt i)] (bad i))
    (hdisj : Pairwise (fun i j => Disjoint (chosen i) (chosen j)))
    (hprob : ∀ i, continuousTapeLaw (bad i) ≤ δ) :
    continuousTapeLaw (⋃ i, chosen i ∩ bad i) ≤ δ := by
  have hc : ∀ i, MeasurableSet (chosen i) := fun i => tapePast.le _ _ (hchosen i)
  have hsum : (∑' i, continuousTapeLaw (chosen i)) ≤ 1 := by
    rw [← measure_iUnion hdisj hc]
    simpa only [measure_univ] using (measure_mono (μ := continuousTapeLaw) (Set.subset_univ (⋃ i, chosen i)))
  calc
    _ ≤ ∑' i, continuousTapeLaw (chosen i ∩ bad i) := measure_iUnion_le _
    _ = ∑' i, continuousTapeLaw (chosen i) * continuousTapeLaw (bad i) := by
      congr 1
      funext i
      exact ((continuousTapeLaw_future_indep (readAt i)).indepSet_of_measurableSet
        (hchosen i) (hbad i)).measure_inter_eq_mul
    _ ≤ ∑' i, continuousTapeLaw (chosen i) * δ :=
      ENNReal.tsum_le_tsum (fun i => by gcongr; exact hprob i)
    _ ≤ δ := by
      rw [ENNReal.tsum_mul_right]
      calc
        _ ≤ 1 * δ := by gcongr
        _ = δ := one_mul _

theorem tapeFuture_measurable_coordinate {i j : ℕ} (h : i ≤ j) :
    Measurable[tapeFuture i] (fun ω : ℕ → ℝ => ω j) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le j (le_iSup_of_le (show j ∈ Set.Ici i from h) le_rfl)

private theorem geometricGap_lt_iff (q u : ℝ) (length bound : ℕ) :
    geometricGap q u length < bound ↔
      length < bound ∨ ∃ j : Fin (min length bound), q^(j.val+1) ≤ u := by
  classical
  unfold geometricGap
  split
  next h =>
    have hs := Nat.find_spec h
    constructor
    · intro hlt
      exact Or.inr ⟨⟨Nat.find h, Nat.lt_min.mpr ⟨hs.1,hlt⟩⟩,hs.2⟩
    · rintro (hlt | ⟨j,hj⟩)
      · exact hs.1.trans hlt
      · have hh := Nat.lt_min.mp j.isLt
        exact (Nat.find_min' h ⟨hh.1,hj⟩).trans_lt hh.2
  next h =>
    constructor
    · exact Or.inl
    · rintro (hb | ⟨j,hj⟩)
      · exact hb
      · exact (h ⟨j.val,(Nat.lt_min.mp j.isLt).1,hj⟩).elim

theorem geometricGap_measurable (q : ℝ) (length : ℕ) :
    Measurable (fun u => geometricGap q u length) := by
  have hsets (k : ℕ) : MeasurableSet {u | geometricGap q u length < k} := by
    by_cases hb : length < k
    · have he : {u | geometricGap q u length < k} = Set.univ := by
        ext u
        simp [geometricGap_lt_iff,hb]
      rw [he]
      exact MeasurableSet.univ
    · have he : {u | geometricGap q u length < k} =
          ⋃ j : Fin (min length k), Set.Ici (q^(j.val+1)) := by
        ext u
        simp [geometricGap_lt_iff,hb]
      rw [he]
      exact MeasurableSet.iUnion fun _ => measurableSet_Ici
  apply measurable_to_countable'
  intro k
  have he : (fun u => geometricGap q u length) ⁻¹' {k} =
      {u | geometricGap q u length < k+1} \ {u | geometricGap q u length < k} := by
    ext u
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_diff,Set.mem_setOf_eq]
    omega
  rw [he]
  exact (hsets _).diff (hsets _)

/-- The count of selected entries observes only the tape after the start of the call. -/
theorem gapSelect_length_future_measurable (q : ℝ) (start length : ℕ) :
    ∀ (draw offset : ℕ), start ≤ draw →
      Measurable[tapeFuture start] (fun ω => (gapSelect q ω draw offset length).length) := by
  induction length using Nat.strong_induction_on with
  | h length ih =>
    intro draw offset hdraw
    let gap (ω : ℕ → ℝ) := geometricGap q (ω draw) length
    have hgap : Measurable[tapeFuture start] gap :=
      (geometricGap_measurable q length).comp (tapeFuture_measurable_coordinate hdraw)
    let count (k : ℕ) (ω : ℕ → ℝ) :=
      if k < length then (gapSelect q ω (draw+1) (offset+k+1) (length-k-1)).length+1 else 0
    have hcount k : Measurable[tapeFuture start] (count k) := by
      by_cases hk : k < length
      · have hlt : length-k-1 < length := by omega
        simpa [count,hk] using (ih _ hlt (draw+1) (offset+k+1) (by omega)).add_const 1
      · simpa [count,hk] using (measurable_const : Measurable[tapeFuture start] (fun _ : ℕ → ℝ => (0:ℕ)))
    have he (ω : ℕ → ℝ) : (gapSelect q ω draw offset length).length = count (gap ω) ω := by
      rw [gapSelect]
      unfold count gap
      split <;> simp_all
    letI : MeasurableSpace (ℕ → ℝ) := tapeFuture start
    change Measurable (fun ω => (gapSelect q ω draw offset length).length)
    apply measurable_to_countable'
    intro y
    have hs : (fun ω => (gapSelect q ω draw offset length).length) ⁻¹' {y} =
        ⋃ k, (gap ⁻¹' {k}) ∩ (count k ⁻¹' {y}) := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_inter_iff,he]
      exact ⟨fun h => ⟨gap ω,rfl,h⟩,fun ⟨k,hk,hy⟩ => hk.symm ▸ hy⟩
    rw [hs]
    exact MeasurableSet.iUnion fun k =>
      (hgap (measurableSet_singleton k)).inter ((hcount k) (measurableSet_singleton y))

/-- The sampler's failure bound is preserved even when the start position and
the size of the next block are selected from the already read draws. -/
theorem adaptive_gapSelect_tail {ι : Type*} [Countable ι]
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (m a : ℕ)
    (readAt offset length threshold : ι → ℕ) (chosen : ι → Set (ℕ → ℝ))
    (hchosen : ∀ i, MeasurableSet[tapePast (readAt i)] (chosen i))
    (hdisj : Pairwise (fun i j => Disjoint (chosen i) (chosen j)))
    (hthreshold : ∀ i, 2 * (1-q) * (length i : ℝ) +
      ((a * ((max 2 m).log2+1) : ℕ) : ℝ) ≤ (threshold i : ℝ)) :
    continuousTapeLaw {ω | ∃ i, ω ∈ chosen i ∧
      threshold i ≤ (gapSelect q ω (readAt i) (offset i) (length i)).length} ≤
      ENNReal.ofReal ((((max 2 m : ℕ) : ℝ)⁻¹)^a) := by
  let bad (i : ι) :=
    {ω | threshold i ≤ (gapSelect q ω (readAt i) (offset i) (length i)).length}
  have hb (i : ι) : MeasurableSet[tapeFuture (readAt i)] (bad i) :=
    (gapSelect_length_future_measurable q (readAt i) (length i) (readAt i) (offset i)
      le_rfl) (measurableSet_Ici)
  have hprob (i : ι) : continuousTapeLaw (bad i) ≤
      ENNReal.ofReal ((((max 2 m : ℕ) : ℝ)⁻¹)^a) :=
    (ram_gap_tail q (length i) (readAt i) (offset i) (threshold i) hq).trans
      (ENNReal.ofReal_le_ofReal (gapCollector_failure_capacity q (length i)
        (threshold i) m a hq (hthreshold i)))
  have he : {ω | ∃ i, ω ∈ chosen i ∧
      threshold i ≤ (gapSelect q ω (readAt i) (offset i) (length i)).length} =
      ⋃ i, chosen i ∩ bad i := by
    ext ω
    simp [bad]
  rw [he]
  exact failure_of_adaptive_tape_call readAt chosen bad _ hchosen hb hdisj hprob

/-- Union-bound the output-sensitive work tails over every sampling call in the
finite reference horizon. Each call may choose its tape start and block size
using its own past. -/
theorem adaptive_gap_failure_over_horizon {ι : Type*} [Countable ι]
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (m g : ℕ) (hgm : g ≤ m) (c : ℝ)
    (readAt offset length threshold : Fin (8*(g+1)^2+1) → ι → ℕ)
    (chosen : Fin (8*(g+1)^2+1) → ι → Set (ℕ → ℝ))
    (hchosen : ∀ j i, MeasurableSet[tapePast (readAt j i)] (chosen j i))
    (hdisj : ∀ j, Pairwise (fun i k => Disjoint (chosen j i) (chosen j k)))
    (hthreshold : ∀ j i, 2 * (1-q) * (length j i : ℝ) +
      (((⌈c⌉₊+8) * ((max 2 m).log2+1) : ℕ) : ℝ) ≤ (threshold j i : ℝ)) :
    continuousTapeLaw {ω | ∃ j i, ω ∈ chosen j i ∧
      threshold j i ≤ (gapSelect q ω (readAt j i) (offset j i) (length j i)).length} ≤
      ENNReal.ofReal (budgetFailureHalf m c) := by
  let M : ℝ := ((max 2 m : ℕ):ℝ)
  let N := 8*(g+1)^2+1
  let d := ⌈c⌉₊
  let bad (j : Fin N) := {ω | ∃ i, ω ∈ chosen j i ∧
      threshold j i ≤ (gapSelect q ω (readAt j i) (offset j i) (length j i)).length}
  have hper j : continuousTapeLaw (bad j) ≤ ENNReal.ofReal (M⁻¹ ^ (d+8)) :=
    adaptive_gapSelect_tail q hq m (d+8) (readAt j) (offset j) (length j) (threshold j)
      (chosen j) (hchosen j) (hdisj j) (hthreshold j)
  have he : {ω | ∃ j i, ω ∈ chosen j i ∧
      threshold j i ≤ (gapSelect q ω (readAt j i) (offset j i) (length j i)).length} =
      ⋃ j : Fin N, bad j := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    rfl
  rw [he]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hper).trans ?_)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hM : 2 ≤ M := by dsimp [M]; exact_mod_cast le_max_left 2 m
  have hMpos : 0 < M := by linarith
  have hg : (g:ℝ) ≤ M := by dsimp [M]; exact_mod_cast hgm.trans (le_max_right _ _)
  have hN : (N:ℝ) ≤ M^7 := by
    dsimp [N]
    push_cast
    have hquad : ((g:ℝ)+1)^2 ≤ (M+1)^2 := by gcongr
    have haux : 8*((g:ℝ)+1)^2+1 ≤ 19*M^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ 3*M+2 by positivity)]
    have h32 : (32:ℝ) ≤ M^5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hM 5
      norm_num at h
      exact h
    calc
      _ ≤ 19*M^2 := haux
      _ ≤ M^5*M^2 := by gcongr; linarith
      _ = _ := by ring
  have hd : M⁻¹^d ≤ Real.rpow M (-c) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hMpos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (Nat.le_ceil _))
  have hinv : M⁻¹ ≤ 1/2 := by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2) hM
  calc
    _ ≤ M^7 * M⁻¹^(d+8) := by gcongr
    _ = M⁻¹^d * M⁻¹ := by
      rw [show d+8 = 7+(d+1) by omega,pow_add,←mul_assoc,←mul_pow,mul_inv_cancel₀ hMpos.ne',one_pow,one_mul,pow_succ]
    _ ≤ Real.rpow M (-c) * (1/2) := mul_le_mul hd hinv (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg hMpos.le _)
    _ = _ := by unfold budgetFailureHalf; change _ = Real.rpow M (-c)/2; ring

private theorem pow_le_one_of_unit (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    q ^ i ≤ 1 := pow_le_one₀ hq.1 hq.2

private theorem pow_le_pow_of_index (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {i j : ℕ} (hij : i ≤ j) : q ^ j ≤ q ^ i := by
  rw [show j = i + (j - i) by omega, pow_add]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one_of_unit q hq (j-i)) (pow_nonneg hq.1 i)

theorem geometricGap_eq_iff (q u : ℝ) (length j : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hj : j < length) :
    geometricGap q u length = j ↔ u ∈ Set.Ico (q ^ (j + 1)) (q ^ j) := by
  classical
  constructor
  · intro he
    unfold geometricGap at he
    split at he
    · rename_i h
      have hlower := (Nat.find_spec h).2
      rw [he] at hlower
      refine ⟨hlower, ?_⟩
      cases j with
      | zero => simpa using hu.2
      | succ j =>
        by_contra hge
        have hprev : j < length ∧ q ^ (j + 1) ≤ u := ⟨by omega, le_of_not_gt hge⟩
        have hmin := Nat.find_min' h hprev
        omega
    · omega
  · intro hu'
    have h : ∃ i, i < length ∧ q ^ (i + 1) ≤ u := ⟨j, hj, hu'.1⟩
    unfold geometricGap
    rw [dif_pos h]
    apply Nat.le_antisymm (Nat.find_min' h ⟨hj, hu'.1⟩)
    by_contra hlt
    have hpow := pow_le_pow_of_index q hq (show Nat.find h + 1 ≤ j by omega)
    exact (not_le_of_gt hu'.2) (hpow.trans (Nat.find_spec h).2)

/-- Increasing the candidate block length preserves every earlier accepted rank. -/
theorem gapSelect_length_mono (q : ℝ) (ω : ℕ → ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hω : ∀ j, ω j ∈ Set.Ico (0:ℝ) 1) (start short long : ℕ) (hle : short ≤ long) :
    (gapSelect q ω start 0 short).length ≤ (gapSelect q ω start 0 long).length := by
  suffices aux : ∀ (n z d off : ℕ), n ≤ z →
      (gapSelect q ω d off n).length ≤ (gapSelect q ω d off z).length from aux _ _ _ _ hle
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z d off hn
    by_cases hk : geometricGap q (ω d) n < n
    · let g := geometricGap q (ω d) n
      have hz : g < z := hk.trans_le hn
      have hg : geometricGap q (ω d) z = g :=
        (geometricGap_eq_iff _ _ z g hq (hω d) hz).mpr
          ((geometricGap_eq_iff _ _ n g hq (hω d) hk).mp rfl)
      have hrec := ih (n-g-1) (by dsimp [g]; omega) (z-g-1) (d+1) (off+g+1) (by omega)
      conv_lhs => rw [gapSelect]
      conv_rhs => rw [gapSelect]
      simp only [hg,if_pos hk,if_pos hz,List.length_cons,Nat.add_le_add_iff_right]
      exact hrec
    · conv_lhs => rw [gapSelect]
      simp [hk]

end AdaptiveRefresh.Main.RAMImplementation.SamplingHorizon
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation AdaptiveRefresh.Main.RAMImplementation.SamplingHorizon
/-- One event controls every feasible repair, including starts and lengths selected
adaptively: compare each sampled length with the fixed maximal candidate length. -/
theorem solution (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (m g cap : ℕ) (hgm : g ≤ m) (c : ℝ) :
    ∃ bad : Set (ℕ → ℝ), continuousTapeLaw bad ≤ ENNReal.ofReal (budgetFailureHalf m c) ∧
      ∀ ω, ω ∉ bad → (∀ j, ω j ∈ Set.Ico (0:ℝ) 1) → ∀ start ≤ 8*(g+1)^2,
      ∀ len ≤ cap, (gapSelect q ω start 0 len).length <
        ⌈2*(1-q)*(cap:ℝ)⌉₊ + (⌈c⌉₊+8)*((max 2 m).log2+1) := by
  let th := ⌈2*(1-q)*(cap:ℝ)⌉₊ + (⌈c⌉₊+8)*((max 2 m).log2+1)
  let chosen := fun (_ : Fin (8*(g+1)^2+1)) (_ : Unit) => (Set.univ : Set (ℕ → ℝ))
  have ht : 2*(1-q)*(cap:ℝ) + (((⌈c⌉₊+8)*((max 2 m).log2+1):ℕ):ℝ) ≤ th := by
    dsimp [th]
    rw [Nat.cast_add]
    gcongr
    exact Nat.le_ceil (2*(1-q)*(cap:ℝ))
  have h := adaptive_gap_failure_over_horizon q hq m g hgm c
    (fun j _ => j.val) (fun _ _ => 0) (fun _ _ => cap) (fun _ _ => th) chosen
    (fun _ _ => MeasurableSet.univ) (fun _ => fun _ _ hn => (hn (Subsingleton.elim _ _)).elim)
    (fun _ _ => ht)
  refine ⟨_,h,?_⟩
  intro ω hω hv d hd l hl
  apply lt_of_le_of_lt (gapSelect_length_mono q ω hq hv d l cap hl)
  by_contra! hh
  exact hω ⟨⟨d,by omega⟩,(),Set.mem_univ _,hh⟩

