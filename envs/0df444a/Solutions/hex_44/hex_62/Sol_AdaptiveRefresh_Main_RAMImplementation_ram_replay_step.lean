-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_replay_step
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:37:43.902048+00:00
-- url     : https://prove2.me/submissions/48f235ea-771d-43f6-b9a2-8d9230ea20a9

import Theorems.hex_72.hex_a0.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_reference_gap_cell

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
namespace AdaptiveRefresh.Main.RAMImplementation.ReplayStep
local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

local instance : IsProbabilityMeasure continuousTapeLaw := by
  unfold continuousTapeLaw
  infer_instance

def gapWindow (q : ℝ) (spec : ℕ × ℕ) : Set ℝ :=
  if spec.2 < spec.1 then Set.Ico (q ^ (spec.2 + 1)) (q ^ spec.2)
  else Set.Ico 0 (q ^ spec.2)

theorem gapWindow_disjoint (q : ℝ) (length : ℕ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Set.Pairwise (↑(Finset.range (length + 1)) : Set ℕ)
      (fun j k => Disjoint (gapWindow q (length, j)) (gapWindow q (length, k))) := by
  intro j hj k hk hne
  have hj' : j ≤ length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk' : k ≤ length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have haux : ∀ a b, a < b → b ≤ length →
      Disjoint (gapWindow q (length, a)) (gapWindow q (length, b)) := by
    intro a b hab hb
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hal : a < length := lt_of_lt_of_le hab hb
    have hpow : q ^ b ≤ q ^ (a + 1) := pow_le_pow_of_le_one hq₀.le hq₁.le (by omega)
    have ha_low : q ^ (a + 1) ≤ x := by
      unfold gapWindow at hxa
      rw [if_pos hal] at hxa
      exact hxa.1
    have hb_hi : x < q ^ b := by
      unfold gapWindow at hxb
      split at hxb <;> exact hxb.2
    linarith
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact haux j k hjk hk'
  · exact (hne rfl).elim
  · exact (haux k j hkj hj').symm

/-- The first successful Bernoulli trial in a block of bounded length, using
one uniform draw. The value length means that the block has no success. -/
noncomputable def geometricGap (q u : ℝ) (length : ℕ) : ℕ :=
  if h : ∃ j, j < length ∧ q ^ (j + 1) ≤ u then Nat.find h else length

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

theorem geometricGap_all_fail_iff (q u : ℝ) (length : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u < 1) :
    geometricGap q u length = length ↔ u < q ^ length := by
  classical
  constructor
  · intro he
    by_contra hn
    cases length with
    | zero =>
      exact hn (by simpa using hu)
    | succ length =>
      have hh : ∃ j, j < length + 1 ∧ q ^ (j + 1) ≤ u :=
        ⟨length, Nat.lt_succ_self _, le_of_not_gt hn⟩
      unfold geometricGap at he
      rw [dif_pos hh] at he
      have hlt := (Nat.find_spec hh).1
      omega
  · intro hu
    have hn : ¬ ∃ j, j < length ∧ q ^ (j + 1) ≤ u := by
      rintro ⟨j, hj, hju⟩
      exact (not_le_of_gt hu) ((pow_le_pow_of_index q hq (show j+1 ≤ length by omega)).trans hju)
    unfold geometricGap
    rw [dif_neg hn]

theorem gapWindow_iUnion_eq (q : ℝ) (length : ℕ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (⋃ j ∈ Finset.range (length + 1), gapWindow q (length, j)) = Set.Ico (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨j, _, hx⟩
    unfold gapWindow at hx
    split at hx
    · exact Set.Ico_subset_Ico (pow_nonneg hq₀.le _) (pow_le_one₀ hq₀.le hq₁.le) hx
    · exact Set.Ico_subset_Ico le_rfl (pow_le_one₀ hq₀.le hq₁.le) hx
  · intro hx
    let j := geometricGap q x length
    have hj : j ≤ length := by
      unfold j geometricGap
      split
      · next h => exact (Nat.find_spec h).1.le
      · exact le_rfl
    refine ⟨j, Nat.lt_succ_of_le hj, ?_⟩
    unfold gapWindow
    by_cases hjl : j < length
    · rw [if_pos hjl]
      exact (geometricGap_eq_iff q x length j ⟨hq₀.le, hq₁.le⟩ hx hjl).mp rfl
    · have hje : j = length := le_antisymm hj (le_of_not_gt hjl)
      rw [if_neg hjl, hje]
      exact ⟨hx.1, (geometricGap_all_fail_iff q x length ⟨hq₀.le, hq₁.le⟩ hx.2).mp hje⟩

theorem sum_gapWindow_restrict (q : ℝ) (length : ℕ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (A : Set ℝ) :
    (∑ j ∈ Finset.range (length + 1), volume.restrict (gapWindow q (length, j)) A) =
      volume.restrict (Set.Ico (0 : ℝ) 1) A := by
  have hmeas (j : ℕ) : MeasurableSet (gapWindow q (length, j)) := by
    unfold gapWindow
    split <;> exact measurableSet_Ico
  have hsum : (∑ j ∈ Finset.range (length + 1), volume.restrict (gapWindow q (length, j))) =
      volume.restrict (Set.Ico (0 : ℝ) 1) := by
    apply Measure.ext
    intro S hS
    simp only [Measure.coe_finsetSum, Finset.sum_apply]
    have hdisj : Set.Pairwise (↑(Finset.range (length + 1)) : Set ℕ)
        (fun j k => Disjoint (S ∩ gapWindow q (length, j)) (S ∩ gapWindow q (length, k))) :=
      fun j hj k hk hne => (gapWindow_disjoint q length hq₀ hq₁ hj hk hne).mono
        Set.inter_subset_right Set.inter_subset_right
    simp_rw [Measure.restrict_apply' (hmeas _)]
    rw [Measure.restrict_apply' measurableSet_Ico,
      ← measure_biUnion_finset hdisj (fun j _ => hS.inter (hmeas j)),
      ← Set.inter_iUnion₂, gapWindow_iUnion_eq q length hq₀ hq₁]
  simpa using congrArg (fun m : Measure ℝ => m A) hsum

/-- Discarding a deterministic number of uniform tape cells leaves the tape law. -/
theorem continuousTapeLaw_shift (start : ℕ) :
    MeasurePreserving (fun (ω : ℕ → ℝ) i => ω (start+i))
      continuousTapeLaw continuousTapeLaw := by
  let U : Measure ℝ := volume.restrict (Set.Ico 0 1)
  let X (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i
  have hX : iIndepFun X continuousTapeLaw := by
    unfold continuousTapeLaw
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  let shift (i : ℕ) := start+i
  have hIndep := iIndepFun.precomp (g := shift) (fun _ _ h => Nat.add_left_cancel h) hX
  have hm i : Measurable (X (shift i)) := measurable_pi_apply _
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  change continuousTapeLaw.map (fun ω i => X (shift i) ω) = _
  rw [hIndep.map_fun_eq_infinitePi_map hm]
  change Measure.infinitePi (fun i => continuousTapeLaw.map (X (shift i))) =
    Measure.infinitePi (fun _ : ℕ => U)
  congr 1
  funext i
  exact Measure.infinitePi_map_eval (fun _ : ℕ => U) (shift i)

private theorem referenceGapIndex_eq_iff (q : ℝ) (ω : ℕ → ℝ) {length j : ℕ} (hj : j ≤ length) :
    referenceGapIndex q ω length = j ↔
      (∀ i < j, 1-q ≤ ω i) ∧ (j < length → ω j < 1-q) := by
  classical
  unfold referenceGapIndex
  split
  next h =>
    have hs := Nat.find_spec h
    constructor
    · intro he
      refine ⟨?_,fun _ => he ▸ hs.2⟩
      intro i hi
      by_contra! hn
      have hm := Nat.find_min' h ⟨hi.trans_le hj,hn⟩
      omega
    · rintro ⟨hf,ht⟩
      have hj' : j < length := by
        by_contra! hh
        exact (not_lt_of_ge (hf _ (hs.1.trans_le hh))) hs.2
      refine le_antisymm (Nat.find_min' h ⟨hj',ht hj'⟩) ?_
      by_contra! hn
      exact (not_lt_of_ge (hf _ hn)) hs.2
  next h =>
    constructor
    · intro he
      subst j
      exact ⟨fun i hi => le_of_not_gt (fun hn => h ⟨i,hi,hn⟩),
        fun hj => (lt_irrefl _ hj).elim⟩
    · rintro ⟨_,ht⟩
      exact le_antisymm (le_of_not_gt fun hj => h ⟨j,hj,ht hj⟩) hj

theorem referenceGapIndex_le (q : ℝ) (ω : ℕ → ℝ) (length : ℕ) :
    referenceGapIndex q ω length ≤ length := by
  unfold referenceGapIndex
  split
  · next h => exact (Nat.find_spec h).1.le
  · rfl

theorem referenceGapIndex_measurable (q : ℝ) (length : ℕ) :
    Measurable (fun ω => referenceGapIndex q ω length) := by
  apply measurable_to_countable'
  intro j
  by_cases hj : j ≤ length
  · have he : (fun ω => referenceGapIndex q ω length) ⁻¹' {j} =
        (⋂ i : Fin j, (fun ω : ℕ → ℝ => ω i.val) ⁻¹' Set.Ici (1-q)) ∩
          (if j < length then (fun ω => ω j) ⁻¹' Set.Iio (1-q) else Set.univ) := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_inter_iff,Set.mem_iInter,
        Set.mem_Ici,referenceGapIndex_eq_iff q ω hj]
      by_cases hh : j < length <;> simp [hh,Fin.forall_iff]
    rw [he]
    apply (MeasurableSet.iInter fun i : Fin j => (measurable_pi_apply i.val) measurableSet_Ici).inter
    split
    · exact measurable_pi_apply j measurableSet_Iio
    · exact MeasurableSet.univ
  · convert MeasurableSet.empty using 1
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
    intro he
    exact hj (he ▸ referenceGapIndex_le q ω length)

theorem gapStepConsumed_measurable (q : ℝ) (length : ℕ) :
    Measurable (gapStepConsumed q length) :=
  (referenceGapIndex_measurable q length).add_const 1 |>.min measurable_const

theorem encodeOnGap_measurable (q : ℝ) (length j : ℕ) :
    Measurable (encodeOnGap q length j) := by
  unfold encodeOnGap
  fun_prop

theorem referenceGapDraw_measurable (q : ℝ) (length : ℕ) :
    Measurable (fun ω => referenceGapDraw q ω length) := by
  intro A hA
  have hset : (fun ω => referenceGapDraw q ω length) ⁻¹' A =
      ⋃ j : ℕ,
        ((fun ω => referenceGapIndex q ω length) ⁻¹' {j}) ∩
          ((fun ω : ℕ → ℝ => encodeOnGap q length j (ω 0)) ⁻¹' A) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩, fun ⟨_,rfl,h⟩ => h⟩
  rw [hset]
  exact MeasurableSet.iUnion fun j =>
    (referenceGapIndex_measurable q length (measurableSet_singleton j)).inter
      (((encodeOnGap_measurable q length j).comp (measurable_pi_apply 0)) hA)

theorem gapStepPair_measurable (q : ℝ) (length : ℕ) :
    Measurable (gapStepPair q length) := by
  refine (referenceGapDraw_measurable q length).prodMk ?_
  refine measurable_pi_lambda _ fun i => ?_
  intro S hS
  have heq : (fun ω : ℕ → ℝ => ω (gapStepConsumed q length ω + i)) ⁻¹' S =
      ⋃ k : ℕ, (gapStepConsumed q length ⁻¹' {k}) ∩ ((fun ω : ℕ → ℝ => ω (k + i)) ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k =>
    ((gapStepConsumed_measurable q length) (measurableSet_singleton k)).inter
      ((measurable_pi_apply (k + i)) hS)

def tapeCoordinateSpace (i : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap (fun ω => ω i) inferInstance

/-- Information available in tape coordinates at and after the start of a call. -/
def tapeFuture (i : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  ⨆ j ∈ Set.Ici i, tapeCoordinateSpace j

theorem tapeFuture_measurable_coordinate {i j : ℕ} (h : i ≤ j) :
    Measurable[tapeFuture i] (fun ω : ℕ → ℝ => ω j) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le j (le_iSup_of_le (show j ∈ Set.Ici i from h) le_rfl)

private theorem tapeFuture_shift_measurable (k : ℕ) :
    Measurable[tapeFuture k] (fun (ω : ℕ → ℝ) (i : ℕ) => ω (k + i)) := by
  letI : MeasurableSpace (ℕ → ℝ) := tapeFuture k
  exact measurable_pi_lambda _ fun i => tapeFuture_measurable_coordinate (by omega)

theorem tapeCoordinateSpace_le (i : ℕ) : tapeCoordinateSpace i ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  (measurable_pi_apply i).comap_le

/-- Information in analytical state i consists of coordinates 0 through i-1. -/
def tapePast : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq i := ⨆ j ∈ Set.Iio i, tapeCoordinateSpace j
  mono' i j hij := iSup_le fun k => iSup_le fun hk =>
    le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hk hij) le_rfl)
  le' i := iSup_le fun k => iSup_le fun _ => tapeCoordinateSpace_le k

theorem continuousTapeLaw_future_indep (i : ℕ) :
    Indep (tapePast i) (tapeFuture i) continuousTapeLaw := by
  have ht : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => ω k) continuousTapeLaw := by
    unfold continuousTapeLaw
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  have hs : Disjoint (Set.Iio i) (Set.Ici i) := by
    exact Set.disjoint_left.mpr (fun j hj hk => (not_lt_of_ge (show i ≤ j from hk)) (show j < i from hj))
  exact indep_iSup_of_disjoint (m := tapeCoordinateSpace) tapeCoordinateSpace_le ht.iIndep hs

def refGapCylinder (q : ℝ) (length j : ℕ) : Set (ℕ → ℝ) :=
  Set.pi (↑(Finset.range (min (j+1) length)) : Set ℕ)
    (fun i => if i < j then Set.Ico (1-q) 1 else Set.Ico 0 (1-q))

theorem tapePast_measurable_coordinate {i j : ℕ} (h : j < i) :
    Measurable[tapePast i] (fun ω : ℕ → ℝ => ω j) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le j (le_iSup_of_le (show j ∈ Set.Iio i from h) le_rfl)

private theorem refGapCylinder_past (q : ℝ) (length j : ℕ) :
    MeasurableSet[tapePast (min (j + 1) length)] (refGapCylinder q length j) := by
  rw [show refGapCylinder q length j =
      ⋂ i : Fin (min (j + 1) length),
        (fun ω : ℕ → ℝ => ω i.val) ⁻¹'
          (if i.val < j then Set.Ico (1 - q) 1 else Set.Ico 0 (1 - q)) by
      ext ω
      simp only [refGapCylinder, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
        Set.mem_iInter, Fin.forall_iff]
      exact ⟨fun h i hi => h i hi, fun h i hi => h i hi⟩]
  exact MeasurableSet.iInter fun i =>
    (tapePast_measurable_coordinate i.isLt) (by split <;> exact measurableSet_Ico)

theorem continuousTapeLaw_ae_unit :
    ∀ᵐ ω ∂continuousTapeLaw, ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hf := measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure ℝ).restrict (Set.Ico 0 1)) i
  exact hf.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ico)

theorem refGapCylinder_iff (q : ℝ) (ω : ℕ → ℝ) {length j : ℕ}
    (hj : j ≤ length) (hu : ∀ i, ω i ∈ Set.Ico (0:ℝ) 1) :
    ω ∈ refGapCylinder q length j ↔ referenceGapIndex q ω length = j := by
  rw [referenceGapIndex_eq_iff q ω hj]
  constructor
  · intro h
    refine ⟨fun i hi => ?_,fun hi => ?_⟩
    · have hw := h i (Finset.mem_range.mpr (lt_min (by omega) (by omega)))
      dsimp only at hw
      rw [if_pos hi] at hw
      exact hw.1
    · have hw := h j (Finset.mem_range.mpr (lt_min (by omega) hi))
      dsimp only at hw
      rw [if_neg (lt_irrefl j)] at hw
      exact hw.2
  · intro h i hi
    have hi' := Finset.mem_range.mp (show i ∈ Finset.range (min (j+1) length) from hi)
    by_cases hlt : i < j
    · simpa [if_pos hlt] using (show ω i ∈ Set.Ico (1-q) 1 from ⟨h.1 i hlt,(hu i).2⟩)
    · have he : i = j := by omega
      subst i
      have hs : j < length := by omega
      simpa using (show ω j ∈ Set.Ico 0 (1-q) from ⟨(hu j).1,h.2 hs⟩)

/-- One reference gap block yields a fresh uniform draw and an independent shifted tape. -/
theorem gapStepPair_map_eq (q : ℝ) (length : ℕ)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hl : 0 < length) :
    Measure.map (gapStepPair q length) continuousTapeLaw =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod continuousTapeLaw := by
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply (gapStepPair_measurable q length) (hA.prod hB)]
  let cell (j : ℕ) : Set (ℕ → ℝ) := {ω | referenceGapIndex q ω length = j}
  have hcellMeas (j : ℕ) : MeasurableSet (cell j) :=
    referenceGapIndex_measurable q length (measurableSet_singleton j)
  have hcellDisj : Set.Pairwise (↑(Finset.range (length + 1)) : Set ℕ)
      (fun j k => Disjoint (cell j ∩ (gapStepPair q length ⁻¹' (A ×ˢ B)))
        (cell k ∩ (gapStepPair q length ⁻¹' (A ×ˢ B)))) := by
    intro j _ k _ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hpre : gapStepPair q length ⁻¹' (A ×ˢ B) =
      ⋃ j ∈ Finset.range (length + 1), cell j ∩ (gapStepPair q length ⁻¹' (A ×ˢ B)) := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_inter_iff]
    exact ⟨fun h => ⟨referenceGapIndex q ω length,
      Nat.lt_succ_of_le (referenceGapIndex_le q ω length), rfl, h⟩,
      fun ⟨_, _, _, h⟩ => h⟩
  rw [hpre, measure_biUnion_finset hcellDisj
      (fun j _ => (hcellMeas j).inter ((gapStepPair_measurable q length) (hA.prod hB)))]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (length + 1)) :
      continuousTapeLaw (cell j ∩ (gapStepPair q length ⁻¹' (A ×ˢ B))) =
        volume.restrict (gapWindow q (length, j)) A * continuousTapeLaw B := by
    have hj' : j ≤ length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let k := min (j + 1) length
    let shift : (ℕ → ℝ) → (ℕ → ℝ) := fun ω i => ω (k + i)
    let drawEvt : Set (ℕ → ℝ) :=
      refGapCylinder q length j ∩ ((fun ω : ℕ → ℝ => encodeOnGap q length j (ω 0)) ⁻¹' A)
    have hpast : MeasurableSet[tapePast k] drawEvt := by
      refine (refGapCylinder_past q length j).inter ?_
      have h0 : 0 < k := lt_min (Nat.succ_pos j) hl
      exact ((encodeOnGap_measurable q length j).comp (tapePast_measurable_coordinate h0)) hA
    have hfut : MeasurableSet[tapeFuture k] (shift ⁻¹' B) :=
      (tapeFuture_shift_measurable k) hB
    have hcm : continuousTapeLaw (cell j ∩ (gapStepPair q length ⁻¹' (A ×ˢ B))) =
        continuousTapeLaw (drawEvt ∩ (shift ⁻¹' B)) := by
      apply measure_congr
      filter_upwards [continuousTapeLaw_ae_unit] with ω hω
      apply propext
      constructor
      · rintro ⟨hcj, hAB⟩
        have hcyl : ω ∈ refGapCylinder q length j :=
          (refGapCylinder_iff q ω hj' hω).mpr hcj
        have hcons : gapStepConsumed q length ω = k := by
          simp [gapStepConsumed, show referenceGapIndex q ω length = j from hcj, k]
        refine ⟨⟨hcyl, ?_⟩, ?_⟩
        · have hmemA : referenceGapDraw q ω length ∈ A := hAB.1
          simpa [referenceGapDraw, show referenceGapIndex q ω length = j from hcj] using hmemA
        · have hmemB : (fun i => ω (gapStepConsumed q length ω + i)) ∈ B := hAB.2
          simpa [shift, hcons] using hmemB
      · rintro ⟨⟨hcyl, hA'⟩, hB'⟩
        have hcj : referenceGapIndex q ω length = j :=
          (refGapCylinder_iff q ω hj' hω).mp hcyl
        have hcons : gapStepConsumed q length ω = k := by
          simp [gapStepConsumed, hcj, k]
        refine ⟨hcj, ?_, ?_⟩
        · change referenceGapDraw q ω length ∈ A
          simpa [referenceGapDraw, hcj] using hA'
        · change (fun i => ω (gapStepConsumed q length ω + i)) ∈ B
          simpa [shift, hcons] using hB'
    rw [hcm]
    rw [((continuousTapeLaw_future_indep k).indepSet_of_measurableSet hpast hfut).measure_inter_eq_mul]
    have hleft : continuousTapeLaw drawEvt = volume.restrict (gapWindow q (length, j)) A := by
      have hcmL : continuousTapeLaw drawEvt =
          continuousTapeLaw (cell j ∩ ((fun ω => referenceGapDraw q ω length) ⁻¹' A)) := by
        apply measure_congr
        filter_upwards [continuousTapeLaw_ae_unit] with ω hω
        apply propext
        constructor
        · rintro ⟨hcyl, hA'⟩
          have hcj := (refGapCylinder_iff q ω hj' hω).mp hcyl
          exact ⟨hcj, by simpa [referenceGapDraw, hcj] using hA'⟩
        · rintro ⟨hcj, hA'⟩
          change referenceGapIndex q ω length = j at hcj
          change referenceGapDraw q ω length ∈ A at hA'
          rw [referenceGapDraw, hcj] at hA'
          exact ⟨(refGapCylinder_iff q ω hj' hω).mpr hcj, hA'⟩
      rw [hcmL]
      have hmap := (ram_reference_gap_cell q length j hq₀ hq₁ hl hj' : _ = volume.restrict (gapWindow q (length,j)))
      have hres := congrArg (fun m : Measure ℝ => m A) hmap
      rw [Measure.map_apply (referenceGapDraw_measurable q length) hA,
        Measure.restrict_apply ((referenceGapDraw_measurable q length) hA),
        Set.inter_comm] at hres
      exact hres
    have hright : continuousTapeLaw (shift ⁻¹' B) = continuousTapeLaw B :=
      (continuousTapeLaw_shift k).measure_preimage hB.nullMeasurableSet
    rw [hleft, hright]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    sum_gapWindow_restrict q length hq₀ hq₁ A]

/-- Splitting off the leading coordinate of `continuousTapeLaw` gives a uniform draw
and an independent copy of `continuousTapeLaw`. -/
theorem rawStepPair_map_eq :
    Measure.map (fun (ω : ℕ → ℝ) => (ω 0, fun i => ω (1 + i))) continuousTapeLaw =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod continuousTapeLaw := by
  symm
  apply Measure.prod_eq
  intro A B hA hB
  have hm : Measurable (fun (ω : ℕ → ℝ) => (ω 0, fun i => ω (1 + i))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun i => measurable_pi_apply (1 + i))
  rw [Measure.map_apply hm (hA.prod hB)]
  have hpast : MeasurableSet[tapePast 1] ((fun ω : ℕ → ℝ => ω 0) ⁻¹' A) :=
    (tapePast_measurable_coordinate (by omega : 0 < 1)) hA
  have hfut : MeasurableSet[tapeFuture 1] ((fun ω i => ω (1 + i)) ⁻¹' B) :=
    (tapeFuture_shift_measurable 1) hB
  have hpre : (fun ω : ℕ → ℝ => (ω 0, fun i => ω (1 + i))) ⁻¹' (A ×ˢ B) =
      ((fun ω : ℕ → ℝ => ω 0) ⁻¹' A) ∩ ((fun ω i => ω (1 + i)) ⁻¹' B) := rfl
  rw [hpre, ((continuousTapeLaw_future_indep 1).indepSet_of_measurableSet hpast hfut).measure_inter_eq_mul]
  have h0 : continuousTapeLaw ((fun ω : ℕ → ℝ => ω 0) ⁻¹' A) =
      volume.restrict (Set.Ico (0 : ℝ) 1) A := by
    have hev : Measure.map (fun ω : ℕ → ℝ => ω 0) continuousTapeLaw =
        volume.restrict (Set.Ico (0 : ℝ) 1) := by
      unfold continuousTapeLaw
      exact Measure.infinitePi_map_eval _ 0
    rw [← hev, Measure.map_apply (measurable_pi_apply 0) hA]
  have h1 : continuousTapeLaw ((fun ω i => ω (1 + i)) ⁻¹' B) = continuousTapeLaw B :=
    (continuousTapeLaw_shift 1).measure_preimage hB.nullMeasurableSet
  rw [h0, h1]

theorem adaptiveStep_map_eq (q : ℝ) (mode : ℕ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Measure.map (adaptiveStep q mode) continuousTapeLaw =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod continuousTapeLaw := by
  cases mode with
  | zero => exact rawStepPair_map_eq
  | succ length => exact gapStepPair_map_eq q (length + 1) hq₀ hq₁ (Nat.succ_pos _)

theorem adaptiveStep_measurable_uncurry (q : ℝ) :
    Measurable (fun p : ℕ × (ℕ → ℝ) => adaptiveStep q p.1 p.2) := by
  intro S hS
  have heq : (fun p : ℕ × (ℕ → ℝ) => adaptiveStep q p.1 p.2) ⁻¹' S =
      ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ (adaptiveStep q m ⁻¹' S) := by
    ext ⟨m, ω⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨m, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m => (measurableSet_singleton m).prod ?_
  cases m with
  | zero =>
    exact ((measurable_pi_apply 0).prodMk
      (measurable_pi_lambda _ fun i => measurable_pi_apply (1 + i))) hS
  | succ length =>
    exact (gapStepPair_measurable q (length + 1)) hS
end AdaptiveRefresh.Main.RAMImplementation.ReplayStep

open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
theorem solution (q : ℝ) :
    Measurable (fun p : ℕ × (ℕ → ℝ) => adaptiveStep q p.1 p.2) ∧
    (∀ k, Measurable (gapStepConsumed q k)) ∧
    (∀ k, 0 < q → q < 1 → Measure.map (adaptiveStep q k) continuousTapeLaw =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod continuousTapeLaw) :=
  ⟨ReplayStep.adaptiveStep_measurable_uncurry q, ReplayStep.gapStepConsumed_measurable q,
    ReplayStep.adaptiveStep_map_eq q⟩
