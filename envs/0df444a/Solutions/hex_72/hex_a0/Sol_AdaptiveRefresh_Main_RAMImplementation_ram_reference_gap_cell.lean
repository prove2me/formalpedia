-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_reference_gap_cell
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:34:34.14488+00:00
-- url     : https://prove2.me/submissions/9e28537c-0b81-4cd0-a457-231a6033f310

import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay

open MeasureTheory
open scoped ENNReal BigOperators
namespace AdaptiveRefresh.Main.RAMImplementation.GapCellProof
def gapWindow (q : ℝ) (spec : ℕ × ℕ) : Set ℝ :=
  if spec.2 < spec.1 then Set.Ico (q ^ (spec.2 + 1)) (q ^ spec.2)
  else Set.Ico 0 (q ^ spec.2)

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

def refGapCylinder (q : ℝ) (length j : ℕ) : Set (ℕ → ℝ) :=
  Set.pi (↑(Finset.range (min (j+1) length)) : Set ℕ)
    (fun i => if i < j then Set.Ico (1-q) 1 else Set.Ico 0 (1-q))

private local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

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

private theorem gapIndex_cell_restrict_eq (q : ℝ) (length j : ℕ) (hj : j ≤ length) :
    continuousTapeLaw.restrict {ω | referenceGapIndex q ω length = j} =
      continuousTapeLaw.restrict (refGapCylinder q length j) := by
  apply Measure.ext
  intro A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
  apply measure_congr
  filter_upwards [continuousTapeLaw_ae_unit] with ω hω
  exact propext (and_congr_right fun _ => (refGapCylinder_iff q ω hj hω).symm)

/-- The affine map used to fill an interval after a gap length has been chosen. -/
theorem uniform_affine_map (a b : ℝ) (hab : a < b) :
    Measure.map (fun x : ℝ => a + (b-a)*x) (volume.restrict (Set.Ico 0 1)) =
      ENNReal.ofReal ((b-a)⁻¹) • volume.restrict (Set.Ico a b) := by
  let d := b-a
  let f : ℝ → ℝ := fun x => a+d*x
  have hd : 0 < d := sub_pos.mpr hab
  have hm : Measurable (fun x : ℝ => d*x) := measurable_const.mul measurable_id
  have ha : Measurable (fun x : ℝ => a+x) := measurable_const.add measurable_id
  have hf : Measurable f := ha.comp hm
  have he : f ⁻¹' Set.Ico a b = Set.Ico 0 1 := by
    ext x
    change (a ≤ a+d*x ∧ a+d*x < b) ↔ (0 ≤ x ∧ x < 1)
    constructor
    · rintro ⟨h₀,h₁⟩
      refine ⟨nonneg_of_mul_nonneg_right (by linarith : 0 ≤ d*x) hd, ?_⟩
      by_contra! hx
      have hx' := mul_le_mul_of_nonneg_left hx hd.le
      dsimp [d] at *
      linarith
    · rintro ⟨h₀,h₁⟩
      have hp := mul_nonneg hd.le h₀
      have hlt := mul_lt_mul_of_pos_left h₁ hd
      dsimp [d] at *
      constructor <;> linarith
  have hmap : Measure.map f volume = ENNReal.ofReal d⁻¹ • volume := by
    change Measure.map ((fun x : ℝ => a+x) ∘ fun x : ℝ => d*x) volume = _
    rw [← Measure.map_map ha hm, Real.map_volume_mul_left hd.ne',
      abs_of_pos (inv_pos.mpr hd), Measure.map_smul, map_add_left_eq_self]
  change Measure.map f (volume.restrict (Set.Ico 0 1)) = _
  rw [← he, ← Measure.restrict_map hf measurableSet_Ico, hmap, Measure.restrict_smul]

/-- Normalize the first draw in a block inside its known Bernoulli interval.
This preserves uniform residual randomness after conditioning on that bit. -/
theorem uniform_interval_residual_map (a b : ℝ) (hab : a < b) :
    Measure.map (fun x : ℝ => (x-a)/(b-a)) (volume.restrict (Set.Ico a b)) =
      ENNReal.ofReal (b-a) • volume.restrict (Set.Ico 0 1) := by
  let d := b-a
  let f : ℝ → ℝ := fun x => a+d*x
  let g : ℝ → ℝ := fun x => (x-a)/d
  let U : Measure ℝ := volume.restrict (Set.Ico 0 1)
  have hd : 0 < d := sub_pos.mpr hab
  have hf : Measurable f := measurable_const.add (measurable_const.mul measurable_id)
  have hg : Measurable g := (measurable_id.sub measurable_const).div_const _
  have hinv : g ∘ f = id := by
    funext x
    dsimp [f,g]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
  have hVol : volume.restrict (Set.Ico a b) = ENNReal.ofReal d • Measure.map f U := by
    rw [uniform_affine_map a b hab, smul_smul, ← ENNReal.ofReal_mul hd.le,
      mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_smul]
  change Measure.map g (volume.restrict (Set.Ico a b)) = ENNReal.ofReal d • U
  rw [hVol, Measure.map_smul, Measure.map_map hg hf, hinv, Measure.map_id]

/-- Under independent tape restrictions, a function of one selected coordinate
has the restricted one-dimensional law multiplied by the masses of the other
coordinate restrictions. -/
theorem tape_restricted_coordinate_map (indices : Finset ℕ) (j : ℕ) (hj : j ∈ indices)
    (win : ℕ → Set ℝ) (hw : ∀ i, MeasurableSet (win i))
    (f : ℝ → ℝ) (hf : Measurable f) :
    let U : Measure ℝ := volume.restrict (Set.Ico 0 1)
    Measure.map (fun ω : ℕ → ℝ => f (ω j))
        (continuousTapeLaw.restrict (Set.pi (↑indices : Set ℕ) win)) =
      (∏ i ∈ indices.erase j, U (win i)) • Measure.map f (U.restrict (win j)) := by
  classical
  dsimp only
  let U : Measure ℝ := volume.restrict (Set.Ico 0 1)
  apply Measure.ext
  intro s hs
  have hF : Measurable (fun ω : ℕ → ℝ => f (ω j)) := hf.comp (measurable_pi_apply j)
  rw [Measure.map_apply hF hs, Measure.restrict_apply (hF hs), Measure.smul_apply,
    Measure.map_apply hf hs, Measure.restrict_apply (hf hs)]
  let W := Function.update win j (f ⁻¹' s ∩ win j)
  have hset : (fun ω => f (ω j)) ⁻¹' s ∩ Set.pi (↑indices : Set ℕ) win =
      Set.pi (↑indices : Set ℕ) W := by
    ext ω
    constructor
    · rintro ⟨hs',hw'⟩ i hi
      by_cases he : i = j
      · subst i
        simpa [W] using (show ω j ∈ f ⁻¹' s ∩ win j from ⟨hs',hw' _ hi⟩)
      · simpa [W,he] using hw' i hi
    · intro h
      have hJ : ω j ∈ f ⁻¹' s ∩ win j := by simpa [W] using h j hj
      refine ⟨hJ.1,fun i hi => ?_⟩
      by_cases he : i = j
      · subst i
        exact hJ.2
      · simpa [W,he] using h i hi
  have hW : ∀ i, MeasurableSet (W i) := by
    intro i
    by_cases he : i = j
    · subst i
      simpa [W] using (hf hs).inter (hw j)
    · simpa [W,he] using hw i
  rw [hset,continuousTapeLaw,Measure.infinitePi_pi _ (fun i _ => hW i)]
  change (∏ i ∈ indices, U (W i)) =
    (∏ i ∈ indices.erase j, U (win i)) * U (f ⁻¹' s ∩ win j)
  rw [← Finset.prod_erase_mul _ _ hj]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by
      have he := (Finset.mem_erase.mp hi).1
      simp [W,he]
  · simp [W]

/-- If the first success is at j, occupy the corresponding interval of a
geometric draw. The fractional position within that interval is taken from
the first Bernoulli draw after normalizing within its known outcome. -/
theorem encode_reference_gap_law (q : ℝ) (length j : ℕ)
    (hq : 0 < q) (hq' : q < 1) (hLength : 0 < length) (hj : j ≤ length) :
    let k := min (j+1) length
    let p := 1-q
    let win := fun i : ℕ => if i < j then Set.Ico p 1 else Set.Ico 0 p
    let a := if j < length then q^(j+1) else 0
    let b := q^j
    let lower := if j = 0 then 0 else p
    let upper := if j = 0 then p else 1
    Measure.map (fun ω : ℕ → ℝ => a+(b-a)*((ω 0-lower)/(upper-lower)))
      (continuousTapeLaw.restrict (Set.pi (↑(Finset.range k) : Set ℕ) win)) =
      volume.restrict (Set.Ico a b) := by
  dsimp only
  let k := min (j+1) length
  let p := 1-q
  let win := fun i : ℕ => if i < j then Set.Ico p 1 else Set.Ico 0 p
  let a := if j < length then q^(j+1) else 0
  let b := q^j
  let lower := if j = 0 then 0 else p
  let upper := if j = 0 then p else 1
  let U : Measure ℝ := volume.restrict (Set.Ico 0 1)
  let f : ℝ → ℝ := fun x => a+(b-a)*x
  let g : ℝ → ℝ := fun x => (x-lower)/(upper-lower)
  have hp : 0 < p := sub_pos.mpr hq'
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hab : a < b := by
    dsimp [a,b]
    split
    · rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hq _) hq'
    · positivity
  have hlu : lower < upper := by
    dsimp [lower,upper]
    split <;> first | exact hp | exact hp1
  have hw i : MeasurableSet (win i) := by
    dsimp [win]
    split <;> exact measurableSet_Ico
  have hsub i : win i ⊆ Set.Ico (0 : ℝ) 1 := by
    dsimp [win]
    split
    · exact Set.Ico_subset_Ico hp.le le_rfl
    · exact Set.Ico_subset_Ico le_rfl hp1.le
  have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (lt_min (by omega) hLength)
  have htrans : win 0 = Set.Ico lower upper := by
    by_cases he : j = 0
    · simp [win,lower,upper,he]
    · simp [win,lower,upper,he,show 0 < j by omega]
  have hf : Measurable f := measurable_const.add (measurable_const.mul measurable_id)
  have hg : Measurable g := (measurable_id.sub measurable_const).div_const _
  have hmass i : U (win i) = if i < j then ENNReal.ofReal q else ENNReal.ofReal p := by
    have hi := hsub i
    dsimp [U]
    rw [Measure.restrict_apply (hw i),Set.inter_eq_left.mpr hi]
    by_cases he : i < j
    · simp only [win,if_pos he,Real.volume_Ico]
      congr 1
      dsimp [p]
      ring
    · simp [win,he,Real.volume_Ico]
  have hprod : (∏ i ∈ Finset.range j, U (win i)) = ENNReal.ofReal (q^j) := by
    calc
      _ = ∏ _ ∈ Finset.range j, ENNReal.ofReal q :=
        Finset.prod_congr rfl fun i hi => by rw [hmass,if_pos (Finset.mem_range.mp hi)]
      _ = _ := by rw [Finset.prod_const,Finset.card_range,ENNReal.ofReal_pow hq.le]
  have hall : (∏ i ∈ Finset.range k, U (win i)) = ENNReal.ofReal (b-a) := by
    by_cases hs : j < length
    · have hk : k = j+1 := min_eq_left (by omega)
      rw [hk,Finset.prod_range_succ,hmass]
      simp only [lt_irrefl, if_false]
      rw [hprod, ← ENNReal.ofReal_mul (pow_nonneg hq.le _)]
      dsimp [a,b,p]
      rw [if_pos hs,pow_succ]
      congr 1
      ring
    · have hk : k = j := by dsimp [k]; omega
      rw [hk]
      dsimp [a,b]
      rw [if_neg hs,sub_zero]
      exact hprod
  have hmass0 : U (win 0) = ENNReal.ofReal (upper-lower) := by
    rw [htrans]
    have hs := hsub 0
    rw [htrans] at hs
    dsimp [U]
    rw [Measure.restrict_apply measurableSet_Ico,Set.inter_eq_left.mpr hs,Real.volume_Ico]
  have hres : Measure.map g (U.restrict (win 0)) = ENNReal.ofReal (upper-lower) • U := by
    rw [htrans]
    have he : U.restrict (Set.Ico lower upper) = volume.restrict (Set.Ico lower upper) := by
      have hs := hsub 0
      rw [htrans] at hs
      dsimp [U]
      rw [Measure.restrict_restrict' measurableSet_Ico,Set.inter_eq_left.mpr hs]
    rw [he]
    exact uniform_interval_residual_map lower upper hlu
  change Measure.map (fun ω : ℕ → ℝ => (f ∘ g) (ω 0))
    (continuousTapeLaw.restrict (Set.pi (↑(Finset.range k) : Set ℕ) win)) = _
  rw [tape_restricted_coordinate_map (Finset.range k) 0 h0 win hw (f ∘ g) (hf.comp hg),
    ← Measure.map_map hf hg, hres, Measure.map_smul, smul_smul, ← hmass0,
    Finset.prod_erase_mul _ _ h0, hall]
  have he := uniform_affine_map a b hab
  change ENNReal.ofReal (b-a) • Measure.map f U = _
  rw [he,smul_smul,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'),
    ENNReal.ofReal_one,one_smul]

theorem referenceGapDraw_cell_law (q : ℝ) (length j : ℕ)
    (hq : 0 < q) (hq' : q < 1) (hl : 0 < length) (hj : j ≤ length) :
    Measure.map (fun ω => referenceGapDraw q ω length)
        (continuousTapeLaw.restrict {ω | referenceGapIndex q ω length = j}) =
      volume.restrict (gapWindow q (length,j)) := by
  have hcell : MeasurableSet {ω | referenceGapIndex q ω length = j} :=
    referenceGapIndex_measurable q length (measurableSet_singleton j)
  have hae : (fun ω => referenceGapDraw q ω length) =ᵐ[
      continuousTapeLaw.restrict {ω | referenceGapIndex q ω length = j}]
      (fun ω : ℕ → ℝ => encodeOnGap q length j (ω 0)) := by
    filter_upwards [ae_restrict_mem hcell] with ω hω
    change referenceGapIndex q ω length = j at hω
    simp only [referenceGapDraw,hω]
  rw [Measure.map_congr hae, gapIndex_cell_restrict_eq q length j hj]
  by_cases hjl : j < length <;>
    simpa only [encodeOnGap, refGapCylinder, gapWindow, hjl, ↓reduceIte] using
      encode_reference_gap_law q length j hq hq' hl hj
end AdaptiveRefresh.Main.RAMImplementation.GapCellProof
open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
theorem solution (q : ℝ) (length j : ℕ) (hq : 0 < q) (hu : q < 1) (hl : 0 < length) (hj : j ≤ length) :
    Measure.map (fun ω => referenceGapDraw q ω length)
        (continuousTapeLaw.restrict {ω | referenceGapIndex q ω length = j}) =
      volume.restrict (if j < length then Set.Ico (q^(j+1)) (q^j) else Set.Ico 0 (q^j)) := by
  exact GapCellProof.referenceGapDraw_cell_law q length j hq hu hl hj
