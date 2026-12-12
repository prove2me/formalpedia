-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_corollary_B_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:36:42.506703+00:00
-- url     : https://prove2.me/submissions/955fb9ff-f70d-4d91-8d6a-5c0b19e0c622
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_fe.hex_ff.Thm_ExPostPrivacy_whitehouse_lemma_B_3
import Theorems.hex_dc.hex_dd.Thm_ExPostPrivacy_stopped_mark_substitution
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem field_mono {Ω : Type} {d : ℕ} (X : ℝ≥0 → Ω → Vec d)
    {s t : ℝ≥0} (hst : s ≤ t) : bridgeField X s ≤ bridgeField X t := by
  let f : (Set.Iic t → Vec d) → (Set.Iic s → Vec d) :=
    fun y u => y ⟨u.val, u.property.trans hst⟩
  have hm : Measurable f := measurable_pi_lambda _ (fun u => measurable_pi_apply _)
  exact MeasurableSpace.comap_le_comap_of_eq_comp f hm rfl

private theorem truncate_stop {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {X : ℝ≥0 → Ω → Vec d}
    {τ : Ω → ℝ≥0} (ht : bridgeStop X τ) (t : ℝ≥0) :
    bridgeStop X (fun w => min (τ w) t) := by
  refine ⟨ht.1.min measurable_const, fun w => (min_le_left _ _).trans (ht.2.1 w),
    MeasurableSet.univ, ?_⟩
  intro u hu
  by_cases h : t ≤ u
  · simp [h]
  · simpa only [min_le_iff, h, or_false] using ht.2.2.2 u hu

private theorem truncate_event {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {X : ℝ≥0 → Ω → Vec d}
    {τ : Ω → ℝ≥0} (ht : bridgeStop X τ) {E : Set Ω} (hE : stoppedEvent X τ E) (t : ℝ≥0) :
    stoppedEvent X (fun w => min (τ w) t) (E ∩ {w | τ w ≤ t}) := by
  refine ⟨hE.1.inter (measurableSet_le ht.1 measurable_const), ?_⟩
  intro u hu
  by_cases h : t ≤ u
  · have he : MeasurableSet[bridgeField X u] (E ∩ {w | τ w ≤ t}) :=
      field_mono X h _ (hE.2 t (h.trans hu))
    simpa [min_le_iff,h] using he
  · have he : (E ∩ {w | τ w ≤ t}) ∩ {w | min (τ w) t ≤ u} = E ∩ {w | τ w ≤ u} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred, min_le_iff, h, or_false]
      exact ⟨fun v => ⟨v.1.1,v.2⟩, fun v => ⟨⟨v.1,v.2.trans (le_of_not_ge h)⟩,v.2⟩⟩
    rw [he]
    exact hE.2 u hu

private theorem residual_meas {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (X : ℝ≥0 → Ω → Vec d) (hmX : Measurable (Function.uncurry X))
    (τ : Ω → ℝ≥0) (hmτ : Measurable τ) (b : Vec d) : Measurable (residualArc X τ b) := by
  have hx (f : Ω → ℝ≥0) (hf : Measurable f) : Measurable (fun w => X (f w) w) :=
    hmX.comp (hf.prodMk measurable_id)
  apply measurable_pi_lambda
  intro u
  have h1 := hx τ hmτ
  have h2 := hx (fun w => τ w + (1-τ w)*u.val) (by fun_prop)
  simp only [residualArc, interpolate, tailArc]
  fun_prop

theorem solution {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ)
    (τ : Ω → ℝ≥0) (ht : bridgeStop (pinned 1 A b B) τ) :
    let X := pinned 1 A b B
    ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set (UnitArc d), MeasurableSet S →
      μ (E ∩ (tailArc X τ ⁻¹' S)) =
        ∫⁻ w in E, μ ((restartArc B (τ w) (X (τ w) w) b) ⁻¹' S) ∂μ := by
  intro X
  let R := residualArc X τ b
  let Z : Ω → UnitArc d := fun w u => pinned 1 (fun _ => 0) 0 B u.val w
  let F : ℝ≥0 × Vec d × UnitArc d → UnitArc d := fun p u =>
    interpolate u.val p.2.1 b + Real.sqrt (1 - (p.1 : ℝ)) • p.2.2 u
  have hi : ∀ t : ℝ≥0, t < 1 → ∀ E : Set Ω, stoppedEvent X τ E →
      ∀ S : Set (UnitArc d), MeasurableSet S →
      μ ((E ∩ {w | τ w ≤ t}) ∩ (R ⁻¹' S)) = μ (E ∩ {w | τ w ≤ t}) * μ.map Z S := by
    intro t hlt E hE S hS
    have h := whitehouse_lemma_B_3 μ B hB A hA b hind _ (truncate_stop ht t)
      (ae_of_all _ (fun w => (min_le_right _ _).trans_lt hlt)) _ (truncate_event ht hE t) S hS
    have he : (E ∩ {w | τ w ≤ t}) ∩ (R ⁻¹' S) =
        (E ∩ {w | τ w ≤ t}) ∩ (residualArc X (fun w => min (τ w) t) b ⁻¹' S) := by
      ext w
      by_cases hw : τ w ≤ t
      · have he' : R w = residualArc X (fun w => min (τ w) t) b w := by
          funext u
          simp only [R, residualArc, tailArc, min_eq_left hw]
        simp [hw, he']
      · simp [hw]
    rw [he]
    exact h
  have hmB := hB.2.1
  have hm (s : ℝ≥0) : Measurable (B s) := hmB.comp (measurable_const.prodMk measurable_id)
  have hmX : Measurable (Function.uncurry X) := by
    change Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2)
    have hm' : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2) := hmB
    unfold X pinned interpolate
    fun_prop
  have hc : ∀ᵐ w ∂μ, Continuous (fun t => X t w) := by
    have ha : ∀ᵐ w ∂μ, ∀ i, Continuous (fun t => B t w i) :=
      ae_all_iff.mpr (fun i => (hB.2.2.1 i).cont)
    filter_upwards [ha] with w hw
    have hv : Continuous (fun t => B t w) := continuous_pi hw
    unfold X pinned interpolate
    fun_prop
  have hr : Measurable R := residual_meas X hmX τ ht.1 b
  have hz : Measurable Z := by
    apply measurable_pi_lambda
    intro u
    simp only [Z, pinned, interpolate]
    fun_prop
  have hf : Measurable F := by
    apply measurable_pi_lambda
    intro u
    simp only [F, interpolate]
    fun_prop
  have h1 : ∀ x z z', F (1,x,z) = F (1,x,z') := by
    intro x z z'
    funext u
    simp [F]
  have he : tailArc X τ = fun w => F (τ w,X (τ w) w,R w) := by
    funext w u
    rcases (ht.2.1 w).eq_or_lt with hw | hw
    · have hx : X 1 w = b := by simp [X, pinned, interpolate]
      simp [F, tailArc, hw, hx, interpolate, ← add_smul]
    · have hn : Real.sqrt (1 - (τ w : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (sub_pos.mpr (show (τ w : ℝ) < 1 from hw))).ne'
      simp only [R, F, residualArc]
      rw [smul_inv_smul₀ hn]
      abel
  rw [he]
  exact stopped_mark_substitution μ hB.1 X hmX hc τ ht R Z hr hz hi F hf h1
