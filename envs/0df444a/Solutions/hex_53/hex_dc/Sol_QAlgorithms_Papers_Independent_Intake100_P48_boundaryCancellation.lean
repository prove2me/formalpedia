-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P48.boundaryCancellation
-- status  : ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-12-02T14:26:30.832214+00:00
-- url     : https://prove2.me/submissions/53403654-502e-4b3d-a81e-26b86811e99c

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Definitions.hex_40.hex_47.Def_QAlgorithms_Papers_Independent_Intake100_P48

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ComplexConjugate
open QAlgorithms.Papers.Independent.Intake100.P48


theorem tripartite_lin (f g : Finset (Fin 3) → ℝ) (a c : ℝ) :
    tripartite (fun u => f u + a * g u + c) = tripartite f + a * tripartite g + c := by
  simp only [tripartite]; ring

theorem limit_part (state : ℝ → SpatialState) (alpha gamma : ℝ)
    (hlaw : ∀ u : Finset (Fin 3), u.Nonempty →
      Tendsto (fun t : ℝ =>
        spatialEntropy (state t) (regionUnion (diskWedge t) u) -
          (alpha * boundaryLength (regionUnion (diskWedge t) u) - gamma))
        atTop (𝓝 0))
    (hgeo : ∀ t : ℝ, 0 < t →
      tripartite (fun u => boundaryLength (regionUnion (diskWedge t) u)) = 0) :
    Tendsto (fun t : ℝ => tripartite
      (fun u => spatialEntropy (state t) (regionUnion (diskWedge t) u)))
      atTop (𝓝 (-gamma)) := by
  set e : ℝ → Finset (Fin 3) → ℝ := fun t u =>
    spatialEntropy (state t) (regionUnion (diskWedge t) u) -
          (alpha * boundaryLength (regionUnion (diskWedge t) u) - gamma) with he
  have h1 : Tendsto (fun t => tripartite (e t)) atTop (𝓝 0) := by
    have := (((((hlaw {0} (by simp)).add (hlaw {1} (by simp))).add (hlaw {2} (by simp))).sub
      (hlaw {0,1} (by simp))).sub (hlaw {1,2} (by simp))).sub (hlaw {0,2} (by simp)) |>.add
      (hlaw {0,1,2} (by simp))
    simpa [tripartite, he] using this
  have h2 : ∀ᶠ t in atTop, tripartite (e t) - gamma = tripartite
      (fun u => spatialEntropy (state t) (regionUnion (diskWedge t) u)) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have := hgeo t ht
    simp only [tripartite, he] at this ⊢
    linear_combination (-alpha) * this
  have h3 := h1.sub_const gamma
  simp only [zero_sub] at h3
  exact h3.congr' h2

def bcQ1 (t : ℝ) : Set ℂ := {z | ‖z‖ = t ∧ 0 ≤ z.re ∧ 0 ≤ z.im}
def bcQ2 (t : ℝ) : Set ℂ := {z | ‖z‖ = t ∧ z.re ≤ 0 ∧ 0 ≤ z.im}
def bcQ3 (t : ℝ) : Set ℂ := {z | ‖z‖ = t ∧ z.re ≤ 0 ∧ z.im ≤ 0}
def bcQ4 (t : ℝ) : Set ℂ := {z | ‖z‖ = t ∧ 0 ≤ z.re ∧ z.im ≤ 0}
def bcS1 (t : ℝ) : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ t}
def bcSI (t : ℝ) : Set ℂ := {z | z.re = 0 ∧ 0 ≤ z.im ∧ z.im ≤ t}
def bcSm (t : ℝ) : Set ℂ := {z | z.im = 0 ∧ -t ≤ z.re ∧ z.re ≤ 0}

theorem bc_facts (z : ℂ) : z.re ≤ ‖z‖ ∧ -z.re ≤ ‖z‖ ∧ z.im ≤ ‖z‖ ∧ -z.im ≤ ‖z‖ ∧
    (z.im = 0 → ‖z‖ = |z.re|) ∧ (z.re = 0 → ‖z‖ = |z.im|) := by
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_im_le_norm z
  refine ⟨(le_abs_self _).trans h1, (neg_le_abs _).trans h1, (le_abs_self _).trans h2,
    (neg_le_abs _).trans h2, fun h => ?_, fun h => ?_⟩
  · have := Complex.norm_le_abs_re_add_abs_im z; rw [h, abs_zero, add_zero] at this; linarith
  · have := Complex.norm_le_abs_re_add_abs_im z; rw [h, abs_zero, zero_add] at this; linarith

theorem bc_Q1_eq (t : ℝ) (ht : 0 < t) : bcQ1 t = circleMap 0 t '' Icc 0 (Real.pi / 2) := by
  ext z
  simp only [bcQ1, mem_setOf_eq, mem_image, mem_Icc]
  constructor
  · rintro ⟨hn, hr, hi⟩
    refine ⟨Complex.arg z, ⟨Complex.arg_nonneg_iff.2 hi, Complex.arg_le_pi_div_two_iff.2 (Or.inl hr)⟩, ?_⟩
    rw [circleMap_zero, ← hn]; exact Complex.norm_mul_exp_arg_mul_I z
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    refine ⟨by rw [norm_circleMap_zero, abs_of_pos ht], ?_, ?_⟩
    · simp [circleMap_zero, Complex.exp_ofReal_mul_I_re]; positivity
    · simp [circleMap_zero, Complex.exp_ofReal_mul_I_im]; positivity

theorem bc_Q2_eq (t : ℝ) : bcQ2 t = (fun z => Complex.I * z) '' bcQ1 t := by
  ext z; simp only [bcQ1, bcQ2, mem_setOf_eq, mem_image]
  constructor
  · rintro ⟨hn, hr, hi⟩
    exact ⟨-Complex.I * z, ⟨by simp [hn], by simp; exact hi, by simp; linarith⟩, by
      rw [← mul_assoc]; simp⟩
  · rintro ⟨w, ⟨hn, hr, hi⟩, rfl⟩
    exact ⟨by simp [hn], by simp; exact hi, by simp; exact hr⟩

theorem bc_Q3_eq (t : ℝ) : bcQ3 t = (fun z => -z) '' bcQ1 t := by
  ext z; simp only [bcQ1, bcQ3, mem_setOf_eq, mem_image]
  constructor
  · rintro ⟨hn, hr, hi⟩
    exact ⟨-z, ⟨by simp [hn], by simp; exact hr, by simp; exact hi⟩, by simp⟩
  · rintro ⟨w, ⟨hn, hr, hi⟩, rfl⟩
    exact ⟨by simp [hn], by simp; exact hr, by simp; exact hi⟩

theorem bc_Q4_eq (t : ℝ) : bcQ4 t = (fun z => -Complex.I * z) '' bcQ1 t := by
  ext z; simp only [bcQ1, bcQ4, mem_setOf_eq, mem_image]
  constructor
  · rintro ⟨hn, hr, hi⟩
    exact ⟨Complex.I * z, ⟨by simp [hn], by simp; linarith, by simp; exact hr⟩, by
      rw [← mul_assoc]; simp⟩
  · rintro ⟨w, ⟨hn, hr, hi⟩, rfl⟩
    exact ⟨by simp [hn], by simp; exact hi, by simp; exact hr⟩

theorem bc_S1_eq (t : ℝ) : bcS1 t = (fun s : ℝ => (s : ℂ)) '' Icc 0 t := by
  ext z; simp only [bcS1, mem_setOf_eq, mem_image, mem_Icc]
  constructor
  · rintro ⟨hi, hr, hrt⟩; exact ⟨z.re, ⟨hr, hrt⟩, Complex.ext (by simp) (by simp [hi])⟩
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; simp [h0, h1]

theorem bc_Sm_eq (t : ℝ) : bcSm t = (fun s : ℝ => (s : ℂ)) '' Icc (-t) 0 := by
  ext z; simp only [bcSm, mem_setOf_eq, mem_image, mem_Icc]
  constructor
  · rintro ⟨hi, hr, hrt⟩; exact ⟨z.re, ⟨hr, hrt⟩, Complex.ext (by simp) (by simp [hi])⟩
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; simp [h0, h1]

theorem bc_SI_eq (t : ℝ) : bcSI t = (fun s : ℝ => (s : ℂ) * Complex.I) '' Icc 0 t := by
  ext z; simp only [bcSI, mem_setOf_eq, mem_image, mem_Icc]
  constructor
  · rintro ⟨hr, hi, hit⟩; exact ⟨z.im, ⟨hi, hit⟩, Complex.ext (by simp [hr]) (by simp)⟩
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; simp [h0, h1]


theorem bc_lip_fin {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → ℂ} {K : NNReal} (hf : LipschitzWith K f) (s : Set X)
    (hs : Measure.hausdorffMeasure (1:ℝ) s < ⊤) : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (f '' s) < ⊤ := by
  refine lt_of_le_of_lt (hf.hausdorffMeasure_image_le zero_le_one s) ?_
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hs

theorem bc_Icc_fin (a b : ℝ) : Measure.hausdorffMeasure (1:ℝ) (Icc a b) < ⊤ := by
  rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]; exact ENNReal.ofReal_lt_top

theorem bc_lip_rot (c : ℂ) (hc : ‖c‖ = 1) : LipschitzWith 1 (fun z : ℂ => c * z) :=
  LipschitzWith.of_dist_le_mul fun x y => by simp [dist_eq_norm, ← mul_sub, hc]

theorem bc_lip_I : LipschitzWith 1 (fun s : ℝ => (s : ℂ) * Complex.I) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_I, mul_one, NNReal.coe_one, one_mul]
    rw [← Complex.ofReal_sub, Complex.norm_real]

theorem bc_Q1_fin (t : ℝ) (ht : 0 < t) : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ1 t) < ⊤ := by
  rw [bc_Q1_eq t ht]; exact bc_lip_fin (lipschitzWith_circleMap 0 t) _ (bc_Icc_fin _ _)
theorem bc_Q2_fin (t : ℝ) (ht : 0 < t) : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ2 t) < ⊤ := by
  rw [bc_Q2_eq]; exact bc_lip_fin (bc_lip_rot _ (by simp)) _ (bc_Q1_fin t ht)
theorem bc_Q3_fin (t : ℝ) (ht : 0 < t) : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ3 t) < ⊤ := by
  rw [bc_Q3_eq]
  have : (fun z : ℂ => -z) = (fun z => (-1 : ℂ) * z) := by funext z; ring
  rw [this]; exact bc_lip_fin (bc_lip_rot _ (by simp)) _ (bc_Q1_fin t ht)
theorem bc_Q4_fin (t : ℝ) (ht : 0 < t) : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ4 t) < ⊤ := by
  rw [bc_Q4_eq]; exact bc_lip_fin (bc_lip_rot _ (by simp)) _ (bc_Q1_fin t ht)
theorem bc_S1_fin (t : ℝ) : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcS1 t) < ⊤ := by
  rw [bc_S1_eq]; exact bc_lip_fin Complex.isometry_ofReal.lipschitz _ (bc_Icc_fin _ _)
theorem bc_Sm_fin (t : ℝ) : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSm t) < ⊤ := by
  rw [bc_Sm_eq]; exact bc_lip_fin Complex.isometry_ofReal.lipschitz _ (bc_Icc_fin _ _)
theorem bc_SI_fin (t : ℝ) : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSI t) < ⊤ := by
  rw [bc_SI_eq]; exact bc_lip_fin bc_lip_I _ (bc_Icc_fin _ _)

theorem bc_Q1_conn (t : ℝ) (ht : 0 < t) : IsConnected (bcQ1 t) := by
  rw [bc_Q1_eq t ht]
  exact (isConnected_Icc (by positivity)).image _ (continuous_circleMap 0 t).continuousOn
theorem bc_Q2_conn (t : ℝ) (ht : 0 < t) : IsConnected (bcQ2 t) := by
  rw [bc_Q2_eq]; exact (bc_Q1_conn t ht).image _ (by fun_prop)
theorem bc_Q3_conn (t : ℝ) (ht : 0 < t) : IsConnected (bcQ3 t) := by
  rw [bc_Q3_eq]; exact (bc_Q1_conn t ht).image _ (by fun_prop)
theorem bc_Q4_conn (t : ℝ) (ht : 0 < t) : IsConnected (bcQ4 t) := by
  rw [bc_Q4_eq]; exact (bc_Q1_conn t ht).image _ (by fun_prop)
theorem bc_S1_conn (t : ℝ) (ht : 0 < t) : IsConnected (bcS1 t) := by
  rw [bc_S1_eq]; exact (isConnected_Icc ht.le).image _ (by fun_prop)
theorem bc_Sm_conn (t : ℝ) (ht : 0 < t) : IsConnected (bcSm t) := by
  rw [bc_Sm_eq]; exact (isConnected_Icc (by linarith)).image _ (by fun_prop)
theorem bc_SI_conn (t : ℝ) (ht : 0 < t) : IsConnected (bcSI t) := by
  rw [bc_SI_eq]; exact (isConnected_Icc ht.le).image _ (by fun_prop)

theorem bc_meas (s : Set ℂ) (h : IsConnected s ∧ IsCompact s) : MeasurableSet s :=
  h.2.isClosed.measurableSet

theorem bc_Q1_cpt (t : ℝ) (ht : 0 < t) : IsCompact (bcQ1 t) := by
  rw [bc_Q1_eq t ht]; exact isCompact_Icc.image (continuous_circleMap 0 t)
theorem bc_Q2_cpt (t : ℝ) (ht : 0 < t) : IsCompact (bcQ2 t) := by
  rw [bc_Q2_eq]; exact (bc_Q1_cpt t ht).image (by fun_prop)
theorem bc_Q3_cpt (t : ℝ) (ht : 0 < t) : IsCompact (bcQ3 t) := by
  rw [bc_Q3_eq]; exact (bc_Q1_cpt t ht).image (by fun_prop)
theorem bc_Q4_cpt (t : ℝ) (ht : 0 < t) : IsCompact (bcQ4 t) := by
  rw [bc_Q4_eq]; exact (bc_Q1_cpt t ht).image (by fun_prop)
theorem bc_S1_cpt (t : ℝ) : IsCompact (bcS1 t) := by
  rw [bc_S1_eq]; exact isCompact_Icc.image (by fun_prop)
theorem bc_Sm_cpt (t : ℝ) : IsCompact (bcSm t) := by
  rw [bc_Sm_eq]; exact isCompact_Icc.image (by fun_prop)
theorem bc_SI_cpt (t : ℝ) : IsCompact (bcSI t) := by
  rw [bc_SI_eq]; exact isCompact_Icc.image (by fun_prop)

def bcF (t : ℝ) : Set ℂ :=
  {z | (z.re = 0 ∨ z.re = t ∨ z.re = -t) ∧ (z.im = 0 ∨ z.im = t ∨ z.im = -t)}

theorem bc_F_null (t : ℝ) : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcF t) = 0 := by
  have hfin : (bcF t).Finite := by
    have : bcF t ⊆ (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) ''
        (({0, t, -t} : Set ℝ) ×ˢ ({0, t, -t} : Set ℝ)) := by
      rintro z ⟨h1, h2⟩
      exact ⟨(z.re, z.im), ⟨by simpa using h1, by simpa using h2⟩, by simp⟩
    exact Set.Finite.subset (((Set.toFinite _).prod (Set.toFinite _)).image _) this
  have h := hfin.dimH_zero
  have : dimH (bcF t) < ((1 : NNReal) : ENNReal) := by rw [h]; simp
  simpa using hausdorffMeasure_of_dimH_lt this

theorem bc_inF (t : ℝ) (ht : 0 < t) (z : ℂ)
    (h : (z.re = 0 ∧ z.im = 0) ∨ (z.im = 0 ∧ ‖z‖ = t) ∨ (z.re = 0 ∧ ‖z‖ = t)) : z ∈ bcF t := by
  obtain ⟨-, -, -, -, f5, f6⟩ := (bc_facts z)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, Or.inl h2⟩
  · rw [f5 h1] at h2
    rcases abs_eq ht.le |>.1 h2 with h | h
    · exact ⟨Or.inr (Or.inl h), Or.inl h1⟩
    · exact ⟨Or.inr (Or.inr h), Or.inl h1⟩
  · rw [f6 h1] at h2
    rcases abs_eq ht.le |>.1 h2 with h | h
    · exact ⟨Or.inl h1, Or.inr (Or.inl h)⟩
    · exact ⟨Or.inl h1, Or.inr (Or.inr h)⟩

theorem bc_union_add (t : ℝ) (A P : Set ℂ) (hP : MeasurableSet P) (h : A ∩ P ⊆ bcF t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (A ∪ P) = (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) A + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) P := by
  have h1 := measure_union_add_inter₀ (μ := (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ)) A hP.nullMeasurableSet
  rw [measure_mono_null h (bc_F_null t), add_zero] at h1
  exact h1

theorem bc_frontier (t : ℝ) (ht : 0 < t) (H : Set ℂ) (hH : IsClosed H) (z : ℂ) :
    z ∈ frontier (closedBall (0:ℂ) t ∩ H) ↔
      (‖z‖ ≤ t ∧ z ∈ H) ∧ ¬ (‖z‖ < t ∧ z ∈ interior H) := by
  rw [(isClosed_closedBall.inter hH).frontier_eq, interior_inter, interior_closedBall _ ht.ne']
  simp [mem_closedBall, mem_ball, dist_zero_right]

theorem bc_reg0 (t : ℝ) : regionUnion (diskWedge t) {0} =
    closedBall (0:ℂ) t ∩ (Ici 0 ×ℂ Ici 0) := by
  ext z; simp [regionUnion, diskWedge, Complex.mem_reProdIm]; tauto

theorem bc_reg1 (t : ℝ) : regionUnion (diskWedge t) {1} =
    closedBall (0:ℂ) t ∩ (Iic 0 ×ℂ Ici 0) := by
  ext z; simp [regionUnion, diskWedge, Complex.mem_reProdIm]; tauto

theorem bc_reg2 (t : ℝ) : regionUnion (diskWedge t) {2} =
    closedBall (0:ℂ) t ∩ (univ ×ℂ Iic 0) := by
  ext z; simp [regionUnion, diskWedge, Complex.mem_reProdIm]

theorem bc_reg01 (t : ℝ) : regionUnion (diskWedge t) {0, 1} =
    closedBall (0:ℂ) t ∩ (univ ×ℂ Ici 0) := by
  ext z; simp [regionUnion, diskWedge, Complex.mem_reProdIm]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rcases le_total 0 z.re with h | h
    · exact Or.inl ⟨h1, h2, h⟩
    · exact Or.inr ⟨h1, h2, h⟩

theorem bc_reg12 (t : ℝ) : regionUnion (diskWedge t) {1, 2} =
    closedBall (0:ℂ) t ∩ (Ioi 0 ×ℂ Ioi 0)ᶜ := by
  ext z; simp [regionUnion, diskWedge, Complex.mem_reProdIm]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) <;> refine ⟨h1, fun h => ?_⟩ <;> linarith
  · rintro ⟨h1, h2⟩
    by_cases h : 0 < z.re
    · exact Or.inr ⟨h1, by have := h2 h; linarith⟩
    · rcases le_total 0 z.im with h' | h'
      · exact Or.inl ⟨h1, h', by linarith⟩
      · exact Or.inr ⟨h1, h'⟩

theorem bc_reg02 (t : ℝ) : regionUnion (diskWedge t) {0, 2} =
    closedBall (0:ℂ) t ∩ (Iio 0 ×ℂ Ioi 0)ᶜ := by
  ext z; simp [regionUnion, diskWedge, Complex.mem_reProdIm]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) <;> refine ⟨h1, fun h => ?_⟩ <;> linarith
  · rintro ⟨h1, h2⟩
    by_cases h : z.re < 0
    · exact Or.inr ⟨h1, by have := h2 h; linarith⟩
    · rcases le_total 0 z.im with h' | h'
      · exact Or.inl ⟨h1, h', by linarith⟩
      · exact Or.inr ⟨h1, h'⟩

theorem bc_reg012 (t : ℝ) : regionUnion (diskWedge t) {0, 1, 2} =
    closedBall (0:ℂ) t ∩ univ := by
  ext z; simp [regionUnion, diskWedge]
  refine ⟨fun h => by rcases h with h | h | h <;> exact h.1, fun h1 => ?_⟩
  rcases le_total 0 z.im with h' | h'
  · rcases le_total 0 z.re with h | h
    · exact Or.inl ⟨h1, h', h⟩
    · exact Or.inr (Or.inl ⟨h1, h', h⟩)
  · exact Or.inr (Or.inr ⟨h1, h'⟩)



theorem bc_fr0 (t : ℝ) (ht : 0 < t) :
    frontier (regionUnion (diskWedge t) {0}) = bcQ1 t ∪ bcS1 t ∪ bcSI t := by
  ext z
  rw [bc_reg0, bc_frontier t ht _ ((isClosed_Ici).reProdIm isClosed_Ici), Complex.interior_reProdIm]
  simp only [interior_Ici, Complex.mem_reProdIm, mem_Ici, mem_Ioi, mem_union, bcQ1, bcS1, bcSI,
    mem_setOf_eq]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bc_facts z
  constructor
  · rintro ⟨⟨hn, hr, hi⟩, hni⟩
    by_cases h : ‖z‖ < t
    · have : ¬ (0 < z.re ∧ 0 < z.im) := fun h' => hni ⟨h, h'⟩
      rcases lt_or_eq_of_le hr with hr' | hr'
      · have hi' : z.im = 0 := by
          by_contra hc; exact this ⟨hr', lt_of_le_of_ne hi (Ne.symm hc)⟩
        exact Or.inl (Or.inr ⟨hi', hr, by linarith⟩)
      · exact Or.inr ⟨hr'.symm, hi, by linarith⟩
    · exact Or.inl (Or.inl ⟨le_antisymm hn (not_lt.1 h), hr, hi⟩)
  · rintro ((⟨hn, hr, hi⟩ | ⟨hi, hr, hrt⟩) | ⟨hr, hi, hit⟩)
    · exact ⟨⟨hn.le, hr, hi⟩, fun h => by linarith [h.1]⟩
    · refine ⟨⟨by rw [f5 hi, abs_of_nonneg hr]; exact hrt, hr, hi.ge⟩, fun h => by linarith [h.2.2]⟩
    · refine ⟨⟨by rw [f6 hr, abs_of_nonneg hi]; exact hit, hr.ge, hi⟩, fun h => by linarith [h.2.1]⟩

theorem bc_fr1 (t : ℝ) (ht : 0 < t) :
    frontier (regionUnion (diskWedge t) {1}) = bcQ2 t ∪ bcSm t ∪ bcSI t := by
  ext z
  rw [bc_reg1, bc_frontier t ht _ ((isClosed_Iic).reProdIm isClosed_Ici), Complex.interior_reProdIm]
  simp only [interior_Ici, interior_Iic, Complex.mem_reProdIm, mem_Ici, mem_Iic, mem_Ioi, mem_Iio,
    mem_union, bcQ2, bcSm, bcSI, mem_setOf_eq]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bc_facts z
  constructor
  · rintro ⟨⟨hn, hr, hi⟩, hni⟩
    by_cases h : ‖z‖ < t
    · have : ¬ (z.re < 0 ∧ 0 < z.im) := fun h' => hni ⟨h, h'⟩
      rcases lt_or_eq_of_le hr with hr' | hr'
      · have hi' : z.im = 0 := by
          by_contra hc; exact this ⟨hr', lt_of_le_of_ne hi (Ne.symm hc)⟩
        exact Or.inl (Or.inr ⟨hi', by linarith, hr⟩)
      · exact Or.inr ⟨hr', hi, by linarith⟩
    · exact Or.inl (Or.inl ⟨le_antisymm hn (not_lt.1 h), hr, hi⟩)
  · rintro ((⟨hn, hr, hi⟩ | ⟨hi, hr, hrt⟩) | ⟨hr, hi, hit⟩)
    · exact ⟨⟨hn.le, hr, hi⟩, fun h => by linarith [h.1]⟩
    · refine ⟨⟨by rw [f5 hi, abs_of_nonpos hrt]; linarith, hrt, hi.ge⟩, fun h => by linarith [h.2.2]⟩
    · refine ⟨⟨by rw [f6 hr, abs_of_nonneg hi]; exact hit, hr.le, hi⟩, fun h => by linarith [h.2.1]⟩

theorem bc_fr2 (t : ℝ) (ht : 0 < t) :
    frontier (regionUnion (diskWedge t) {2}) = bcQ3 t ∪ bcQ4 t ∪ bcS1 t ∪ bcSm t := by
  ext z
  rw [bc_reg2, bc_frontier t ht _ (isClosed_univ.reProdIm isClosed_Iic), Complex.interior_reProdIm]
  simp only [interior_univ, interior_Iic, Complex.mem_reProdIm, mem_univ, mem_Iic, mem_Iio,
    mem_union, bcQ3, bcQ4, bcS1, bcSm, mem_setOf_eq, true_and]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bc_facts z
  constructor
  · rintro ⟨⟨hn, hi⟩, hni⟩
    by_cases h : ‖z‖ < t
    · have hi' : z.im = 0 := by
        by_contra hc; exact hni ⟨h, lt_of_le_of_ne hi hc⟩
      rcases le_total 0 z.re with hr | hr
      · exact Or.inl (Or.inr ⟨hi', hr, by linarith⟩)
      · exact Or.inr ⟨hi', by linarith, hr⟩
    · have hn' := le_antisymm hn (not_lt.1 h)
      rcases le_total 0 z.re with hr | hr
      · exact Or.inl (Or.inl (Or.inr ⟨hn', hr, hi⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hn', hr, hi⟩))
  · rintro (((⟨hn, hr, hi⟩ | ⟨hn, hr, hi⟩) | ⟨hi, hr, hrt⟩) | ⟨hi, hr, hrt⟩)
    · exact ⟨⟨hn.le, hi⟩, fun h => by linarith [h.1]⟩
    · exact ⟨⟨hn.le, hi⟩, fun h => by linarith [h.1]⟩
    · refine ⟨⟨by rw [f5 hi, abs_of_nonneg hr]; exact hrt, hi.le⟩, fun h => by linarith [h.2]⟩
    · refine ⟨⟨by rw [f5 hi, abs_of_nonpos hrt]; linarith, hi.le⟩, fun h => by linarith [h.2]⟩

theorem bc_fr01 (t : ℝ) (ht : 0 < t) :
    frontier (regionUnion (diskWedge t) {0, 1}) = bcQ1 t ∪ bcQ2 t ∪ bcS1 t ∪ bcSm t := by
  ext z
  rw [bc_reg01, bc_frontier t ht _ (isClosed_univ.reProdIm isClosed_Ici), Complex.interior_reProdIm]
  simp only [interior_univ, interior_Ici, Complex.mem_reProdIm, mem_univ, mem_Ici, mem_Ioi,
    mem_union, bcQ1, bcQ2, bcS1, bcSm, mem_setOf_eq, true_and]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bc_facts z
  constructor
  · rintro ⟨⟨hn, hi⟩, hni⟩
    by_cases h : ‖z‖ < t
    · have hi' : z.im = 0 := by
        by_contra hc; exact hni ⟨h, lt_of_le_of_ne hi (Ne.symm hc)⟩
      rcases le_total 0 z.re with hr | hr
      · exact Or.inl (Or.inr ⟨hi', hr, by linarith⟩)
      · exact Or.inr ⟨hi', by linarith, hr⟩
    · have hn' := le_antisymm hn (not_lt.1 h)
      rcases le_total 0 z.re with hr | hr
      · exact Or.inl (Or.inl (Or.inl ⟨hn', hr, hi⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hn', hr, hi⟩))
  · rintro (((⟨hn, hr, hi⟩ | ⟨hn, hr, hi⟩) | ⟨hi, hr, hrt⟩) | ⟨hi, hr, hrt⟩)
    · exact ⟨⟨hn.le, hi⟩, fun h => by linarith [h.1]⟩
    · exact ⟨⟨hn.le, hi⟩, fun h => by linarith [h.1]⟩
    · refine ⟨⟨by rw [f5 hi, abs_of_nonneg hr]; exact hrt, hi.ge⟩, fun h => by linarith [h.2]⟩
    · refine ⟨⟨by rw [f5 hi, abs_of_nonpos hrt]; linarith, hi.ge⟩, fun h => by linarith [h.2]⟩

theorem bc_fr12 (t : ℝ) (ht : 0 < t) :
    frontier (regionUnion (diskWedge t) {1, 2}) =
      bcQ2 t ∪ bcQ3 t ∪ bcQ4 t ∪ bcS1 t ∪ bcSI t := by
  ext z
  rw [bc_reg12, bc_frontier t ht _ ((isOpen_Ioi.reProdIm isOpen_Ioi).isClosed_compl),
    interior_compl, Complex.closure_reProdIm]
  simp only [closure_Ioi, Complex.mem_reProdIm, mem_Ioi, mem_Ici, mem_compl_iff,
    mem_union, bcQ2, bcQ3, bcQ4, bcS1, bcSI, mem_setOf_eq, not_and, not_lt]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bc_facts z
  constructor
  · rintro ⟨⟨hn, hH⟩, hni⟩
    by_cases h : ‖z‖ < t
    · have hh := hni h
      have hr : 0 ≤ z.re := by by_contra c; exact hh (fun h' => absurd h' c)
      have hi : 0 ≤ z.im := by by_contra c; exact hh (fun _ => c)
      rcases lt_or_eq_of_le hr with hr' | hr'
      · have := hH hr'
        exact Or.inl (Or.inr ⟨le_antisymm this hi, hr, by linarith⟩)
      · exact Or.inr ⟨hr'.symm, hi, by linarith⟩
    · have hn' := le_antisymm hn (not_lt.1 h)
      rcases le_or_gt z.re 0 with hr | hr
      · rcases le_total 0 z.im with hi | hi
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hn', hr, hi⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hn', hr, hi⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hn', hr.le, hH hr⟩))
  · rintro ((((⟨hn, hr, hi⟩ | ⟨hn, hr, hi⟩) | ⟨hn, hr, hi⟩) | ⟨hi, hr, hrt⟩) | ⟨hr, hi, hit⟩)
    · exact ⟨⟨hn.le, fun h => by linarith⟩, fun h => by linarith⟩
    · exact ⟨⟨hn.le, fun h => by linarith⟩, fun h => by linarith⟩
    · exact ⟨⟨hn.le, fun _ => hi⟩, fun h => by linarith⟩
    · exact ⟨⟨by rw [f5 hi, abs_of_nonneg hr]; exact hrt, fun _ => hi.le⟩, fun _ k => k hr hi.ge⟩
    · exact ⟨⟨by rw [f6 hr, abs_of_nonneg hi]; exact hit, fun h => by linarith⟩, fun _ k => k hr.ge hi⟩

theorem bc_fr02 (t : ℝ) (ht : 0 < t) :
    frontier (regionUnion (diskWedge t) {0, 2}) =
      bcQ1 t ∪ bcQ3 t ∪ bcQ4 t ∪ bcSm t ∪ bcSI t := by
  ext z
  rw [bc_reg02, bc_frontier t ht _ ((isOpen_Iio.reProdIm isOpen_Ioi).isClosed_compl),
    interior_compl, Complex.closure_reProdIm]
  simp only [closure_Ioi, closure_Iio, Complex.mem_reProdIm, mem_Ioi, mem_Iio, mem_Ici, mem_Iic,
    mem_compl_iff, mem_union, bcQ1, bcQ3, bcQ4, bcSm, bcSI, mem_setOf_eq, not_and, not_lt]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bc_facts z
  constructor
  · rintro ⟨⟨hn, hH⟩, hni⟩
    by_cases h : ‖z‖ < t
    · have hh := hni h
      have hr : z.re ≤ 0 := by by_contra c; exact hh (fun h' => absurd h' c)
      have hi : 0 ≤ z.im := by by_contra c; exact hh (fun _ => c)
      rcases lt_or_eq_of_le hr with hr' | hr'
      · have := hH hr'
        exact Or.inl (Or.inr ⟨le_antisymm this hi, by linarith, hr⟩)
      · exact Or.inr ⟨hr', hi, by linarith⟩
    · have hn' := le_antisymm hn (not_lt.1 h)
      rcases le_or_gt 0 z.re with hr | hr
      · rcases le_total 0 z.im with hi | hi
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hn', hr, hi⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hn', hr, hi⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hn', hr.le, hH hr⟩)))
  · rintro ((((⟨hn, hr, hi⟩ | ⟨hn, hr, hi⟩) | ⟨hn, hr, hi⟩) | ⟨hi, hr, hrt⟩) | ⟨hr, hi, hit⟩)
    · exact ⟨⟨hn.le, fun h => by linarith⟩, fun h => by linarith⟩
    · exact ⟨⟨hn.le, fun _ => hi⟩, fun h => by linarith⟩
    · exact ⟨⟨hn.le, fun _ => hi⟩, fun h => by linarith⟩
    · exact ⟨⟨by rw [f5 hi, abs_of_nonpos hrt]; linarith, fun _ => hi.le⟩, fun _ k => k hrt hi.ge⟩
    · exact ⟨⟨by rw [f6 hr, abs_of_nonneg hi]; exact hit, fun h => by linarith⟩, fun _ k => k hr.le hi⟩

theorem bc_fr012 (t : ℝ) (ht : 0 < t) :
    frontier (regionUnion (diskWedge t) {0, 1, 2}) = bcQ1 t ∪ bcQ2 t ∪ bcQ3 t ∪ bcQ4 t := by
  ext z
  rw [bc_reg012, bc_frontier t ht _ isClosed_univ, interior_univ]
  simp only [mem_univ, and_true, mem_union, bcQ1, bcQ2, bcQ3, bcQ4, mem_setOf_eq]
  constructor
  · rintro ⟨hn, h⟩
    have hn' := le_antisymm hn (not_lt.1 h)
    rcases le_total 0 z.re with hr | hr <;> rcases le_total 0 z.im with hi | hi
    · exact Or.inl (Or.inl (Or.inl ⟨hn', hr, hi⟩))
    · exact Or.inr ⟨hn', hr, hi⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hn', hr, hi⟩))
    · exact Or.inl (Or.inr ⟨hn', hr, hi⟩)
  · rintro (((⟨hn, -⟩ | ⟨hn, -⟩) | ⟨hn, -⟩) | ⟨hn, -⟩) <;> exact ⟨hn.le, by linarith⟩


theorem bc_p_Q1_Q2 (t : ℝ) (ht : 0 < t) : bcQ1 t ∩ bcQ2 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ1, bcQ2, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q1_Q3 (t : ℝ) (ht : 0 < t) : bcQ1 t ∩ bcQ3 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ1, bcQ3, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q1_Q4 (t : ℝ) (ht : 0 < t) : bcQ1 t ∩ bcQ4 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ1, bcQ4, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q1_S1 (t : ℝ) (ht : 0 < t) : bcQ1 t ∩ bcS1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ1, bcS1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q1_SI (t : ℝ) (ht : 0 < t) : bcQ1 t ∩ bcSI t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ1, bcSI, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q1_Sm (t : ℝ) (ht : 0 < t) : bcQ1 t ∩ bcSm t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ1, bcSm, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q2_Q1 (t : ℝ) (ht : 0 < t) : bcQ2 t ∩ bcQ1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ2, bcQ1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q2_Q3 (t : ℝ) (ht : 0 < t) : bcQ2 t ∩ bcQ3 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ2, bcQ3, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q2_Q4 (t : ℝ) (ht : 0 < t) : bcQ2 t ∩ bcQ4 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ2, bcQ4, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q2_S1 (t : ℝ) (ht : 0 < t) : bcQ2 t ∩ bcS1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ2, bcS1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q2_SI (t : ℝ) (ht : 0 < t) : bcQ2 t ∩ bcSI t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ2, bcSI, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q2_Sm (t : ℝ) (ht : 0 < t) : bcQ2 t ∩ bcSm t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ2, bcSm, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q3_Q1 (t : ℝ) (ht : 0 < t) : bcQ3 t ∩ bcQ1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ3, bcQ1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q3_Q2 (t : ℝ) (ht : 0 < t) : bcQ3 t ∩ bcQ2 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ3, bcQ2, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q3_Q4 (t : ℝ) (ht : 0 < t) : bcQ3 t ∩ bcQ4 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ3, bcQ4, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q3_S1 (t : ℝ) (ht : 0 < t) : bcQ3 t ∩ bcS1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ3, bcS1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q3_SI (t : ℝ) (ht : 0 < t) : bcQ3 t ∩ bcSI t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ3, bcSI, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q3_Sm (t : ℝ) (ht : 0 < t) : bcQ3 t ∩ bcSm t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ3, bcSm, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q4_Q1 (t : ℝ) (ht : 0 < t) : bcQ4 t ∩ bcQ1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ4, bcQ1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q4_Q2 (t : ℝ) (ht : 0 < t) : bcQ4 t ∩ bcQ2 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ4, bcQ2, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q4_Q3 (t : ℝ) (ht : 0 < t) : bcQ4 t ∩ bcQ3 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ4, bcQ3, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q4_S1 (t : ℝ) (ht : 0 < t) : bcQ4 t ∩ bcS1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ4, bcS1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q4_SI (t : ℝ) (ht : 0 < t) : bcQ4 t ∩ bcSI t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ4, bcSI, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Q4_Sm (t : ℝ) (ht : 0 < t) : bcQ4 t ∩ bcSm t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcQ4, bcSm, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_S1_Q1 (t : ℝ) (ht : 0 < t) : bcS1 t ∩ bcQ1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcS1, bcQ1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_S1_Q2 (t : ℝ) (ht : 0 < t) : bcS1 t ∩ bcQ2 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcS1, bcQ2, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_S1_Q3 (t : ℝ) (ht : 0 < t) : bcS1 t ∩ bcQ3 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcS1, bcQ3, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_S1_Q4 (t : ℝ) (ht : 0 < t) : bcS1 t ∩ bcQ4 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcS1, bcQ4, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_S1_SI (t : ℝ) (ht : 0 < t) : bcS1 t ∩ bcSI t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcS1, bcSI, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_S1_Sm (t : ℝ) (ht : 0 < t) : bcS1 t ∩ bcSm t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcS1, bcSm, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_SI_Q1 (t : ℝ) (ht : 0 < t) : bcSI t ∩ bcQ1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSI, bcQ1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_SI_Q2 (t : ℝ) (ht : 0 < t) : bcSI t ∩ bcQ2 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSI, bcQ2, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_SI_Q3 (t : ℝ) (ht : 0 < t) : bcSI t ∩ bcQ3 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSI, bcQ3, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_SI_Q4 (t : ℝ) (ht : 0 < t) : bcSI t ∩ bcQ4 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSI, bcQ4, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_SI_S1 (t : ℝ) (ht : 0 < t) : bcSI t ∩ bcS1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSI, bcS1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_SI_Sm (t : ℝ) (ht : 0 < t) : bcSI t ∩ bcSm t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSI, bcSm, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Sm_Q1 (t : ℝ) (ht : 0 < t) : bcSm t ∩ bcQ1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSm, bcQ1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Sm_Q2 (t : ℝ) (ht : 0 < t) : bcSm t ∩ bcQ2 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSm, bcQ2, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Sm_Q3 (t : ℝ) (ht : 0 < t) : bcSm t ∩ bcQ3 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSm, bcQ3, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Sm_Q4 (t : ℝ) (ht : 0 < t) : bcSm t ∩ bcQ4 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSm, bcQ4, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Sm_S1 (t : ℝ) (ht : 0 < t) : bcSm t ∩ bcS1 t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSm, bcS1, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_p_Sm_SI (t : ℝ) (ht : 0 < t) : bcSm t ∩ bcSI t ⊆ bcF t := by
  intro z hz
  simp only [mem_inter_iff, bcSm, bcSI, mem_setOf_eq] at hz
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hz
  apply bc_inF t ht
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem bc_ui (t : ℝ) (A B P : Set ℂ) (h1 : A ∩ P ⊆ bcF t) (h2 : B ∩ P ⊆ bcF t) :
    (A ∪ B) ∩ P ⊆ bcF t := by
  rw [union_inter_distrib_right]; exact union_subset h1 h2

theorem bc_w_t_Q1 (t : ℝ) (ht : 0 < t) : (t:ℂ) ∈ bcQ1 t := by
  simp [bcQ1, abs_of_pos ht, ht.le]

theorem bc_w_t_Q4 (t : ℝ) (ht : 0 < t) : (t:ℂ) ∈ bcQ4 t := by
  simp [bcQ4, abs_of_pos ht, ht.le]

theorem bc_w_t_S1 (t : ℝ) (ht : 0 < t) : (t:ℂ) ∈ bcS1 t := by
  simp [bcS1, abs_of_pos ht, ht.le]

theorem bc_w_mt_Q2 (t : ℝ) (ht : 0 < t) : (-(t:ℂ)) ∈ bcQ2 t := by
  simp [bcQ2, abs_of_pos ht, ht.le]

theorem bc_w_mt_Q3 (t : ℝ) (ht : 0 < t) : (-(t:ℂ)) ∈ bcQ3 t := by
  simp [bcQ3, abs_of_pos ht, ht.le]

theorem bc_w_mt_Sm (t : ℝ) (ht : 0 < t) : (-(t:ℂ)) ∈ bcSm t := by
  simp [bcSm, abs_of_pos ht, ht.le]

theorem bc_w_tI_Q1 (t : ℝ) (ht : 0 < t) : ((t:ℂ) * Complex.I) ∈ bcQ1 t := by
  simp [bcQ1, abs_of_pos ht, ht.le]

theorem bc_w_tI_Q2 (t : ℝ) (ht : 0 < t) : ((t:ℂ) * Complex.I) ∈ bcQ2 t := by
  simp [bcQ2, abs_of_pos ht, ht.le]

theorem bc_w_tI_SI (t : ℝ) (ht : 0 < t) : ((t:ℂ) * Complex.I) ∈ bcSI t := by
  simp [bcSI, abs_of_pos ht, ht.le]

theorem bc_w_mtI_Q3 (t : ℝ) (ht : 0 < t) : (-((t:ℂ) * Complex.I)) ∈ bcQ3 t := by
  simp [bcQ3, abs_of_pos ht, ht.le]

theorem bc_w_mtI_Q4 (t : ℝ) (ht : 0 < t) : (-((t:ℂ) * Complex.I)) ∈ bcQ4 t := by
  simp [bcQ4, abs_of_pos ht, ht.le]

theorem bc_w_z_S1 (t : ℝ) (ht : 0 < t) : (0:ℂ) ∈ bcS1 t := by
  simp [bcS1, abs_of_pos ht, ht.le]

theorem bc_w_z_SI (t : ℝ) (ht : 0 < t) : (0:ℂ) ∈ bcSI t := by
  simp [bcSI, abs_of_pos ht, ht.le]

theorem bc_w_z_Sm (t : ℝ) (ht : 0 < t) : (0:ℂ) ∈ bcSm t := by
  simp [bcSm, abs_of_pos ht, ht.le]

theorem bc_mu_0 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {0})) = (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ1 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcS1 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSI t) := by
  rw [bc_fr0 t ht, bc_union_add t _ _ (bc_SI_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_p_Q1_SI t ht) (bc_p_S1_SI t ht)), bc_union_add t _ _ (bc_S1_cpt t).isClosed.measurableSet (bc_p_Q1_S1 t ht)]

theorem bc_conn_0 (t : ℝ) (ht : 0 < t) :
    IsConnected (frontier (regionUnion (diskWedge t) {0})) := by
  rw [bc_fr0 t ht]
  exact (IsConnected.union ⟨_, (mem_union_left _ (bc_w_tI_Q1 t ht)), (bc_w_tI_SI t ht)⟩ (IsConnected.union ⟨_, (bc_w_t_Q1 t ht), (bc_w_t_S1 t ht)⟩ (bc_Q1_conn t ht) (bc_S1_conn t ht)) (bc_SI_conn t ht))

theorem bc_mu_1 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {1})) = (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ2 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSm t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSI t) := by
  rw [bc_fr1 t ht, bc_union_add t _ _ (bc_SI_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_p_Q2_SI t ht) (bc_p_Sm_SI t ht)), bc_union_add t _ _ (bc_Sm_cpt t).isClosed.measurableSet (bc_p_Q2_Sm t ht)]

theorem bc_conn_1 (t : ℝ) (ht : 0 < t) :
    IsConnected (frontier (regionUnion (diskWedge t) {1})) := by
  rw [bc_fr1 t ht]
  exact (IsConnected.union ⟨_, (mem_union_left _ (bc_w_tI_Q2 t ht)), (bc_w_tI_SI t ht)⟩ (IsConnected.union ⟨_, (bc_w_mt_Q2 t ht), (bc_w_mt_Sm t ht)⟩ (bc_Q2_conn t ht) (bc_Sm_conn t ht)) (bc_SI_conn t ht))

theorem bc_mu_2 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {2})) = (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ3 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ4 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcS1 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSm t) := by
  rw [bc_fr2 t ht, bc_union_add t _ _ (bc_Sm_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_ui t _ _ _ (bc_p_Q3_Sm t ht) (bc_p_Q4_Sm t ht)) (bc_p_S1_Sm t ht)), bc_union_add t _ _ (bc_S1_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_p_Q3_S1 t ht) (bc_p_Q4_S1 t ht)), bc_union_add t _ _ (bc_Q4_cpt t ht).isClosed.measurableSet (bc_p_Q3_Q4 t ht)]

theorem bc_conn_2 (t : ℝ) (ht : 0 < t) :
    IsConnected (frontier (regionUnion (diskWedge t) {2})) := by
  rw [bc_fr2 t ht]
  exact (IsConnected.union ⟨_, (mem_union_left _ (mem_union_left _ (bc_w_mt_Q3 t ht))), (bc_w_mt_Sm t ht)⟩ (IsConnected.union ⟨_, (mem_union_right _ (bc_w_t_Q4 t ht)), (bc_w_t_S1 t ht)⟩ (IsConnected.union ⟨_, (bc_w_mtI_Q3 t ht), (bc_w_mtI_Q4 t ht)⟩ (bc_Q3_conn t ht) (bc_Q4_conn t ht)) (bc_S1_conn t ht)) (bc_Sm_conn t ht))

theorem bc_mu_01 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {0, 1})) = (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ1 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ2 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcS1 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSm t) := by
  rw [bc_fr01 t ht, bc_union_add t _ _ (bc_Sm_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_ui t _ _ _ (bc_p_Q1_Sm t ht) (bc_p_Q2_Sm t ht)) (bc_p_S1_Sm t ht)), bc_union_add t _ _ (bc_S1_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_p_Q1_S1 t ht) (bc_p_Q2_S1 t ht)), bc_union_add t _ _ (bc_Q2_cpt t ht).isClosed.measurableSet (bc_p_Q1_Q2 t ht)]

theorem bc_conn_01 (t : ℝ) (ht : 0 < t) :
    IsConnected (frontier (regionUnion (diskWedge t) {0, 1})) := by
  rw [bc_fr01 t ht]
  exact (IsConnected.union ⟨_, (mem_union_left _ (mem_union_right _ (bc_w_mt_Q2 t ht))), (bc_w_mt_Sm t ht)⟩ (IsConnected.union ⟨_, (mem_union_left _ (bc_w_t_Q1 t ht)), (bc_w_t_S1 t ht)⟩ (IsConnected.union ⟨_, (bc_w_tI_Q1 t ht), (bc_w_tI_Q2 t ht)⟩ (bc_Q1_conn t ht) (bc_Q2_conn t ht)) (bc_S1_conn t ht)) (bc_Sm_conn t ht))

theorem bc_mu_12 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {1, 2})) = (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ2 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ3 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ4 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcS1 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSI t) := by
  rw [bc_fr12 t ht, bc_union_add t _ _ (bc_SI_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_ui t _ _ _ (bc_ui t _ _ _ (bc_p_Q2_SI t ht) (bc_p_Q3_SI t ht)) (bc_p_Q4_SI t ht)) (bc_p_S1_SI t ht)), bc_union_add t _ _ (bc_S1_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_ui t _ _ _ (bc_p_Q2_S1 t ht) (bc_p_Q3_S1 t ht)) (bc_p_Q4_S1 t ht)), bc_union_add t _ _ (bc_Q4_cpt t ht).isClosed.measurableSet (bc_ui t _ _ _ (bc_p_Q2_Q4 t ht) (bc_p_Q3_Q4 t ht)), bc_union_add t _ _ (bc_Q3_cpt t ht).isClosed.measurableSet (bc_p_Q2_Q3 t ht)]

theorem bc_conn_12 (t : ℝ) (ht : 0 < t) :
    IsConnected (frontier (regionUnion (diskWedge t) {1, 2})) := by
  rw [bc_fr12 t ht]
  exact (IsConnected.union ⟨_, (mem_union_left _ (mem_union_left _ (mem_union_left _ (bc_w_tI_Q2 t ht)))), (bc_w_tI_SI t ht)⟩ (IsConnected.union ⟨_, (mem_union_right _ (bc_w_t_Q4 t ht)), (bc_w_t_S1 t ht)⟩ (IsConnected.union ⟨_, (mem_union_right _ (bc_w_mtI_Q3 t ht)), (bc_w_mtI_Q4 t ht)⟩ (IsConnected.union ⟨_, (bc_w_mt_Q2 t ht), (bc_w_mt_Q3 t ht)⟩ (bc_Q2_conn t ht) (bc_Q3_conn t ht)) (bc_Q4_conn t ht)) (bc_S1_conn t ht)) (bc_SI_conn t ht))

theorem bc_mu_02 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {0, 2})) = (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ1 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ3 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ4 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSm t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSI t) := by
  rw [bc_fr02 t ht, bc_union_add t _ _ (bc_SI_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_ui t _ _ _ (bc_ui t _ _ _ (bc_p_Q1_SI t ht) (bc_p_Q3_SI t ht)) (bc_p_Q4_SI t ht)) (bc_p_Sm_SI t ht)), bc_union_add t _ _ (bc_Sm_cpt t).isClosed.measurableSet (bc_ui t _ _ _ (bc_ui t _ _ _ (bc_p_Q1_Sm t ht) (bc_p_Q3_Sm t ht)) (bc_p_Q4_Sm t ht)), bc_union_add t _ _ (bc_Q4_cpt t ht).isClosed.measurableSet (bc_ui t _ _ _ (bc_p_Q1_Q4 t ht) (bc_p_Q3_Q4 t ht)), bc_union_add t _ _ (bc_Q3_cpt t ht).isClosed.measurableSet (bc_p_Q1_Q3 t ht)]

theorem bc_conn_02 (t : ℝ) (ht : 0 < t) :
    IsConnected (frontier (regionUnion (diskWedge t) {0, 2})) := by
  rw [bc_fr02 t ht]
  have he : ((((bcQ1 t ∪ bcQ3 t) ∪ bcQ4 t) ∪ bcSm t) ∪ bcSI t) = ((((bcQ3 t ∪ bcQ4 t) ∪ bcQ1 t) ∪ bcSm t) ∪ bcSI t) := by ext z; simp only [mem_union]; tauto
  rw [he]
  exact (IsConnected.union ⟨_, (mem_union_left _ (mem_union_right _ (bc_w_tI_Q1 t ht))), (bc_w_tI_SI t ht)⟩ (IsConnected.union ⟨_, (mem_union_left _ (mem_union_left _ (bc_w_mt_Q3 t ht))), (bc_w_mt_Sm t ht)⟩ (IsConnected.union ⟨_, (mem_union_right _ (bc_w_t_Q4 t ht)), (bc_w_t_Q1 t ht)⟩ (IsConnected.union ⟨_, (bc_w_mtI_Q3 t ht), (bc_w_mtI_Q4 t ht)⟩ (bc_Q3_conn t ht) (bc_Q4_conn t ht)) (bc_Q1_conn t ht)) (bc_Sm_conn t ht)) (bc_SI_conn t ht))

theorem bc_mu_012 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {0, 1, 2})) = (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ1 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ2 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ3 t) + (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ4 t) := by
  rw [bc_fr012 t ht, bc_union_add t _ _ (bc_Q4_cpt t ht).isClosed.measurableSet (bc_ui t _ _ _ (bc_ui t _ _ _ (bc_p_Q1_Q4 t ht) (bc_p_Q2_Q4 t ht)) (bc_p_Q3_Q4 t ht)), bc_union_add t _ _ (bc_Q3_cpt t ht).isClosed.measurableSet (bc_ui t _ _ _ (bc_p_Q1_Q3 t ht) (bc_p_Q2_Q3 t ht)), bc_union_add t _ _ (bc_Q2_cpt t ht).isClosed.measurableSet (bc_p_Q1_Q2 t ht)]

theorem bc_conn_012 (t : ℝ) (ht : 0 < t) :
    IsConnected (frontier (regionUnion (diskWedge t) {0, 1, 2})) := by
  rw [bc_fr012 t ht]
  exact (IsConnected.union ⟨_, (mem_union_left _ (mem_union_left _ (bc_w_t_Q1 t ht))), (bc_w_t_Q4 t ht)⟩ (IsConnected.union ⟨_, (mem_union_right _ (bc_w_mt_Q2 t ht)), (bc_w_mt_Q3 t ht)⟩ (IsConnected.union ⟨_, (bc_w_tI_Q1 t ht), (bc_w_tI_Q2 t ht)⟩ (bc_Q1_conn t ht) (bc_Q2_conn t ht)) (bc_Q3_conn t ht)) (bc_Q4_conn t ht))

theorem bc_good (r : Set ℂ) (hc : IsConnected (frontier r))
    (hm : (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier r) < ⊤) :
    Measure.hausdorffMeasure 1 (frontier r) < ⊤ ∧ Finite (ConnectedComponents (frontier r)) ∧
      boundaryCount r = 1 := by
  haveI : ConnectedSpace (frontier r) := isConnected_iff_connectedSpace.1 hc
  have hne : Nonempty (ConnectedComponents (frontier r)) :=
    ⟨ConnectedComponents.mk ⟨_, hc.nonempty.some_mem⟩⟩
  refine ⟨hm, inferInstance, ?_⟩
  unfold boundaryCount
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, hne⟩

theorem bc_fin_0 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {0})) < ⊤ := by
  rw [bc_mu_0 t ht]; exact (ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(bc_Q1_fin t ht), (bc_S1_fin t)⟩), (bc_SI_fin t)⟩)
theorem bc_len_0 (t : ℝ) (ht : 0 < t) : boundaryLength (regionUnion (diskWedge t) {0}) =
    ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ1 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcS1 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSI t)).toReal := by
  unfold boundaryLength
  rw [bc_mu_0 t ht]
  simp only [ENNReal.toReal_add, ne_eq, ENNReal.add_eq_top, (bc_Q1_fin t ht).ne, (bc_S1_fin t).ne, (bc_SI_fin t).ne, or_self, not_false_eq_true]

theorem bc_fin_1 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {1})) < ⊤ := by
  rw [bc_mu_1 t ht]; exact (ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(bc_Q2_fin t ht), (bc_Sm_fin t)⟩), (bc_SI_fin t)⟩)
theorem bc_len_1 (t : ℝ) (ht : 0 < t) : boundaryLength (regionUnion (diskWedge t) {1}) =
    ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ2 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSm t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSI t)).toReal := by
  unfold boundaryLength
  rw [bc_mu_1 t ht]
  simp only [ENNReal.toReal_add, ne_eq, ENNReal.add_eq_top, (bc_Q2_fin t ht).ne, (bc_Sm_fin t).ne, (bc_SI_fin t).ne, or_self, not_false_eq_true]

theorem bc_fin_2 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {2})) < ⊤ := by
  rw [bc_mu_2 t ht]; exact (ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(bc_Q3_fin t ht), (bc_Q4_fin t ht)⟩), (bc_S1_fin t)⟩), (bc_Sm_fin t)⟩)
theorem bc_len_2 (t : ℝ) (ht : 0 < t) : boundaryLength (regionUnion (diskWedge t) {2}) =
    ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ3 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ4 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcS1 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSm t)).toReal := by
  unfold boundaryLength
  rw [bc_mu_2 t ht]
  simp only [ENNReal.toReal_add, ne_eq, ENNReal.add_eq_top, (bc_Q3_fin t ht).ne, (bc_Q4_fin t ht).ne, (bc_S1_fin t).ne, (bc_Sm_fin t).ne, or_self, not_false_eq_true]

theorem bc_fin_01 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {0, 1})) < ⊤ := by
  rw [bc_mu_01 t ht]; exact (ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(bc_Q1_fin t ht), (bc_Q2_fin t ht)⟩), (bc_S1_fin t)⟩), (bc_Sm_fin t)⟩)
theorem bc_len_01 (t : ℝ) (ht : 0 < t) : boundaryLength (regionUnion (diskWedge t) {0, 1}) =
    ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ1 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ2 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcS1 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSm t)).toReal := by
  unfold boundaryLength
  rw [bc_mu_01 t ht]
  simp only [ENNReal.toReal_add, ne_eq, ENNReal.add_eq_top, (bc_Q1_fin t ht).ne, (bc_Q2_fin t ht).ne, (bc_S1_fin t).ne, (bc_Sm_fin t).ne, or_self, not_false_eq_true]

theorem bc_fin_12 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {1, 2})) < ⊤ := by
  rw [bc_mu_12 t ht]; exact (ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(bc_Q2_fin t ht), (bc_Q3_fin t ht)⟩), (bc_Q4_fin t ht)⟩), (bc_S1_fin t)⟩), (bc_SI_fin t)⟩)
theorem bc_len_12 (t : ℝ) (ht : 0 < t) : boundaryLength (regionUnion (diskWedge t) {1, 2}) =
    ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ2 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ3 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ4 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcS1 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSI t)).toReal := by
  unfold boundaryLength
  rw [bc_mu_12 t ht]
  simp only [ENNReal.toReal_add, ne_eq, ENNReal.add_eq_top, (bc_Q2_fin t ht).ne, (bc_Q3_fin t ht).ne, (bc_Q4_fin t ht).ne, (bc_S1_fin t).ne, (bc_SI_fin t).ne, or_self, not_false_eq_true]

theorem bc_fin_02 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {0, 2})) < ⊤ := by
  rw [bc_mu_02 t ht]; exact (ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(bc_Q1_fin t ht), (bc_Q3_fin t ht)⟩), (bc_Q4_fin t ht)⟩), (bc_Sm_fin t)⟩), (bc_SI_fin t)⟩)
theorem bc_len_02 (t : ℝ) (ht : 0 < t) : boundaryLength (regionUnion (diskWedge t) {0, 2}) =
    ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ1 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ3 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ4 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSm t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcSI t)).toReal := by
  unfold boundaryLength
  rw [bc_mu_02 t ht]
  simp only [ENNReal.toReal_add, ne_eq, ENNReal.add_eq_top, (bc_Q1_fin t ht).ne, (bc_Q3_fin t ht).ne, (bc_Q4_fin t ht).ne, (bc_Sm_fin t).ne, (bc_SI_fin t).ne, or_self, not_false_eq_true]

theorem bc_fin_012 (t : ℝ) (ht : 0 < t) :
    (Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (frontier (regionUnion (diskWedge t) {0, 1, 2})) < ⊤ := by
  rw [bc_mu_012 t ht]; exact (ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.2 ⟨(bc_Q1_fin t ht), (bc_Q2_fin t ht)⟩), (bc_Q3_fin t ht)⟩), (bc_Q4_fin t ht)⟩)
theorem bc_len_012 (t : ℝ) (ht : 0 < t) : boundaryLength (regionUnion (diskWedge t) {0, 1, 2}) =
    ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ1 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ2 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ3 t)).toReal + ((Measure.hausdorffMeasure (1:ℝ) : Measure ℂ) (bcQ4 t)).toReal := by
  unfold boundaryLength
  rw [bc_mu_012 t ht]
  simp only [ENNReal.toReal_add, ne_eq, ENNReal.add_eq_top, (bc_Q1_fin t ht).ne, (bc_Q2_fin t ht).ne, (bc_Q3_fin t ht).ne, (bc_Q4_fin t ht).ne, or_self, not_false_eq_true]

theorem bc_cases : ∀ u : Finset (Fin 3), u.Nonempty → u = {0} ∨ u = {1} ∨ u = {2} ∨
    u = {0, 1} ∨ u = {1, 2} ∨ u = {0, 2} ∨ u = {0, 1, 2} := by decide

attribute [local instance] Classical.propDecidable

theorem solution (state : ℝ → SpatialState) (alpha gamma : ℝ)
    (hgamma : 0 ≤ gamma)
    (hlaw : ∀ u : Finset (Fin 3), u.Nonempty →
      Tendsto (fun t : ℝ =>
        spatialEntropy (state t) (regionUnion (diskWedge t) u) -
          (alpha * boundaryLength (regionUnion (diskWedge t) u) - gamma))
        atTop (𝓝 0)) :
    (∀ t : ℝ, 0 < t →
      (∀ u : Finset (Fin 3), u.Nonempty →
        MeasureTheory.Measure.hausdorffMeasure 1
          (frontier (regionUnion (diskWedge t) u)) < ⊤ ∧
        Finite (ConnectedComponents (frontier (regionUnion (diskWedge t) u))) ∧
        boundaryCount (regionUnion (diskWedge t) u) = 1) ∧
      tripartite (fun u => boundaryLength (regionUnion (diskWedge t) u)) = 0) ∧
    Tendsto (fun t : ℝ => tripartite
      (fun u => spatialEntropy (state t) (regionUnion (diskWedge t) u)))
      atTop (𝓝 (-gamma)) := by
  have hgeo : ∀ t : ℝ, 0 < t →
      tripartite (fun u => boundaryLength (regionUnion (diskWedge t) u)) = 0 := by
    intro t ht
    simp only [tripartite]
    rw [bc_len_0 t ht, bc_len_1 t ht, bc_len_2 t ht, bc_len_01 t ht, bc_len_12 t ht,
      bc_len_02 t ht, bc_len_012 t ht]
    ring
  refine ⟨fun t ht => ⟨fun u hu => ?_, hgeo t ht⟩, limit_part state alpha gamma hlaw hgeo⟩
  rcases bc_cases u hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bc_good _ (bc_conn_0 t ht) (bc_fin_0 t ht)
  · exact bc_good _ (bc_conn_1 t ht) (bc_fin_1 t ht)
  · exact bc_good _ (bc_conn_2 t ht) (bc_fin_2 t ht)
  · exact bc_good _ (bc_conn_01 t ht) (bc_fin_01 t ht)
  · exact bc_good _ (bc_conn_12 t ht) (bc_fin_12 t ht)
  · exact bc_good _ (bc_conn_02 t ht) (bc_fin_02 t ht)
  · exact bc_good _ (bc_conn_012 t ht) (bc_fin_012 t ht)

end
