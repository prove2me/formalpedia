-- Prove2me | solution 1 for SepMeasures.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:39:47.219157+00:00
-- url     : https://prove2.me/submissions/75023626-8a92-4b1c-9010-46fc118d980a

import Mathlib
import Definitions.hex_8d.hex_f5.Def_SepMeasures_CutValue
import Definitions.hex_0a.hex_75.Def_SepMeasures_Families
import Theorems.hex_43.hex_96.Thm_SepMeasures_lemma_6_3

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.Common

variable {d : ℕ}

theorem volume_inner_eq (u : E d) (hu : u ≠ 0) (c : ℝ) :
    volume {x : E d | inner ℝ u x = c} = 0 := by
  set a : E d := (c / ‖u‖ ^ 2) • u with ha
  have hau : inner ℝ u a = c := by
    rw [ha, inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖u‖ ^ 2 ≠ 0 := by
      have := norm_pos_iff.mpr hu; positivity
    field_simp
  set S : Submodule ℝ (E d) := LinearMap.ker (innerSL ℝ u : E d →ₗ[ℝ] ℝ) with hS
  have hS' : S ≠ ⊤ := by
    intro h
    have : u ∈ S := h ▸ Submodule.mem_top
    rw [hS, LinearMap.mem_ker] at this
    have h2 : inner ℝ u u = (0:ℝ) := this
    exact hu (inner_self_eq_zero.mp h2)
  have h0 := Measure.addHaar_submodule (volume : Measure (E d)) S hS'
  have : {x : E d | inner ℝ u x = c} = (fun x => x + (-a)) ⁻¹' (S : Set (E d)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, hS, LinearMap.mem_ker]
    change _ ↔ inner ℝ u (x + -a) = (0:ℝ)
    rw [inner_add_right, inner_neg_right, hau]
    constructor <;> intro h <;> linarith
  rw [this, measure_preimage_add_right]
  exact h0

theorem volume_hyp (H : Hyp d) : volume H.set = 0 := volume_inner_eq H.u H.hu H.c

theorem atoms_eq_empty_of_ac (hd : 1 ≤ d) {μ : Measure (E d)} (h : μ ≪ volume) : atoms μ = ∅ := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  ext x
  simp only [atoms, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact h (measure_singleton x)

theorem nonatomic_of_ac (hd : 1 ≤ d) {μ : Measure (E d)} (h : μ ≪ volume) : nonatomic μ = μ := by
  unfold nonatomic
  rw [atoms_eq_empty_of_ac hd h]
  simp

end SepMeasures.Dev.Common
end

section
set_option autoImplicit false

open MeasureTheory
open scoped Pointwise

namespace SepMeasures.Dev.Aff

variable {d : ℕ}

/-- signed Euclidean distance to the hyperplane -/
noncomputable def sd (H : Hyp d) (y : E d) : ℝ := (inner ℝ H.u y - H.c) / ‖H.u‖

theorem unorm_pos (H : Hyp d) : 0 < ‖H.u‖ := norm_pos_iff.mpr H.hu

theorem norm_unit (H : Hyp d) : ‖‖H.u‖⁻¹ • H.u‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (unorm_pos H).ne']

theorem sd_eq (H : Hyp d) (y : E d) :
    sd H y = inner ℝ (‖H.u‖⁻¹ • H.u) y - H.c / ‖H.u‖ := by
  unfold sd
  rw [real_inner_smul_left]
  ring

theorem sd_sub (H : Hyp d) (y p : E d) :
    sd H y - sd H p = inner ℝ (‖H.u‖⁻¹ • H.u) (y - p) := by
  rw [sd_eq, sd_eq, inner_sub_right]
  ring

theorem abs_sd_sub_le (H : Hyp d) (y p : E d) : |sd H y - sd H p| ≤ dist y p := by
  rw [sd_sub, dist_eq_norm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_unit, one_mul]

theorem mem_set_iff (H : Hyp d) (y : E d) : y ∈ H.set ↔ sd H y = 0 := by
  unfold sd
  rw [div_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h (unorm_pos H).ne'

theorem mem_pos_iff (H : Hyp d) (y : E d) : y ∈ H.pos ↔ 0 < sd H y := by
  unfold sd
  rw [div_pos_iff_of_pos_right (unorm_pos H), sub_pos]
  rfl

theorem mem_neg_iff (H : Hyp d) (y : E d) : y ∈ H.neg ↔ sd H y < 0 := by
  unfold sd
  rw [div_neg_iff]
  constructor
  · intro h
    exact Or.inr ⟨sub_neg.mpr h, unorm_pos H⟩
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h (not_lt.mpr (norm_nonneg _))
    · exact sub_neg.mp h

theorem proj_mem (H : Hyp d) (y : E d) : y - sd H y • (‖H.u‖⁻¹ • H.u) ∈ H.set := by
  rw [mem_set_iff]
  have h := sd_sub H (y - sd H y • (‖H.u‖⁻¹ • H.u)) y
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_unit] at h
  linarith

theorem dist_proj (H : Hyp d) (y : E d) :
    dist y (y - sd H y • (‖H.u‖⁻¹ • H.u)) = |sd H y| := by
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_unit, mul_one, Real.norm_eq_abs]

theorem infDist_set (H : Hyp d) (y : E d) : Metric.infDist y H.set = |sd H y| := by
  apply le_antisymm
  · rw [← dist_proj H y]
    exact Metric.infDist_le_dist_of_mem (proj_mem H y)
  · refine (Metric.le_infDist ⟨_, proj_mem H y⟩).mpr fun z hz => ?_
    have h := abs_sd_sub_le H y z
    rw [(mem_set_iff H z).mp hz, sub_zero] at h
    exact h

theorem meets_iff (H : Hyp d) (p : E d) (r : ℝ) :
    (H.set ∩ Metric.closedBall p r).Nonempty ↔ |sd H p| ≤ r := by
  constructor
  · rintro ⟨z, hz, hzp⟩
    have h := abs_sd_sub_le H p z
    rw [(mem_set_iff H z).mp hz, sub_zero, dist_comm] at h
    exact h.trans hzp
  · intro h
    refine ⟨_, proj_mem H p, ?_⟩
    rw [Metric.mem_closedBall, dist_comm, dist_proj]
    exact h

/-- interpolation through at most `d + 1` points, and the lower bound for `d + 1` points -/
theorem exists_const_one {n : ℕ} (x : Fin n → E d) (hinj : Function.Injective x)
    (hgen : AffGenPos d (Set.range x)) (J : Finset (Fin n)) (hJ : J.card ≤ d + 1) :
    ∃ G : ℝ, 0 ≤ G ∧
      (∀ a : Fin n → ℝ, (∀ j, |a j| ≤ 3) → ∃ (w : E d) (b : ℝ),
        ‖w‖ ≤ 3 * G ∧ |b| ≤ 3 * G ∧ ∀ j ∈ J, inner ℝ w (x j) - b = a j) ∧
      (J.card = d + 1 → ∀ (w : E d) (b : ℝ), ‖w‖ = 1 →
        ∃ j ∈ J, 1 ≤ G * |inner ℝ w (x j) - b|) := by
  classical
  let Φ : (E d × ℝ) →ₗ[ℝ] (J → ℝ) :=
    LinearMap.pi fun j =>
      ((innerSL ℝ (x j.1) : E d →ₗ[ℝ] ℝ)).comp (LinearMap.fst ℝ (E d) ℝ) - LinearMap.snd ℝ (E d) ℝ
  have hΦ : ∀ (v : E d × ℝ) (j : J), Φ v j = inner ℝ v.1 (x j.1) - v.2 := by
    intro v j
    change inner ℝ (x j.1) v.1 - v.2 = _
    rw [real_inner_comm]
  have hAI : AffineIndependent ℝ (fun j : J => x j.1) := by
    have h1 := hgen (J.image x) (by
        intro y hy
        rw [Finset.coe_image] at hy
        obtain ⟨i, _, rfl⟩ := hy
        exact ⟨i, rfl⟩) (by rw [Finset.card_image_of_injective _ hinj]; exact hJ)
    let f : J ↪ ((J.image x : Finset (E d)) : Set (E d)) :=
      ⟨fun j => ⟨x j.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem x j.2)⟩, by
        intro a b hab
        exact Subtype.ext (hinj (congrArg Subtype.val hab))⟩
    exact h1.comp_embedding f
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set l : J → ℝ := fun j => φ (Pi.single j 1) with hl
    have hφsum : ∀ a : J → ℝ, φ a = ∑ j, a j * l j := by
      intro a
      conv_lhs => rw [pi_eq_sum_univ' a]
      rw [map_sum]
      simp [hl, map_smul]
    have h0 : ∀ v : E d × ℝ, ∑ j : J, (inner ℝ v.1 (x j.1) - v.2) * l j = 0 := by
      intro v
      have : φ (Φ v) = 0 := hker (LinearMap.mem_range_self Φ v)
      rw [hφsum] at this
      simpa [hΦ] using this
    have hsum : ∑ j : J, l j = 0 := by
      have := h0 (0, -1)
      simpa using this
    have hvec : ∑ j : J, l j • x j.1 = 0 := by
      apply ext_inner_left ℝ
      intro w
      rw [inner_sum, inner_zero_right]
      have := h0 (w, 0)
      simp only [sub_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, mul_comm]
    have hz := affineIndependent_iff.mp hAI Finset.univ l hsum hvec
    apply hφ
    apply LinearMap.ext
    intro a
    rw [hφsum, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
  obtain ⟨g, hg⟩ := Φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hg' : ∀ a, Φ (g a) = a := fun a => LinearMap.congr_fun hg a
  set g' := LinearMap.toContinuousLinearMap g with hg'def
  have hbound : ∀ a, ‖g a‖ ≤ ‖g'‖ * ‖a‖ := fun a => g'.le_opNorm a
  refine ⟨‖g'‖, norm_nonneg _, ?_, ?_⟩
  · intro a ha
    set a' : J → ℝ := fun j => a j.1 with ha'
    have hn : ‖a'‖ ≤ 3 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; exact ha j.1
    have h1 : ‖g a'‖ ≤ 3 * ‖g'‖ := by
      refine (hbound a').trans ?_
      rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    refine ⟨(g a').1, (g a').2, (norm_fst_le _).trans h1, ?_, ?_⟩
    · exact (norm_snd_le (g a')).trans h1
    · intro j hj
      have := congrFun (hg' a') ⟨j, hj⟩
      rwa [hΦ] at this
  · intro hcard w b hw
    have hfr : Module.finrank ℝ (E d × ℝ) = Module.finrank ℝ (J → ℝ) := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
    have hΦinj : Function.Injective Φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hsurj
    have hleft : g (Φ (w, b)) = (w, b) := hΦinj (hg' _)
    have h1 : (1:ℝ) ≤ ‖g'‖ * ‖Φ (w, b)‖ := by
      have := hbound (Φ (w, b))
      rw [hleft] at this
      refine le_trans ?_ this
      rw [← hw]
      exact norm_fst_le (w, b)
    have hne : J.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image J (fun j => |inner ℝ w (x j) - b|) hne
    refine ⟨j, hj, h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro k
    rw [hΦ, Real.norm_eq_abs]
    exact hmax k.1 k.2

theorem exists_const {n : ℕ} (x : Fin n → E d) (hinj : Function.Injective x)
    (hgen : AffGenPos d (Set.range x)) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ J : Finset (Fin n), J.card ≤ d + 1 →
      (∀ a : Fin n → ℝ, (∀ j, |a j| ≤ 3) → ∃ (w : E d) (b : ℝ),
        ‖w‖ ≤ 3 * G ∧ |b| ≤ 3 * G ∧ ∀ j ∈ J, inner ℝ w (x j) - b = a j) ∧
      (J.card = d + 1 → ∀ (w : E d) (b : ℝ), ‖w‖ = 1 →
        ∃ j ∈ J, 1 ≤ G * |inner ℝ w (x j) - b|) := by
  classical
  have h : ∀ J : Finset (Fin n), ∃ G : ℝ, 0 ≤ G ∧ (J.card ≤ d + 1 →
      (∀ a : Fin n → ℝ, (∀ j, |a j| ≤ 3) → ∃ (w : E d) (b : ℝ),
        ‖w‖ ≤ 3 * G ∧ |b| ≤ 3 * G ∧ ∀ j ∈ J, inner ℝ w (x j) - b = a j) ∧
      (J.card = d + 1 → ∀ (w : E d) (b : ℝ), ‖w‖ = 1 →
        ∃ j ∈ J, 1 ≤ G * |inner ℝ w (x j) - b|)) := by
    intro J
    by_cases hJ : J.card ≤ d + 1
    · obtain ⟨G, hG, h⟩ := exists_const_one x hinj hgen J hJ
      exact ⟨G, hG, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hJ⟩
  choose G hG0 hG using h
  refine ⟨∑ J, G J, Finset.sum_nonneg fun J _ => hG0 J, fun J hJ => ?_⟩
  have hle : G J ≤ ∑ K, G K :=
    Finset.single_le_sum (f := G) (fun K _ => hG0 K) (Finset.mem_univ J)
  obtain ⟨h1, h2⟩ := hG J hJ
  constructor
  · intro a ha
    obtain ⟨w, b, hw, hb, he⟩ := h1 a ha
    exact ⟨w, b, by linarith, by linarith, he⟩
  · intro hc w b hw
    obtain ⟨j, hj, h⟩ := h2 hc w b hw
    exact ⟨j, hj, h.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))⟩

/-- a small enough neighbourhood of a hyperplane contains at most `d` of the points -/
theorem card_near_le {n : ℕ} (x : Fin n → E d) (G ρ : ℝ) (hG : 0 ≤ G)
    (hlow : ∀ J : Finset (Fin n), J.card = d + 1 → ∀ (w : E d) (b : ℝ), ‖w‖ = 1 →
        ∃ j ∈ J, 1 ≤ G * |inner ℝ w (x j) - b|)
    (hρ : G * ρ < 1) (H : Hyp d) (S : Finset (Fin n)) (hS : ∀ i ∈ S, |sd H (x i)| ≤ ρ) :
    S.card ≤ d := by
  by_contra h
  obtain ⟨J, hJS, hJ⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ S.card by omega)
  obtain ⟨j, hj, h1⟩ := hlow J hJ (‖H.u‖⁻¹ • H.u) (H.c / ‖H.u‖) (norm_unit H)
  rw [← sd_eq] at h1
  have := mul_le_mul_of_nonneg_left (hS j (hJS hj)) hG
  linarith

theorem volume_ball_inter (p : E d) (r : ℝ) (hr : 0 < r) (A : Set (E d)) :
    volume (Metric.closedBall p r ∩ A) =
      ENNReal.ofReal (r ^ d) * volume (Metric.closedBall (0 : E d) 1 ∩ {z | p + r • z ∈ A}) := by
  have hset : Metric.closedBall p r ∩ A =
      (fun y => -p + y) ⁻¹' (r • (Metric.closedBall (0 : E d) 1 ∩ {z | p + r • z ∈ A})) := by
    ext y
    rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    have h1 : p + r • (r⁻¹ • (-p + y)) = y := by
      rw [smul_inv_smul₀ hr.ne', add_neg_cancel_left]
    have h2 : r⁻¹ • (-p + y) ∈ Metric.closedBall (0 : E d) 1 ↔ y ∈ Metric.closedBall p r := by
      rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_eq_norm, norm_smul,
        norm_inv, Real.norm_of_nonneg hr.le, neg_add_eq_sub, inv_mul_le_iff₀ hr, mul_one]
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, h1, h2]
  rw [hset, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume hr.le,
    finrank_euclideanSpace_fin]

theorem volume_ratio (p : E d) (r : ℝ) (hr : 0 < r) (A : Set (E d)) :
    volume (Metric.closedBall p r ∩ A) / volume (Metric.closedBall p r) =
      volume (Metric.closedBall (0 : E d) 1 ∩ {z | p + r • z ∈ A}) /
        volume (Metric.closedBall (0 : E d) 1) := by
  have h2 := volume_ball_inter p r hr Set.univ
  simp only [Set.inter_univ, Set.mem_univ, Set.ofPred_true] at h2
  rw [volume_ball_inter p r hr A, h2]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne'
    ENNReal.ofReal_ne_top

end SepMeasures.Dev.Aff
end

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.L64

open SepMeasures.Dev.Common SepMeasures.Dev.Aff

variable {d : ℕ}

/-- thin strips take a small part of the unit ball, uniformly in the hyperplane -/
theorem thin_strip (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ H : Hyp d,
      volume (strip H η ∩ Metric.closedBall (0 : E d) 1) < ENNReal.ofReal ε := by
  set μ : Measure (E d) := volume.restrict (Metric.closedBall (0 : E d) 1) with hμ
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hac : μ ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hsupp : μ {x : E d | ∃ i, x i ∉ Set.Icc (-1 : ℝ) 1} = 0 := by
    rw [hμ, Measure.restrict_apply' measurableSet_closedBall]
    have : {x : E d | ∃ i, x i ∉ Set.Icc (-1 : ℝ) 1} ∩ Metric.closedBall (0 : E d) 1 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨⟨i, hi⟩, hy⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have h1 : ‖y i‖ ≤ 1 := (PiLp.norm_apply_le y i).trans hy
      rw [Real.norm_eq_abs, abs_le] at h1
      exact hi h1
    rw [this, measure_empty]
  have hna : ∀ H : Hyp d, nonatomic μ H.set = 0 := by
    intro H
    rw [nonatomic_of_ac hd hac]
    exact hac (volume_hyp H)
  obtain ⟨η, hη, h⟩ := SepMeasures.lemma_6_3 d hd μ hsupp hna ε hε
  refine ⟨η, hη, fun H => ?_⟩
  have := h H
  rwa [nonatomic_of_ac hd hac, hμ, Measure.restrict_apply' measurableSet_closedBall] at this

end SepMeasures.Dev.L64

namespace SepMeasures

open SepMeasures.Dev.Common SepMeasures.Dev.Aff SepMeasures.Dev.L64

theorem chk_lemma_6_4 (d : ℕ) (hd : 1 ≤ d) (n : ℕ) (x : Fin n → E d) (hinj : Function.Injective x)
    (hgen : AffGenPos d (Set.range x)) (K : Set (E d)) (hK : Bornology.IsBounded K) :
    ∀ ε : ℝ, 0 < ε → ∃ rε : ℝ, 0 < rε ∧ ∃ Cε : ℝ, ∀ r : ℝ, 0 < r → r < rε →
      ∀ H : Hyp d, ∀ i₀ : Fin n, (H.set ∩ Metric.closedBall (x i₀) r).Nonempty →
        ∀ σ : Bool, ∃ H' : Hyp d,
          (∀ i, (H'.set ∩ Metric.closedBall (x i) r).Nonempty →
              (H.set ∩ Metric.closedBall (x i) r).Nonempty) ∧
          (H'.set ∩ Metric.closedBall (x i₀) r = ∅ ∧
              Metric.closedBall (x i₀) r ⊆ (if σ then H'.pos else H'.neg)) ∧
          (∀ i, i ≠ i₀ →
              volume (Metric.closedBall (x i) r ∩ symmDiff H.pos H'.pos) /
                volume (Metric.closedBall (x i) r) < ENNReal.ofReal ε) ∧
          (∀ y ∈ K, H.sign y * H'.sign y ≤ 0 → Metric.infDist y H.set ≤ Cε * r) := by
  classical
  intro ε hε
  obtain ⟨G, hG0, hG⟩ := exists_const x hinj hgen
  set V1 : ENNReal := volume (Metric.closedBall (0 : E d) 1) with hV1
  have hV1pos : V1 ≠ 0 := (Metric.measure_closedBall_pos volume _ one_pos).ne'
  have hV1top : V1 ≠ ⊤ := measure_closedBall_lt_top.ne
  have hV1r : 0 < V1.toReal := ENNReal.toReal_pos hV1pos hV1top
  obtain ⟨η, hη, hthin⟩ := thin_strip (d := d) hd (ε * V1.toReal) (mul_pos hε hV1r)
  set C0 : ℝ := 3 * G with hC0
  have hC00 : 0 ≤ C0 := by positivity
  set R0 : ℝ := ∑ i, ‖x i‖ with hR0
  have hR00 : 0 ≤ R0 := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hxR : ∀ i, ‖x i‖ ≤ R0 := fun i =>
    Finset.single_le_sum (f := fun i => ‖x i‖) (fun k _ => norm_nonneg _) (Finset.mem_univ i)
  set M : ℝ := C0 * (R0 + 1) with hM
  have hM0 : 0 ≤ M := mul_nonneg hC00 (by linarith)
  set A : ℝ := M + 3 with hA
  have hA0 : 0 < A := by linarith
  obtain ⟨RK0, hRK0⟩ := hK.exists_norm_le
  set RK : ℝ := max RK0 0 with hRK
  have hRKn : 0 ≤ RK := le_max_right _ _
  have hGA : 0 < G * A + 1 := by have := mul_nonneg hG0 hA0.le; linarith
  set rε : ℝ := min (min (1 / (2 * (C0 + 1))) (1 / (G * A + 1))) (η / (C0 + 1)) with hrε
  have hrε0 : 0 < rε := by
    refine lt_min (lt_min ?_ ?_) ?_
    · exact div_pos one_pos (by linarith)
    · exact div_pos one_pos hGA
    · exact div_pos hη (by linarith)
  refine ⟨rε, hrε0, C0 * (RK + 1), fun r hr hrlt H i₀ hmeet σ => ?_⟩
  have h1 : r < 1 / (2 * (C0 + 1)) :=
    lt_of_lt_of_le hrlt ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : r < 1 / (G * A + 1) :=
    lt_of_lt_of_le hrlt ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : r < η / (C0 + 1) := lt_of_lt_of_le hrlt (min_le_right _ _)
  rw [lt_div_iff₀ (by linarith : (0:ℝ) < 2 * (C0 + 1))] at h1
  rw [lt_div_iff₀ hGA] at h2
  rw [lt_div_iff₀ (by linarith : (0:ℝ) < C0 + 1)] at h3
  have hrC : r * C0 ≤ 1 / 2 := by nlinarith
  have hGAr : G * (A * r) < 1 := by nlinarith
  have hCη : C0 * r ≤ η := by nlinarith
  set J : Finset (Fin n) := Finset.univ.filter (fun i => |sd H (x i)| ≤ A * r) with hJ
  have hJmem : ∀ i, i ∈ J ↔ |sd H (x i)| ≤ A * r := fun i => by simp [hJ]
  have hJcard : J.card ≤ d :=
    card_near_le x G (A * r) hG0 (fun J' hJ' => (hG J' (by omega)).2 hJ') hGAr H J
      (fun i hi => (hJmem i).mp hi)
  have hi0 : |sd H (x i₀)| ≤ r := (meets_iff H _ _).mp hmeet
  set τ : ℝ := if σ then 1 else -1 with hτ
  have hτabs : |τ| = 1 := by rw [hτ]; split_ifs <;> simp
  set a : Fin n → ℝ := fun i =>
    if i = i₀ then 2 * τ - sd H (x i) / r
    else if |sd H (x i)| ≤ r then 0 else if 0 < sd H (x i) then 1 else -1 with ha
  have hsr : |sd H (x i₀) / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hi0
  have ha3 : ∀ j, |a j| ≤ 3 := by
    intro j
    simp only [ha]
    split_ifs with e1 e2 e3
    · subst e1
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, hτabs, abs_two]
      linarith
    · simp
    · simp
    · simp
  obtain ⟨w, b, hw, hb, hint⟩ := (hG J (by omega)).1 a ha3
  set h : E d → ℝ := fun y => inner ℝ w y - b with hh
  have hhbound : ∀ (y : E d) (R : ℝ), ‖y‖ ≤ R → |h y| ≤ C0 * (R + 1) := by
    intro y R hy
    simp only [hh]
    refine (abs_sub _ _).trans ?_
    have h4 : |inner ℝ w y| ≤ C0 * R :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hw hy (norm_nonneg _) hC00)
    rw [mul_add, mul_one]
    exact add_le_add h4 hb
  set u0 : E d := ‖H.u‖⁻¹ • H.u with hu0
  have hu0n : ‖u0‖ = 1 := norm_unit H
  set v : E d := u0 + r • w with hv
  have hrw : ‖r • w‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left hw hr.le).trans hrC
  have hv0 : v ≠ 0 := by
    intro hc
    have : u0 = -(r • w) := eq_neg_of_add_eq_zero_left hc
    have := congrArg norm this
    rw [norm_neg, hu0n] at this
    linarith
  have hvn : ‖v‖ ≤ 3 / 2 := by
    refine (norm_add_le _ _).trans ?_
    linarith
  let H' : Hyp d := ⟨v, H.c / ‖H.u‖ + r * b, hv0⟩
  set g : E d → ℝ := fun y => sd H y + r * h y with hg
  have hgv : ∀ y, inner ℝ H'.u y - H'.c = g y := by
    intro y
    change inner ℝ v y - (H.c / ‖H.u‖ + r * b) = sd H y + r * (inner ℝ w y - b)
    rw [hv, inner_add_left, real_inner_smul_left w y r, sd_eq, ← hu0]
    ring
  have hpos' : ∀ y, y ∈ H'.pos ↔ 0 < g y := by
    intro y; rw [← hgv, sub_pos]; rfl
  have hneg' : ∀ y, y ∈ H'.neg ↔ g y < 0 := by
    intro y; rw [← hgv, sub_neg]; rfl
  have hset' : ∀ y, y ∈ H'.set ↔ g y = 0 := by
    intro y; rw [← hgv, sub_eq_zero]; rfl
  have hglip : ∀ (y p : E d), dist y p ≤ r → |g y - g p| ≤ 3 / 2 * r := by
    intro y p hyp
    have : g y - g p = inner ℝ v (y - p) := by
      rw [← hgv, ← hgv, inner_sub_right]
      change inner ℝ v y - H'.c - (inner ℝ v p - H'.c) = _
      ring
    rw [this]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul hvn hyp dist_nonneg (by norm_num)
  -- the distinguished ball
  have hgi0 : g (x i₀) = 2 * τ * r := by
    have hmem : i₀ ∈ J := by
      rw [hJmem]
      refine hi0.trans (le_mul_of_one_le_left hr.le ?_)
      linarith
    have : h (x i₀) = 2 * τ - sd H (x i₀) / r := by
      simp only [hh]; rw [hint i₀ hmem]; simp [ha]
    simp only [hg]
    rw [this]
    field_simp
    ring
  -- balls not met by H
  have hfar : ∀ i, ¬ |sd H (x i)| ≤ r →
      (r < sd H (x i) ∧ 3 / 2 * r < g (x i)) ∨ (sd H (x i) < -r ∧ g (x i) < -(3 / 2 * r)) := by
    intro i hi
    have hi' : r < |sd H (x i)| := not_le.mp hi
    have hne : i ≠ i₀ := fun e => hi (e ▸ hi0)
    by_cases hiJ : i ∈ J
    · have hhi : h (x i) = if 0 < sd H (x i) then 1 else -1 := by
        simp only [hh]; rw [hint i hiJ]; simp [ha, hne, hi]
      by_cases hs : 0 < sd H (x i)
      · rw [abs_of_pos hs] at hi'
        refine Or.inl ⟨hi', ?_⟩
        simp only [hg]; rw [hhi, if_pos hs]; linarith
      · rw [abs_of_nonpos (not_lt.mp hs)] at hi'
        refine Or.inr ⟨by linarith, ?_⟩
        simp only [hg]; rw [hhi, if_neg hs]; linarith
    · have hbig : A * r < |sd H (x i)| := not_le.mp (fun c => hiJ ((hJmem i).mpr c))
      have hrh : |r * h (x i)| ≤ r * M := by
        rw [abs_mul, abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left (hhbound _ _ (hxR i)) hr.le
      rw [abs_le] at hrh
      have hAr : A * r = r * M + 3 * r := by rw [hA]; ring
      have hrM : 0 ≤ r * M := mul_nonneg hr.le hM0
      by_cases hs : 0 < sd H (x i)
      · rw [abs_of_pos hs] at hbig
        refine Or.inl ⟨by linarith, ?_⟩
        simp only [hg]; linarith [hrh.1]
      · rw [abs_of_nonpos (not_lt.mp hs)] at hbig
        refine Or.inr ⟨by linarith, ?_⟩
        simp only [hg]; linarith [hrh.2]
  have hfarball : ∀ i, ¬ |sd H (x i)| ≤ r → ∀ y ∈ Metric.closedBall (x i) r,
      (0 < sd H y ∧ 0 < g y) ∨ (sd H y < 0 ∧ g y < 0) := by
    intro i hi y hy
    have hy' : dist y (x i) ≤ r := hy
    have e1 := abs_le.mp ((abs_sd_sub_le H y (x i)).trans hy')
    have e2 := abs_le.mp (hglip y (x i) hy')
    rcases hfar i hi with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact Or.inl ⟨by linarith [e1.1], by linarith [e2.1]⟩
    · exact Or.inr ⟨by linarith [e1.2], by linarith [e2.2]⟩
  have hball0 : ∀ y ∈ Metric.closedBall (x i₀) r, 0 < τ * g y := by
    intro y hy
    have e2 := abs_le.mp (hglip y (x i₀) hy)
    rw [hgi0] at e2
    rcases Bool.eq_false_or_eq_true σ with hσ | hσ
    · have : τ = 1 := by rw [hτ, hσ]; rfl
      rw [this] at e2 ⊢
      linarith [e2.1]
    · have : τ = -1 := by rw [hτ, hσ]; rfl
      rw [this] at e2 ⊢
      linarith [e2.2]
  refine ⟨H', ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i ⟨z, hz, hzb⟩
    rw [meets_iff]
    by_contra hi
    have := (hset' z).mp hz
    rcases hfarball i hi z hzb with ⟨_, c⟩ | ⟨_, c⟩ <;> linarith
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hzb⟩
    have := hball0 z hzb
    rw [(hset' z).mp hz, mul_zero] at this
    exact lt_irrefl _ this
  · intro y hy
    have := hball0 y hy
    rcases Bool.eq_false_or_eq_true σ with hσ | hσ
    · have e : τ = 1 := by rw [hτ, hσ]; rfl
      rw [e, one_mul] at this
      rw [hσ, if_pos rfl]
      exact (hpos' y).mpr this
    · have e : τ = -1 := by rw [hτ, hσ]; rfl
      rw [e] at this
      rw [hσ, if_neg Bool.false_ne_true]
      exact (hneg' y).mpr (by linarith)
  · intro i hne
    rw [volume_ratio (x i) r hr, ← hV1]
    set S : Set (E d) :=
      Metric.closedBall (0 : E d) 1 ∩ {z | x i + r • z ∈ symmDiff H.pos H'.pos} with hS
    have hmemball : ∀ z ∈ Metric.closedBall (0 : E d) 1, x i + r • z ∈ Metric.closedBall (x i) r := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hz
    have hsymm : ∀ y, y ∈ symmDiff H.pos H'.pos →
        (0 < sd H y ∧ ¬ 0 < g y) ∨ (0 < g y ∧ ¬ 0 < sd H y) := by
      intro y hy
      rw [Set.mem_symmDiff, mem_pos_iff, hpos'] at hy
      exact hy
    have hSlt : volume S < ENNReal.ofReal (ε * V1.toReal) := by
      by_cases hi : |sd H (x i)| ≤ r
      · set H1 : Hyp d := ⟨u0, -(sd H (x i)) / r, by
          intro c; rw [c, norm_zero] at hu0n; exact zero_ne_one hu0n⟩ with hH1
        refine lt_of_le_of_lt (measure_mono ?_) (hthin H1)
        rintro z ⟨hz, hzs⟩
        refine ⟨?_, hz⟩
        change Metric.infDist z H1.set ≤ η
        rw [infDist_set]
        have hhi : h (x i) = 0 := by
          have hmem : i ∈ J := by
            rw [hJmem]
            refine hi.trans (le_mul_of_one_le_left hr.le ?_)
            linarith
          simp only [hh]; rw [hint i hmem]; simp [ha, hne, hi]
        set y := x i + r • z with hy
        have hyx : y - x i = r • z := by rw [hy, add_sub_cancel_left]
        have hhy : |h y| ≤ C0 * r := by
          have : h y = inner ℝ w (y - x i) := by
            have e : h y - h (x i) = inner ℝ w (y - x i) := by
              simp only [hh]; rw [inner_sub_right]; ring
            rw [hhi, sub_zero] at e
            exact e
          rw [this]
          refine (abs_real_inner_le_norm _ _).trans (mul_le_mul hw ?_ (norm_nonneg _) hC00)
          have := hmemball z hz
          rwa [← hy, Metric.mem_closedBall, dist_eq_norm] at this
        have hsdy : |sd H y| ≤ r * (C0 * r) := by
          have hle : |sd H y| ≤ |r * h y| := by
            rcases hsymm y hzs with ⟨c1, c2⟩ | ⟨c1, c2⟩
            · have c2' : sd H y + r * h y ≤ 0 := not_lt.mp c2
              rw [abs_of_pos c1]
              exact le_trans (by linarith) (neg_le_abs _)
            · have c2' : sd H y ≤ 0 := not_lt.mp c2
              have c1' : 0 < sd H y + r * h y := c1
              rw [abs_of_nonpos c2']
              exact le_trans (by linarith) (le_abs_self _)
          refine hle.trans ?_
          rw [abs_mul, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_left hhy hr.le
        have hsd1 : sd H1 z = sd H y / r := by
          have e1 : sd H1 z = inner ℝ u0 z - -(sd H (x i)) / r := by
            unfold sd
            change (inner ℝ u0 z - -((inner ℝ H.u (x i) - H.c) / ‖H.u‖) / r) / ‖u0‖ = _
            rw [hu0n, div_one]
          have e2 : sd H y - sd H (x i) = r * inner ℝ u0 z := by
            rw [sd_sub, ← hu0, hyx, real_inner_smul_right]
          have e3 : sd H y = sd H (x i) + r * inner ℝ u0 z := by linarith
          rw [e1, e3]
          field_simp
          ring
        rw [hsd1, abs_div, abs_of_pos hr, div_le_iff₀ hr]
        refine hsdy.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hCη hr.le
      · have : S = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro z ⟨hz, hzs⟩
          rcases hfarball i hi _ (hmemball z hz) with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
            rcases hsymm _ hzs with ⟨d1, d2⟩ | ⟨d1, d2⟩
          · exact d2 c2
          · exact d2 c1
          · exact lt_irrefl _ (d1.trans c1)
          · exact lt_irrefl _ (d1.trans c2)
        rw [this, measure_empty]
        exact ENNReal.ofReal_pos.mpr (mul_pos hε hV1r)
    rw [ENNReal.div_lt_iff (Or.inl hV1pos) (Or.inl hV1top)]
    rwa [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal hV1top] at hSlt
  · intro y hy hsign
    rw [infDist_set]
    have hyK : ‖y‖ ≤ RK := (hRK0 y hy).trans (le_max_left _ _)
    have hrh : |r * h y| ≤ C0 * (RK + 1) * r := by
      rw [abs_mul, abs_of_pos hr, mul_comm]
      exact mul_le_mul_of_nonneg_right (hhbound y RK hyK) hr.le
    refine le_trans ?_ hrh
    have key : (0 < sd H y → g y ≤ 0) ∧ (sd H y < 0 → 0 ≤ g y) := by
      have s1 : 0 < sd H y → H.sign y = 1 := fun c => by
        have : H.c < inner ℝ H.u y := (mem_pos_iff H y).mpr c
        unfold Hyp.sign; rw [if_pos this]
      have s2 : sd H y < 0 → H.sign y = -1 := fun c => by
        have : inner ℝ H.u y < H.c := (mem_neg_iff H y).mpr c
        unfold Hyp.sign; rw [if_neg (not_lt.mpr this.le), if_pos this]
      have t1 : 0 < g y → H'.sign y = 1 := fun c => by
        have : H'.c < inner ℝ H'.u y := (hpos' y).mpr c
        unfold Hyp.sign; rw [if_pos this]
      have t2 : g y < 0 → H'.sign y = -1 := fun c => by
        have : inner ℝ H'.u y < H'.c := (hneg' y).mpr c
        unfold Hyp.sign; rw [if_neg (not_lt.mpr this.le), if_pos this]
      constructor
      · intro c
        by_contra hc
        rw [s1 c, t1 (not_le.mp hc)] at hsign
        norm_num at hsign
      · intro c
        by_contra hc
        rw [s2 c, t2 (not_le.mp hc)] at hsign
        norm_num at hsign
    rcases lt_trichotomy (sd H y) 0 with c | c | c
    · have : 0 ≤ sd H y + r * h y := key.2 c
      rw [abs_of_neg c]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [c, abs_zero]; exact abs_nonneg _
    · have : sd H y + r * h y ≤ 0 := key.1 c
      rw [abs_of_pos c]
      exact le_trans (by linarith) (neg_le_abs _)

end SepMeasures
end

theorem solution : type_of% @SepMeasures.chk_lemma_6_4 := @SepMeasures.chk_lemma_6_4
