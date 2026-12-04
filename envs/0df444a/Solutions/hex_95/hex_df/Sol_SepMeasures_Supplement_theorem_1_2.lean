-- Prove2me | solution 1 for SepMeasures.Supplement.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:39:50.621127+00:00
-- url     : https://prove2.me/submissions/5463de2e-8f5a-445c-98da-545b52d30437

import Mathlib
import Definitions.hex_8d.hex_f5.Def_SepMeasures_CutValue
import Definitions.hex_0a.hex_75.Def_SepMeasures_Families
import Definitions.hex_b7.hex_9d.Def_SepMeasures_Supplement_UniformFamilies
import Theorems.hex_25.hex_55.Thm_SepMeasures_lemma_6_1
import Theorems.hex_6e.hex_02.Thm_SepMeasures_lemma_6_2
import Theorems.hex_43.hex_96.Thm_SepMeasures_lemma_6_3

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.Common

variable {d : ℕ}

theorem seminorm_continuous (N : Seminorm ℝ (E d)) : Continuous N := by
  have h : ConvexOn ℝ Set.univ N := N.convexOn
  exact continuousOn_univ.mp (h.continuousOn isOpen_univ)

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

theorem measurableSet_pos (H : Hyp d) : MeasurableSet H.pos :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

theorem measurableSet_neg (H : Hyp d) : MeasurableSet H.neg :=
  (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet

theorem measurableSet_Sep (H : Hyp d) : MeasurableSet (Sep H) :=
  ((measurableSet_pos H).prod (measurableSet_neg H)).union
    ((measurableSet_neg H).prod (measurableSet_pos H))

theorem integrable_norm (N : Seminorm ℝ (E d)) {μ : Measure (E d)}
    (h : FiniteFirstMoment N μ) : Integrable (fun x => N x) μ := by
  refine ⟨(seminorm_continuous N).aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal ?_).mpr h
  exact Filter.Eventually.of_forall fun x => apply_nonneg N x

theorem integrable_dist (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν) :
    Integrable (fun p : E d × E d => N (p.1 - p.2)) (μ.prod ν) := by
  have h1 : Integrable (fun p : E d × E d => N p.1) (μ.prod ν) :=
    (integrable_norm N hμ).comp_fst ν
  have h2 : Integrable (fun p : E d × E d => N p.2) (μ.prod ν) :=
    (integrable_norm N hν).comp_snd μ
  refine (h1.add h2).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact ((seminorm_continuous N).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (apply_nonneg N _)]
    exact map_sub_le_add N p.1 p.2

theorem cutVal_nonneg (N : Seminorm ℝ (E d)) (μ ν : Measure (E d)) (H : Hyp d) :
    0 ≤ cutVal N μ ν H := by
  unfold cutVal
  exact integral_nonneg fun p => apply_nonneg N _

theorem totalDist_nonneg (N : Seminorm ℝ (E d)) (μ ν : Measure (E d)) :
    0 ≤ totalDist N μ ν :=
  integral_nonneg fun p => apply_nonneg N _

theorem cutVal_le_totalDist (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν) (H : Hyp d) :
    cutVal N μ ν H ≤ totalDist N μ ν := by
  unfold cutVal totalDist
  exact setIntegral_le_integral (integrable_dist N hμ hν)
    (Filter.Eventually.of_forall fun p => apply_nonneg N _)

theorem hyp_nonempty (hd : 1 ≤ d) : Nonempty (Hyp d) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
  intro h
  have := congrArg (fun v : E d => v ⟨0, by omega⟩) h
  simp at this

theorem bddAbove_ratio (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν) :
    BddAbove (Set.range fun H : Hyp d => cutVal N μ ν H / totalDist N μ ν) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨H, rfl⟩
  exact div_le_one_of_le₀ (cutVal_le_totalDist N hμ hν H) (totalDist_nonneg N μ ν)

/-- `cutRatio` is antitone in the family, provided the smaller family has a pair with `L > 0`. -/
theorem cutRatio_mono (hd : 1 ≤ d) (N : Seminorm ℝ (E d))
    {F G : Set (Measure (E d) × Measure (E d))} (hFG : F ⊆ G)
    (hne : ∃ p ∈ F, 0 < totalDist N p.1 p.2) : cutRatio N G ≤ cutRatio N F := by
  unfold cutRatio
  obtain ⟨p0, hp0, hL0⟩ := hne
  haveI : Nonempty {p : Measure (E d) × Measure (E d) // p ∈ F ∧ 0 < totalDist N p.1 p.2} :=
    ⟨⟨p0, hp0, hL0⟩⟩
  haveI := hyp_nonempty hd
  refine le_ciInf fun q => ?_
  refine (ciInf_le ⟨0, ?_⟩ (⟨q.1, hFG q.2.1, q.2.2⟩ :
    {p : Measure (E d) × Measure (E d) // p ∈ G ∧ 0 < totalDist N p.1 p.2}))
  rintro _ ⟨r, rfl⟩
  exact Real.iSup_nonneg fun H => div_nonneg (cutVal_nonneg _ _ _ _) (totalDist_nonneg _ _ _)

theorem atoms_eq_empty_of_ac (hd : 1 ≤ d) {μ : Measure (E d)} (h : μ ≪ volume) : atoms μ = ∅ := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  ext x
  simp only [atoms, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact h (measure_singleton x)

theorem nonatomic_of_ac (hd : 1 ≤ d) {μ : Measure (E d)} (h : μ ≪ volume) : nonatomic μ = μ := by
  unfold nonatomic
  rw [atoms_eq_empty_of_ac hd h]
  simp

/-- Two absolutely continuous probability measures with finite first moments and bounded support
form a pair of `Pbc`. -/
theorem mem_Pbc_of (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν)
    (hμac : μ ≪ volume) (hνac : ν ≪ volume)
    (hb : ∃ R : ℝ, μ (Metric.closedBall 0 R)ᶜ = 0 ∧ ν (Metric.closedBall 0 R)ᶜ = 0) :
    (μ, ν) ∈ Pbc d N := by
  refine ⟨⟨⟨⟨inferInstance, inferInstance, hμ, hν⟩, ?_, ?_, ?_⟩, hb⟩, hμac, hνac⟩
  · change Disjoint (atoms μ) (atoms ν)
    rw [atoms_eq_empty_of_ac hd hμac]; exact Set.empty_disjoint _
  · change AffGenPos d (atoms μ ∪ atoms ν)
    rw [atoms_eq_empty_of_ac hd hμac, atoms_eq_empty_of_ac hd hνac, Set.union_empty]
    intro t ht _
    have : t = ∅ := by
      rw [← Finset.coe_eq_empty]
      exact Set.subset_empty_iff.mp ht
    subst this
    haveI : IsEmpty ((∅ : Finset (E d)) : Set (E d)) := by simp
    exact affineIndependent_of_subsingleton ℝ _
  · intro H
    change nonatomic μ H.set = 0 ∧ nonatomic ν H.set = 0
    rw [nonatomic_of_ac hd hμac, nonatomic_of_ac hd hνac]
    exact ⟨hμac (volume_hyp H), hνac (volume_hyp H)⟩

theorem finiteFirstMoment_of_bounded (N : Seminorm ℝ (E d)) {μ : Measure (E d)}
    [IsFiniteMeasure μ] {R : ℝ} (h : μ (Metric.closedBall 0 R)ᶜ = 0) : FiniteFirstMoment N μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E d) R).exists_bound_of_continuousOn
    (seminorm_continuous N).continuousOn
  unfold FiniteFirstMoment
  have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (N x) ≤ ENNReal.ofReal C := by
    have : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : E d) R := ae_iff.mpr h
    filter_upwards [this] with x hx
    exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (hC x hx))
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- `𝒫^d_bc` contains a pair with positive total distance (uniform measures on two disjoint balls). -/
theorem Pbc_nonempty (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0) :
    ∃ p ∈ Pbc d N, 0 < totalDist N p.1 p.2 := by
  have hd0 : 0 < d := hd
  set e : E d := EuclideanSpace.single ⟨0, hd0⟩ 3 with he
  have hen : ‖e‖ = 3 := by simp [he]
  set B1 : Set (E d) := Metric.closedBall 0 1 with hB1
  set B2 : Set (E d) := Metric.closedBall e 1 with hB2
  set μ : Measure (E d) := ProbabilityTheory.cond volume B1 with hμdef
  set ν : Measure (E d) := ProbabilityTheory.cond volume B2 with hνdef
  have hB1m : MeasurableSet B1 := measurableSet_closedBall
  have hB2m : MeasurableSet B2 := measurableSet_closedBall
  have hv1 : volume B1 ≠ 0 := (Metric.measure_closedBall_pos volume _ one_pos).ne'
  have hv2 : volume B2 ≠ 0 := (Metric.measure_closedBall_pos volume _ one_pos).ne'
  have hf1 : volume B1 ≠ ⊤ := measure_closedBall_lt_top.ne
  have hf2 : volume B2 ≠ ⊤ := measure_closedBall_lt_top.ne
  haveI : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv1 hf1
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv2 hf2
  have hμac : μ ≪ volume := ProbabilityTheory.cond_absolutelyContinuous
  have hνac : ν ≪ volume := ProbabilityTheory.cond_absolutelyContinuous
  have hsub1 : B1 ⊆ Metric.closedBall 0 4 := Metric.closedBall_subset_closedBall (by norm_num)
  have hsub2 : B2 ⊆ Metric.closedBall 0 4 := by
    apply Metric.closedBall_subset_closedBall'
    rw [dist_zero_right, hen]; norm_num
  have hz : ∀ (B : Set (E d)), B ⊆ Metric.closedBall 0 4 →
      ProbabilityTheory.cond volume B (Metric.closedBall (0 : E d) 4)ᶜ = 0 := by
    intro B hB
    rw [ProbabilityTheory.cond_apply' measurableSet_closedBall.compl]
    have : B ∩ (Metric.closedBall (0 : E d) 4)ᶜ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun x hx => hx.2 (hB hx.1)
    simp [this]
  have hμb := hz B1 hsub1
  have hνb := hz B2 hsub2
  have hμm := finiteFirstMoment_of_bounded N hμb
  have hνm := finiteFirstMoment_of_bounded N hνb
  refine ⟨(μ, ν), mem_Pbc_of hd N hμm hνm hμac hνac ⟨4, hμb, hνb⟩, ?_⟩
  unfold totalDist
  rw [integral_pos_iff_support_of_nonneg (fun p => apply_nonneg N _) (integrable_dist N hμm hνm)]
  have h1 : μ B1 = 1 := by
    rw [hμdef, ProbabilityTheory.cond_apply hB1m, Set.inter_self, ENNReal.inv_mul_cancel hv1 hf1]
  have h2 : ν B2 = 1 := by
    rw [hνdef, ProbabilityTheory.cond_apply hB2m, Set.inter_self, ENNReal.inv_mul_cancel hv2 hf2]
  have hsub : B1 ×ˢ B2 ⊆ Function.support (fun p : E d × E d => N (p.1 - p.2)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Function.mem_support]
    intro h
    have hxy : x = y := sub_eq_zero.mp (hN _ h)
    subst hxy
    rw [hB1, Metric.mem_closedBall, dist_zero_right] at hx
    rw [hB2, Metric.mem_closedBall, dist_eq_norm] at hy
    have := norm_sub_norm_le e x
    rw [norm_sub_rev] at hy
    linarith [hy, hx, hen]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  change 0 < (μ.prod ν) (B1 ×ˢ B2)
  rw [Measure.prod_prod, h1, h2]
  simp

end SepMeasures.Dev.Common
end

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.S12

open SepMeasures.Dev.Common SepMeasures.Supplement

variable {d : ℕ}

/-! ### Points in general position -/

theorem affineSpan_ne_top_of_card_le (hd : 1 ≤ d) (t : Finset (E d)) (ht : t.card ≤ d) :
    affineSpan ℝ (t : Set (E d)) ≠ ⊤ := by
  classical
  intro h
  rcases t.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.coe_empty, AffineSubspace.span_empty] at h
    exact bot_ne_top h
  · have h1 := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (E d) (E d) h
    have hpos := Finset.card_pos.mpr hne
    have h2 := finrank_vectorSpan_image_finset_le ℝ (id : E d → E d) t (n := t.card - 1) (by omega)
    rw [Finset.image_id, h1, finrank_top, finrank_euclideanSpace_fin] at h2
    omega

theorem exists_gp_insert (hd : 1 ≤ d) (S : Finset (E d)) (hS : AffGenPos d (S : Set (E d)))
    (z : E d) (r : ℝ) (hr : 0 < r) :
    ∃ x ∈ Metric.ball z r, x ∉ S ∧ AffGenPos d (insert x (S : Set (E d))) := by
  classical
  set B : Set (E d) := ⋃ t ∈ S.powerset.filter (fun t => t.card ≤ d),
    (affineSpan ℝ (t : Set (E d)) : Set (E d)) with hB
  have hB0 : volume B = 0 := by
    rw [hB]
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_
    intro t ht
    rw [Finset.mem_coe] at ht
    rw [Finset.mem_filter] at ht
    exact Measure.addHaar_affineSubspace volume _ (affineSpan_ne_top_of_card_le hd t ht.2)
  obtain ⟨x, hxb, hxB⟩ : ∃ x ∈ Metric.ball z r, x ∉ B := by
    by_contra h
    push Not at h
    have : volume (Metric.ball z r) = 0 := measure_mono_null h hB0
    exact (Metric.measure_ball_pos volume z hr).ne' this
  have hspan : ∀ t : Finset (E d), t ⊆ S → t.card ≤ d → x ∉ affineSpan ℝ (t : Set (E d)) := by
    intro t ht htc h
    apply hxB
    rw [hB]
    exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, htc⟩, h⟩
  have hxS : x ∉ S := by
    intro h
    refine hspan {x} (by simpa using h) (by simpa using hd) ?_
    exact subset_affineSpan ℝ _ (by simp)
  refine ⟨x, hxb, hxS, ?_⟩
  intro t ht htc
  have herase : t.erase x ⊆ S := by
    intro y hy
    rw [Finset.mem_erase] at hy
    rcases ht hy.2 with h | h
    · exact absurd h hy.1
    · exact h
  by_cases hxt : x ∈ t
  · have hec : (t.erase x).card ≤ d := by
      rw [Finset.card_erase_of_mem hxt]; omega
    have hind := hS (t.erase x) (by exact_mod_cast herase) (by omega)
    set i : (t : Set (E d)) := ⟨x, hxt⟩ with hi
    refine AffineIndependent.affineIndependent_of_notMem_span (i := i) ?_ ?_
    · let f : {y : (t : Set (E d)) // y ≠ i} ↪ ((t.erase x : Finset (E d)) : Set (E d)) :=
        ⟨fun y => ⟨y.1.1, by
            rw [Finset.mem_coe, Finset.mem_erase]
            exact ⟨fun h => y.2 (Subtype.ext h), y.1.2⟩⟩,
          fun a b h => by
            have := congrArg Subtype.val h
            exact Subtype.ext (Subtype.ext this)⟩
      exact hind.comp_embedding f
    · intro h
      refine hspan (t.erase x) herase hec (affineSpan_mono ℝ ?_ h)
      rintro _ ⟨y, hy, rfl⟩
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun h => hy (Subtype.ext h), y.2⟩
  · rw [Finset.erase_eq_of_notMem hxt] at herase
    exact hS t (by exact_mod_cast herase) htc

theorem exists_gp_points (hd : 1 ≤ d) {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → E d)
    (r : ℝ) (hr : 0 < r) :
    ∃ p : ι → E d, (∀ i, p i ∈ Metric.ball (z i) r) ∧ Function.Injective p ∧
      AffGenPos d (Set.range p) := by
  classical
  have key : ∀ s : Finset ι, ∃ p : ι → E d, (∀ i, p i ∈ Metric.ball (z i) r) ∧
      Set.InjOn p s ∧ AffGenPos d (p '' s) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨z, fun i => Metric.mem_ball_self hr, by simp, ?_⟩
      intro t ht _
      have : t = ∅ := by
        rw [← Finset.coe_eq_empty]
        exact Set.subset_empty_iff.mp (by simpa using ht)
      subst this
      haveI : IsEmpty ((∅ : Finset (E d)) : Set (E d)) := by simp
      exact affineIndependent_of_subsingleton ℝ _
    | insert a s ha ih =>
      obtain ⟨p, hp, hinj, hgp⟩ := ih
      have himg : ((s.image p : Finset (E d)) : Set (E d)) = p '' s := Finset.coe_image
      obtain ⟨x, hxb, hxS, hxgp⟩ := exists_gp_insert hd (s.image p) (himg ▸ hgp) (z a) r hr
      have heq : ∀ i ∈ s, Function.update p a x i = p i := fun i hi =>
        Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
      have himg2 : Function.update p a x '' ↑(insert a s) = insert x (p '' s) := by
        rw [Finset.coe_insert, Set.image_insert_eq, Function.update_self,
          Set.image_congr (fun i hi => heq i hi)]
      refine ⟨Function.update p a x, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i = a
        · subst h; rwa [Function.update_self]
        · rw [Function.update_of_ne h]; exact hp i
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using ha)]
        refine ⟨hinj.congr (fun i hi => (heq i hi).symm), ?_⟩
        rw [Function.update_self, Set.image_congr (fun i hi => heq i hi)]
        rwa [← himg, Finset.mem_coe]
      · rw [himg2, ← himg]; exact hxgp
  obtain ⟨p, hp, hinj, hgp⟩ := key Finset.univ
  rw [Finset.coe_univ] at hinj hgp
  rw [Set.image_univ] at hgp
  exact ⟨p, hp, Set.injOn_univ.mp hinj, hgp⟩

/-! ### Equal-weight finite measures -/

noncomputable def disc {α : Type} [Fintype α] (n : ℕ) (x : α → E d) : Measure (E d) :=
  (n : ENNReal)⁻¹ • ∑ a, Measure.dirac (x a)

theorem disc_prob {α : Type} [Fintype α] (n : ℕ) (hn : 1 ≤ n) (hα : Fintype.card α = n)
    (x : α → E d) : IsProbabilityMeasure (disc n x) := by
  refine ⟨?_⟩
  simp only [disc, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, hα, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp; omega) (ENNReal.natCast_ne_top n)

theorem disc_null {α : Type} [Fintype α] (n : ℕ) (x : α → E d) (A : Set (E d))
    (hA : MeasurableSet A) (h : ∀ a, x a ∉ A) : disc n x A = 0 := by
  simp only [disc, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_zero, smul_zero]
  intro a _
  rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem (h a)]

theorem disc_atoms {α : Type} [Fintype α] (n : ℕ) (x : α → E d) :
    atoms (disc n x) = Set.range x := by
  ext z
  constructor
  · intro hz
    by_contra h
    exact hz (disc_null n x {z} (measurableSet_singleton z) fun a ha => h ⟨a, ha⟩)
  · rintro ⟨a, rfl⟩
    change disc n x {x a} ≠ 0
    simp only [disc, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)) ?_
    intro h
    have := (Finset.sum_eq_zero_iff.mp h) a (Finset.mem_univ a)
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)] at this
    exact one_ne_zero this

theorem disc_nonatomic {α : Type} [Fintype α] (n : ℕ) (x : α → E d) :
    nonatomic (disc n x) = 0 := by
  unfold nonatomic
  rw [disc_atoms, Measure.restrict_eq_zero]
  exact disc_null n x _ (Set.finite_range x).measurableSet.compl fun a h => h ⟨a, rfl⟩

theorem disc_ffm {α : Type} [Fintype α] (N : Seminorm ℝ (E d)) (n : ℕ) (hn : 1 ≤ n)
    (hα : Fintype.card α = n) (x : α → E d) : FiniteFirstMoment N (disc n x) := by
  unfold FiniteFirstMoment disc
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  refine ENNReal.mul_lt_top ?_ (ENNReal.sum_lt_top.mpr fun a _ => ?_)
  · rw [lt_top_iff_ne_top, ENNReal.inv_ne_top]
    simp; omega
  · rw [lintegral_dirac]; exact ENNReal.ofReal_lt_top

theorem disc_mem_PN {α β : Type} [Fintype α] [Fintype β] (N : Seminorm ℝ (E d)) (n : ℕ)
    (hn : 1 ≤ n) (hα : Fintype.card α = n) (hβ : Fintype.card β = n) (p : α ⊕ β → E d)
    (hinj : Function.Injective p) (hgp : AffGenPos d (Set.range p)) :
    (disc n (p ∘ Sum.inl), disc n (p ∘ Sum.inr)) ∈ PN d N := by
  classical
  have hi1 : Function.Injective (p ∘ Sum.inl) := hinj.comp Sum.inl_injective
  have hi2 : Function.Injective (p ∘ Sum.inr) := hinj.comp Sum.inr_injective
  have hP : (disc n (p ∘ Sum.inl), disc n (p ∘ Sum.inr)) ∈ P d N := by
    refine ⟨⟨disc_prob n hn hα _, disc_prob n hn hβ _, disc_ffm N n hn hα _,
      disc_ffm N n hn hβ _⟩, ?_, ?_, ?_⟩
    · change Disjoint (atoms (disc n (p ∘ Sum.inl))) (atoms (disc n (p ∘ Sum.inr)))
      rw [disc_atoms, disc_atoms, Set.disjoint_left]
      rintro z ⟨a, rfl⟩ ⟨b, hb⟩
      exact Sum.inr_ne_inl (hinj hb)
    · change AffGenPos d (atoms (disc n (p ∘ Sum.inl)) ∪ atoms (disc n (p ∘ Sum.inr)))
      rw [disc_atoms, disc_atoms]
      have : Set.range (p ∘ Sum.inl) ∪ Set.range (p ∘ Sum.inr) = Set.range p := by
        ext z
        constructor
        · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
          exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
        · rintro ⟨s | s, rfl⟩
          exacts [Or.inl ⟨s, rfl⟩, Or.inr ⟨s, rfl⟩]
      rw [this]; exact hgp
    · intro H
      change nonatomic (disc n (p ∘ Sum.inl)) H.set = 0 ∧ nonatomic (disc n (p ∘ Sum.inr)) H.set = 0
      rw [disc_nonatomic, disc_nonatomic]
      exact ⟨rfl, rfl⟩
  unfold PN
  refine Set.mem_iUnion₂.mpr ⟨n, hn, hP, Finset.univ.image (p ∘ Sum.inl),
    Finset.univ.image (p ∘ Sum.inr), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hi1, Finset.card_univ, hα]
  · rw [Finset.card_image_of_injective _ hi2, Finset.card_univ, hβ]
  · change disc n (p ∘ Sum.inl) = _
    rw [Finset.sum_image (fun a _ b _ h => hi1 h)]; rfl
  · change disc n (p ∘ Sum.inr) = _
    rw [Finset.sum_image (fun a _ b _ h => hi2 h)]; rfl

theorem disc_prod_integral {α β : Type} [Fintype α] [Fintype β] (n : ℕ) (hn : 1 ≤ n)
    (hβ : Fintype.card β = n) (x : α → E d) (y : β → E d) (f : E d × E d → ℝ) :
    ∫ z, f z ∂((disc n x).prod (disc n y)) = (n : ℝ)⁻¹ ^ 2 * ∑ a, ∑ b, f (x a, y b) := by
  classical
  haveI := disc_prob n hn hβ y
  have hc : (n : ENNReal)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]; simp; omega
  have hsum : ∀ (s : Finset α) (μ : Measure (E d)) [SFinite μ],
      (∑ a ∈ s, Measure.dirac (x a)).prod μ = ∑ a ∈ s, (Measure.dirac (x a)).prod μ := by
    intro s μ _
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, ih]
  have hsum2 : ∀ (w : E d) (s : Finset β),
      (Measure.dirac w).prod (∑ b ∈ s, Measure.dirac (y b))
        = ∑ b ∈ s, Measure.dirac (w, y b) := by
    intro w s
    induction s using Finset.induction with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, Measure.prod_add, ih,
        Measure.dirac_prod_dirac]
  have key : (disc n x).prod (disc n y)
      = ((n : ENNReal)⁻¹ * (n : ENNReal)⁻¹) • ∑ a, ∑ b, Measure.dirac (x a, y b) := by
    unfold disc
    haveI : IsFiniteMeasure (∑ b, Measure.dirac (y b)) := ⟨by
      simp only [Measure.coe_finset_sum, Finset.sum_apply, measure_univ]
      exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.one_lt_top⟩
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, hsum]
    simp only [hsum2]
  have hi : ∀ z : E d × E d, Integrable f (Measure.dirac z) := fun z =>
    integrable_dirac (by simp)
  rw [key, integral_smul_measure,
    integral_finsetSum_measure (fun a _ => integrable_finsetSum_measure.mpr fun b _ => hi _),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, ← sq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum_measure (fun b _ => hi _)]
  simp only [integral_dirac]

/-! ### The cell estimate -/

theorem cell_bound (μ ν : Measure (E d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (I n : ℕ) (hn : 1 ≤ n) (m k : Fin I → ℕ) (m' k' : ℕ)
    (hm : ∑ i, m i + m' = n) (hk : ∑ i, k i + k' = n) (hm' : m' ≤ I) (hk' : k' ≤ I)
    (F G : Fin I → Set (E d)) (hF : ∀ i, MeasurableSet (F i)) (hG : ∀ i, MeasurableSet (G i))
    (hFd : Pairwise (Function.onFun Disjoint F)) (hGd : Pairwise (Function.onFun Disjoint G))
    (hmF : ∀ i, (m i : ℝ) ≤ n * μ.real (F i)) (hkG : ∀ i, (k i : ℝ) ≤ n * ν.real (G i))
    (g : ((Σ i, Fin (m i)) ⊕ Fin m') → ((Σ i, Fin (k i)) ⊕ Fin k') → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hg0 : ∀ a b, 0 ≤ g a b) (hgK : ∀ a b, g a b ≤ K)
    (h : E d × E d → ℝ) (hh0 : ∀ z, 0 ≤ h z) (hhi : Integrable h (μ.prod ν))
    (hgh : ∀ i j (s : Fin (m i)) (t : Fin (k j)), ∀ u ∈ F i, ∀ v ∈ G j,
      g (Sum.inl ⟨i, s⟩) (Sum.inl ⟨j, t⟩) ≤ h (u, v)) :
    (n : ℝ)⁻¹ ^ 2 * ∑ a, ∑ b, g a b ≤ (∫ z, h z ∂(μ.prod ν)) + 2 * I * K / n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set A : ℝ := ∑ a : Σ i, Fin (m i), ∑ b : Σ j, Fin (k j), g (Sum.inl a) (Sum.inl b) with hA
  have hsplit : ∑ a, ∑ b, g a b ≤ A + K * (2 * I * n) := by
    have h1 : ∑ a, ∑ b, g a b = A
        + (∑ a : Σ i, Fin (m i), ∑ b : Fin k', g (Sum.inl a) (Sum.inr b))
        + ((∑ a : Fin m', ∑ b : Σ j, Fin (k j), g (Sum.inr a) (Sum.inl b))
        + (∑ a : Fin m', ∑ b : Fin k', g (Sum.inr a) (Sum.inr b))) := by
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, hA]
    have bnd : ∀ (α β : Type) [Fintype α] [Fintype β] (f : α → β → ℝ), (∀ a b, f a b ≤ K) →
        ∑ a, ∑ b, f a b ≤ (Fintype.card α : ℝ) * (Fintype.card β) * K := by
      intro α β _ _ f hf
      refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hf a b).trans
        (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have b1 := bnd _ _ (fun (a : Σ i, Fin (m i)) (b : Fin k') => g (Sum.inl a) (Sum.inr b))
      (fun _ _ => hgK _ _)
    have b2 := bnd _ _ (fun (a : Fin m') (b : Σ j, Fin (k j)) => g (Sum.inr a) (Sum.inl b))
      (fun _ _ => hgK _ _)
    have b3 := bnd _ _ (fun (a : Fin m') (b : Fin k') => g (Sum.inr a) (Sum.inr b))
      (fun _ _ => hgK _ _)
    simp only [Fintype.card_sigma, Fintype.card_fin] at b1 b2 b3
    have em : ((∑ i, m i : ℕ) : ℝ) + m' = n := by exact_mod_cast hm
    have ek : ((∑ i, k i : ℕ) : ℝ) + k' = n := by exact_mod_cast hk
    have hm'r : (m' : ℝ) ≤ I := by exact_mod_cast hm'
    have hk'r : (k' : ℝ) ≤ I := by exact_mod_cast hk'
    set Sm : ℝ := ((∑ i, m i : ℕ) : ℝ)
    set Sk : ℝ := ((∑ i, k i : ℕ) : ℝ)
    have hSk : Sk ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) k']
    have hcount : Sm * k' + (m' * Sk + m' * k') ≤ 2 * I * n := by
      have e1 : Sm * k' + (m' * Sk + m' * k') = n * k' + m' * Sk := by
        rw [← em]; ring
      have e2 : (n:ℝ) * k' ≤ n * I := mul_le_mul_of_nonneg_left hk'r hn0.le
      have e3 : (m':ℝ) * Sk ≤ I * n :=
        mul_le_mul hm'r hSk (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have := mul_le_mul_of_nonneg_left hcount hK
    rw [h1]
    nlinarith
  have hcell : ∀ i j, (n : ℝ)⁻¹ ^ 2 * (∑ s : Fin (m i), ∑ t : Fin (k j),
      g (Sum.inl ⟨i, s⟩) (Sum.inl ⟨j, t⟩)) ≤ ∫ z in F i ×ˢ G j, h z ∂(μ.prod ν) := by
    intro i j
    have hnn : 0 ≤ ∫ z in F i ×ˢ G j, h z ∂(μ.prod ν) := integral_nonneg fun z => hh0 z
    rcases isEmpty_or_nonempty (Fin (m i) × Fin (k j)) with he | hne
    · have : (∑ s : Fin (m i), ∑ t : Fin (k j), g (Sum.inl ⟨i, s⟩) (Sum.inl ⟨j, t⟩)) = 0 := by
        rw [← Fintype.sum_prod_type' (f := fun s t => g (Sum.inl ⟨i, s⟩) (Sum.inl ⟨j, t⟩))]
        exact Fintype.sum_empty _
      rw [this, mul_zero]; exact hnn
    · obtain ⟨q, hq⟩ := Finite.exists_max (fun q : Fin (m i) × Fin (k j) =>
        g (Sum.inl ⟨i, q.1⟩) (Sum.inl ⟨j, q.2⟩))
      set c := g (Sum.inl ⟨i, q.1⟩) (Sum.inl ⟨j, q.2⟩) with hc
      have hc0 : 0 ≤ c := hg0 _ _
      have h1 : (∑ s : Fin (m i), ∑ t : Fin (k j), g (Sum.inl ⟨i, s⟩) (Sum.inl ⟨j, t⟩))
          ≤ (m i : ℝ) * (k j) * c := by
        refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hq (s, t)).trans
          (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
        ring
      have h2 : (n : ℝ)⁻¹ * (m i) ≤ μ.real (F i) := by
        rw [inv_mul_le_iff₀ hn0]; exact hmF i
      have h3 : (n : ℝ)⁻¹ * (k j) ≤ ν.real (G j) := by
        rw [inv_mul_le_iff₀ hn0]; exact hkG j
      have h4 : (μ.prod ν).real (F i ×ˢ G j) * c ≤ ∫ z in F i ×ˢ G j, h z ∂(μ.prod ν) := by
        have := setIntegral_mono_on (μ := μ.prod ν) (s := F i ×ˢ G j) (f := fun _ => c) (g := h)
          (integrable_const c).integrableOn hhi.integrableOn ((hF i).prod (hG j))
          (fun z hz => hgh i j q.1 q.2 z.1 hz.1 z.2 hz.2)
        rwa [setIntegral_const, smul_eq_mul] at this
      rw [measureReal_prod_prod] at h4
      calc _ ≤ (n : ℝ)⁻¹ ^ 2 * ((m i : ℝ) * (k j) * c) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (((n : ℝ)⁻¹ * (m i)) * ((n : ℝ)⁻¹ * (k j))) * c := by ring
        _ ≤ (μ.real (F i) * ν.real (G j)) * c :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h2 h3 (by positivity) measureReal_nonneg) hc0
        _ ≤ _ := h4
  have hAle : (n : ℝ)⁻¹ ^ 2 * A ≤ ∫ z, h z ∂(μ.prod ν) := by
    have e1 : A = ∑ q : Fin I × Fin I, ∑ s : Fin (m q.1), ∑ t : Fin (k q.2),
        g (Sum.inl ⟨q.1, s⟩) (Sum.inl ⟨q.2, t⟩) := by
      rw [hA, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_sigma]
      rw [Finset.sum_comm]
    rw [e1, Finset.mul_sum]
    refine (Finset.sum_le_sum fun q _ => hcell q.1 q.2).trans ?_
    have hdis : Pairwise (Function.onFun Disjoint fun q : Fin I × Fin I => F q.1 ×ˢ G q.2) := by
      intro a b hab
      change Disjoint (F a.1 ×ˢ G a.2) (F b.1 ×ˢ G b.2)
      rw [Set.disjoint_prod]
      by_cases h1 : a.1 = b.1
      · right
        exact hGd fun h2 => hab (Prod.ext h1 h2)
      · left; exact hFd h1
    rw [← integral_iUnion_fintype (fun q : Fin I × Fin I => (hF q.1).prod (hG q.2)) hdis
      (fun _ => hhi.integrableOn)]
    exact setIntegral_le_integral hhi (Filter.Eventually.of_forall hh0)
  have := mul_le_mul_of_nonneg_left hsplit (show 0 ≤ (n : ℝ)⁻¹ ^ 2 by positivity)
  refine this.trans ?_
  rw [mul_add]
  refine add_le_add hAle (le_of_eq ?_)
  have := hn0.ne'
  field_simp

/-! ### Uniformly small strips -/

theorem strip_small (hd : 1 ≤ d) (μ : Measure (E d)) [IsFiniteMeasure μ] (hac : μ ≪ volume)
    (R : ℝ) (hR : 0 < R) (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ H : Hyp d,
      μ.real {x | |inner ℝ H.u x - H.c| ≤ ‖H.u‖ * η} ≤ ε := by
  set f : E d → E d := fun x => R⁻¹ • x with hf
  have hfm : Measurable f := (continuous_const_smul R⁻¹).measurable
  set ρ := μ.map f with hρ
  have hρac : ρ ≪ volume := by
    refine (hac.map hfm).trans ?_
    rw [hf, Measure.map_addHaar_smul volume (inv_ne_zero hR.ne')]
    exact Measure.smul_absolutelyContinuous
  have hρs : ρ {x : E d | ∃ i, x i ∉ Set.Icc (-1 : ℝ) 1} = 0 := by
    have hm : MeasurableSet {x : E d | ∃ i, x i ∉ Set.Icc (-1 : ℝ) 1} := by
      have : {x : E d | ∃ i, x i ∉ Set.Icc (-1 : ℝ) 1}
          = ⋃ i, (fun x : E d => x i) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff]
      rw [this]
      exact MeasurableSet.iUnion fun i =>
        (PiLp.continuous_apply 2 _ i).measurable measurableSet_Icc.compl
    rw [hρ, Measure.map_apply hfm hm]
    refine measure_mono_null ?_ hsupp
    rintro x ⟨i, hi⟩ hx
    apply hi
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 : ‖(f x) i‖ ≤ ‖f x‖ := PiLp.norm_apply_le (f x) i
    have h2 : ‖f x‖ ≤ 1 := by
      rw [hf]
      simp only [norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
      rw [inv_mul_le_iff₀ hR, mul_one]; exact hx
    exact abs_le.mp (h1.trans h2)
  have hna : ∀ H : Hyp d, nonatomic ρ H.set = 0 := by
    intro H
    rw [nonatomic_of_ac hd hρac]
    exact hρac (volume_hyp H)
  obtain ⟨η, hη, h⟩ := SepMeasures.lemma_6_3 d hd ρ hρs hna ε hε
  refine ⟨R * η, mul_pos hR hη, fun H => ?_⟩
  set H' : Hyp d := ⟨H.u, H.c / R, H.hu⟩ with hH'
  have h1 := h H'
  rw [nonatomic_of_ac hd hρac] at h1
  have hsm : MeasurableSet (strip H' η) :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  rw [hρ, Measure.map_apply hfm hsm] at h1
  have hsub : {x | |inner ℝ H.u x - H.c| ≤ ‖H.u‖ * (R * η)} ⊆ f ⁻¹' strip H' η := by
    intro x hx
    rw [Set.mem_setOf_eq] at hx
    have hu0 : 0 < ‖H.u‖ := norm_pos_iff.mpr H.hu
    set t : ℝ := (inner ℝ H.u x - H.c) / ‖H.u‖ ^ 2 with ht
    set y : E d := x - t • H.u with hy
    have hyH : inner ℝ H.u y = H.c := by
      rw [hy, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ht]
      have : ‖H.u‖ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hmem : f y ∈ H'.set := by
      change inner ℝ H.u (R⁻¹ • y) = H.c / R
      rw [inner_smul_right, hyH, inv_mul_eq_div]
    change Metric.infDist (f x) H'.set ≤ η
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    have e1 : dist (f x) (f y) = R⁻¹ * (|inner ℝ H.u x - H.c| / ‖H.u‖) := by
      rw [dist_eq_norm, hf]
      simp only
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
      congr 1
      have : x - y = t • H.u := by rw [hy]; abel
      rw [this, norm_smul, Real.norm_eq_abs, ht, abs_div, abs_of_nonneg (sq_nonneg ‖H.u‖)]
      field_simp
    rw [e1, inv_mul_le_iff₀ hR, div_le_iff₀ hu0]
    linarith
  have h2 := lt_of_le_of_lt (measure_mono hsub) h1
  exact ENNReal.toReal_le_of_le_ofReal hε.le h2.le

/-! ### Lemma 6.6: approximation by equal-weight configurations -/

theorem approx (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (μ ν : Measure (E d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμm : FiniteFirstMoment N μ) (hνm : FiniteFirstMoment N ν)
    (hμac : μ ≪ volume) (hνac : ν ≪ volume) (R : ℝ) (hR : 1 ≤ R)
    (hμs : μ (Metric.closedBall 0 R)ᶜ = 0) (hνs : ν (Metric.closedBall 0 R)ᶜ = 0)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ q ∈ PN d N, totalDist N μ ν - τ ≤ totalDist N q.1 q.2 ∧
      ∀ H : Hyp d, cutVal N q.1 q.2 H ≤ cutVal N μ ν H + τ := by
  classical
  have hR0 : 0 < R := by linarith
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x : E d, N x ≤ M * ‖x‖ :=
    Seminorm.bound_of_continuous_normedSpace N (seminorm_continuous N)
  set K : ℝ := M * (2 * (R + 1)) with hKdef
  have hK0 : 0 < K := by rw [hKdef]; exact mul_pos hM0 (by linarith)
  set ε1 : ℝ := τ / (6 * (K + 1)) with hε1def
  have hε1 : 0 < ε1 := div_pos hτ (by linarith)
  have hKε : K * ε1 ≤ τ / 6 := by
    have : (K + 1) * ε1 = τ / 6 := by
      have : K + 1 ≠ 0 := by linarith
      rw [hε1def]; field_simp
    nlinarith
  obtain ⟨η1, hη1, hs1⟩ := strip_small hd μ hμac R hR0 hμs ε1 hε1
  obtain ⟨η2, hη2, hs2⟩ := strip_small hd ν hνac R hR0 hνs ε1 hε1
  set δ : ℝ := min (min 1 (τ / (12 * M))) (min (η1 / 2) (η2 / 2)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min one_pos (div_pos hτ (by linarith)))
    (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδM : 4 * M * δ ≤ τ / 3 := by
    have h : δ ≤ τ / (12 * M) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  have hδη1 : 2 * δ ≤ η1 := by
    have : δ ≤ η1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδη2 : 2 * δ ≤ η2 := by
    have : δ ≤ η2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  -- the cells
  obtain ⟨t, htsub, htfin, htcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : E d) R) hδ
  set I : ℕ := htfin.toFinset.card with hI
  set z : Fin I → E d := fun i => (htfin.toFinset.equivFin.symm i).1 with hz
  have hzR : ∀ i, ‖z i‖ ≤ R := by
    intro i
    have := htsub (htfin.mem_toFinset.mp (htfin.toFinset.equivFin.symm i).2)
    simpa using this
  set F : Fin I → Set (E d) := fun i => Metric.closedBall 0 R ∩ Metric.ball (z i) δ ∩
    ⋂ j : Fin I, ⋂ (_ : j < i), (Metric.ball (z j) δ)ᶜ with hFdef
  have hFm : ∀ i, MeasurableSet (F i) := fun i =>
    (measurableSet_closedBall.inter measurableSet_ball).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_ball.compl)
  have hFd : Pairwise (Function.onFun Disjoint F) := by
    have key : ∀ i j : Fin I, i < j → Disjoint (F i) (F j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      exact (Set.mem_iInter₂.mp hxj.2 i hij) hxi.1.2
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hFball : ∀ i, ∀ u ∈ F i, ‖u - z i‖ < δ := by
    intro i u hu
    have := hu.1.2
    rwa [Metric.mem_ball, dist_eq_norm] at this
  have hFU : ⋃ i, F i = Metric.closedBall 0 R := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun i x hx => hx.1.1
    · intro x hx
      have hex : ∃ i : Fin I, x ∈ Metric.ball (z i) δ := by
        obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (htcov hx)
        refine ⟨htfin.toFinset.equivFin ⟨w, htfin.mem_toFinset.mpr hw⟩, ?_⟩
        simpa [hz] using hxw
      set S := Finset.univ.filter (fun i : Fin I => x ∈ Metric.ball (z i) δ) with hS
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hmin := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      refine Set.mem_iUnion.mpr ⟨S.min' hSne, ⟨hx, hmin⟩, ?_⟩
      refine Set.mem_iInter₂.mpr fun j hj h => ?_
      have : S.min' hSne ≤ j := S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact absurd hj (not_lt.mpr this)
  have hsum : ∀ (ρ : Measure (E d)) [IsProbabilityMeasure ρ], ρ (Metric.closedBall 0 R)ᶜ = 0 →
      ∑ i, ρ.real (F i) = 1 := by
    intro ρ _ hρ
    rw [← measureReal_iUnion_fintype hFd hFm, hFU]
    have : ρ (Metric.closedBall 0 R) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_closedBall).mp hρ
    simp [measureReal_def, this]
  -- the number of points
  set n : ℕ := ⌈6 * I * K / τ⌉₊ + I + 1 with hndef
  have hn : 1 ≤ n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hbad : 2 * I * K / n ≤ τ / 3 := by
    have h1 : 6 * I * K / τ ≤ (n:ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (show ⌈6 * I * K / τ⌉₊ ≤ n by omega)
    rw [div_le_iff₀ hτ] at h1
    rw [div_le_iff₀ hn0]
    linarith
  have hcount : ∀ (ρ : Measure (E d)) [IsProbabilityMeasure ρ], ρ (Metric.closedBall 0 R)ᶜ = 0 →
      ∃ (m : Fin I → ℕ) (m' : ℕ), ∑ i, m i + m' = n ∧ m' ≤ I ∧
        ∀ i, (m i : ℝ) ≤ n * ρ.real (F i) := by
    intro ρ _ hρ
    set m : Fin I → ℕ := fun i => ⌊(n:ℝ) * ρ.real (F i)⌋₊ with hm
    have hle : ∀ i, (m i : ℝ) ≤ n * ρ.real (F i) := fun i =>
      Nat.floor_le (mul_nonneg hn0.le measureReal_nonneg)
    have htot : ∑ i, (n:ℝ) * ρ.real (F i) = n := by
      rw [← Finset.mul_sum, hsum ρ hρ, mul_one]
    have h1 : ∑ i, m i ≤ n := by
      have : ((∑ i, m i : ℕ) : ℝ) ≤ n := by
        push_cast
        exact (Finset.sum_le_sum fun i _ => hle i).trans htot.le
      exact_mod_cast this
    have h2 : n ≤ ∑ i, m i + I := by
      have : (n:ℝ) ≤ ((∑ i, m i + I : ℕ) : ℝ) := by
        have h3 : ∑ i, (n:ℝ) * ρ.real (F i) ≤ ∑ i, ((m i : ℝ) + 1) :=
          Finset.sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le
        rw [htot, Finset.sum_add_distrib] at h3
        simpa using h3
      exact_mod_cast this
    exact ⟨m, n - ∑ i, m i, by omega, by omega, hle⟩
  obtain ⟨m, m', hm, hm', hmF⟩ := hcount μ hμs
  obtain ⟨k, k', hk, hk', hkF⟩ := hcount ν hνs
  have hαc : Fintype.card ((Σ i, Fin (m i)) ⊕ Fin m') = n := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; exact hm
  have hβc : Fintype.card ((Σ i, Fin (k i)) ⊕ Fin k') = n := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; exact hk
  set cx : (Σ i, Fin (m i)) ⊕ Fin m' → E d := Sum.elim (fun a => z a.1) (fun _ => 0) with hcx
  set cy : (Σ i, Fin (k i)) ⊕ Fin k' → E d := Sum.elim (fun a => z a.1) (fun _ => 0) with hcy
  obtain ⟨p, hpb, hpinj, hpgp⟩ := exists_gp_points hd (Sum.elim cx cy) δ hδ
  set x := p ∘ Sum.inl with hx
  set y := p ∘ Sum.inr with hy
  have hxb : ∀ a, ‖x a - cx a‖ < δ := by
    intro a
    have := hpb (Sum.inl a)
    rwa [Metric.mem_ball, dist_eq_norm] at this
  have hyb : ∀ b, ‖y b - cy b‖ < δ := by
    intro b
    have := hpb (Sum.inr b)
    rwa [Metric.mem_ball, dist_eq_norm] at this
  have hnorm : ∀ w c : E d, ‖w - c‖ < δ → ‖c‖ ≤ R → ‖w‖ ≤ R + 1 := by
    intro w c h1 h2
    have := norm_le_norm_add_norm_sub' w c
    linarith
  have hxR : ∀ a, ‖x a‖ ≤ R + 1 := by
    intro a
    refine hnorm _ _ (hxb a) ?_
    rcases a with a | a
    · exact hzR _
    · simpa [hcx] using hR0.le
  have hyR : ∀ b, ‖y b‖ ≤ R + 1 := by
    intro b
    refine hnorm _ _ (hyb b) ?_
    rcases b with b | b
    · exact hzR _
    · simpa [hcy] using hR0.le
  have hNK : ∀ u v : E d, ‖u‖ ≤ R + 1 → ‖v‖ ≤ R + 1 → N (u - v) ≤ K := by
    intro u v hu hv
    refine (hM _).trans (mul_le_mul_of_nonneg_left ?_ hM0.le)
    have := norm_sub_le u v
    linarith
  have hclose : ∀ (w u c : E d), ‖w - c‖ < δ → ‖u - c‖ < δ → ‖w - u‖ ≤ 2 * δ := by
    intro w u c h1 h2
    have e : w - u = (w - c) - (u - c) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hμν : ∀ᵐ q ∂(μ.prod ν), N (q.1 - q.2) ≤ K := by
    have h1 : ∀ᵐ u ∂μ, u ∈ Metric.closedBall (0 : E d) R := ae_iff.mpr hμs
    have h2 : ∀ᵐ v ∂ν, v ∈ Metric.closedBall (0 : E d) R := ae_iff.mpr hνs
    have h1' : ∀ᵐ q ∂(μ.prod ν), q.1 ∈ Metric.closedBall (0 : E d) R :=
      Measure.quasiMeasurePreserving_fst.ae h1
    have h2' : ∀ᵐ q ∂(μ.prod ν), q.2 ∈ Metric.closedBall (0 : E d) R :=
      Measure.quasiMeasurePreserving_snd.ae h2
    filter_upwards [h1', h2'] with q hq1 hq2
    rw [Metric.mem_closedBall, dist_zero_right] at hq1 hq2
    exact hNK _ _ (by linarith) (by linarith)
  have hint := integrable_dist N hμm hνm
  have hNc : Continuous (fun q : E d × E d => N (q.1 - q.2)) :=
    (seminorm_continuous N).comp (continuous_fst.sub continuous_snd)
  refine ⟨(disc n x, disc n y), disc_mem_PN N n hn hαc hβc p hpinj hpgp, ?_, ?_⟩
  · -- total distance
    set h : E d × E d → ℝ := fun q => max (K - N (q.1 - q.2)) 0 + 4 * M * δ with hh
    have hmaxi : Integrable (fun q : E d × E d => max (K - N (q.1 - q.2)) 0) (μ.prod ν) :=
      ((integrable_const K).sub hint).pos_part
    have hhi : Integrable h (μ.prod ν) := hmaxi.add (integrable_const _)
    have h4 : 0 ≤ 4 * M * δ := by positivity
    have hb := cell_bound μ ν I n hn m k m' k' hm hk hm' hk' F F hFm hFm hFd hFd hmF hkF
      (fun a b => K - N (x a - y b)) K hK0.le
      (fun a b => sub_nonneg.mpr (hNK _ _ (hxR a) (hyR b)))
      (fun a b => sub_le_self _ (apply_nonneg N _)) h
      (fun q => add_nonneg (le_max_right _ _) h4) hhi
      (by
        intro i j s t' u hu v hv
        have h1 : ‖x (Sum.inl ⟨i, s⟩) - u‖ ≤ 2 * δ :=
          hclose _ _ _ (hxb (Sum.inl ⟨i, s⟩)) (hFball i u hu)
        have h2 : ‖y (Sum.inl ⟨j, t'⟩) - v‖ ≤ 2 * δ :=
          hclose _ _ _ (hyb (Sum.inl ⟨j, t'⟩)) (hFball j v hv)
        set a := x (Sum.inl ⟨i, s⟩)
        set b := y (Sum.inl ⟨j, t'⟩)
        have e : u - v = (a - b) - ((a - u) - (b - v)) := by abel
        have h3 : N (u - v) ≤ N (a - b) + (N (a - u) + N (b - v)) := by
          rw [e]
          exact (map_sub_le_add N _ _).trans (by
            have := map_sub_le_add N (a - u) (b - v); linarith)
        have h5 : N (a - u) ≤ M * (2 * δ) := (hM _).trans (mul_le_mul_of_nonneg_left h1 hM0.le)
        have h6 : N (b - v) ≤ M * (2 * δ) := (hM _).trans (mul_le_mul_of_nonneg_left h2 hM0.le)
        have h7 := le_max_left (K - N (u - v)) 0
        simp only [hh]
        linarith)
    have hint_h : ∫ q, h q ∂(μ.prod ν) = K - totalDist N μ ν + 4 * M * δ := by
      have e1 : ∫ q, max (K - N (q.1 - q.2)) 0 ∂(μ.prod ν)
          = ∫ q, (K - N (q.1 - q.2)) ∂(μ.prod ν) := by
        refine integral_congr_ae ?_
        filter_upwards [hμν] with q hq
        exact max_eq_left (sub_nonneg.mpr hq)
      rw [hh, integral_add hmaxi (integrable_const _), e1, integral_sub (integrable_const _) hint]
      simp [totalDist]
    have hLn : totalDist N (disc n x) (disc n y)
        = (n : ℝ)⁻¹ ^ 2 * ∑ a, ∑ b, N (x a - y b) :=
      disc_prod_integral n hn hβc x y _
    have hsumK : (n : ℝ)⁻¹ ^ 2 * ∑ a, ∑ b, (K - N (x a - y b))
        = K - totalDist N (disc n x) (disc n y) := by
      rw [hLn]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hαc, hβc,
        nsmul_eq_mul]
      have := hn0.ne'
      field_simp
    rw [hsumK, hint_h] at hb
    change totalDist N μ ν - τ ≤ totalDist N (disc n x) (disc n y)
    linarith
  · -- cut values
    intro H
    set f : E d × E d → ℝ := fun q => N (q.1 - q.2) with hf
    set A : Set (E d) := {w | |inner ℝ H.u w - H.c| ≤ ‖H.u‖ * (2 * δ)} with hA
    have hAm : MeasurableSet A :=
      (isClosed_le (continuous_abs.comp ((continuous_const.inner continuous_id).sub
        continuous_const)) continuous_const).measurableSet
    set χ : E d → ℝ := A.indicator (fun _ => (1:ℝ)) with hχ
    have hχ0 : ∀ w, 0 ≤ χ w := fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w
    have hχμ : Integrable χ μ := (integrable_const _).indicator hAm
    have hχν : Integrable χ ν := (integrable_const _).indicator hAm
    set h : E d × E d → ℝ := fun q => (Sep H).indicator f q + 4 * M * δ
      + K * (χ q.1 + χ q.2) with hh
    have h4 : 0 ≤ 4 * M * δ := by positivity
    have hfi : Integrable ((Sep H).indicator f) (μ.prod ν) := hint.indicator (measurableSet_Sep H)
    have hχ1 : Integrable (fun q : E d × E d => χ q.1) (μ.prod ν) := hχμ.comp_fst ν
    have hχ2 : Integrable (fun q : E d × E d => χ q.2) (μ.prod ν) := hχν.comp_snd μ
    have i1 : Integrable (fun q => (Sep H).indicator f q + 4 * M * δ) (μ.prod ν) :=
      hfi.add (integrable_const _)
    have i2 : Integrable (fun q : E d × E d => K * (χ q.1 + χ q.2)) (μ.prod ν) :=
      (hχ1.add hχ2).const_mul K
    have hhi : Integrable h (μ.prod ν) := i1.add i2
    have hf0 : ∀ q, 0 ≤ (Sep H).indicator f q := fun q =>
      Set.indicator_nonneg (fun _ _ => apply_nonneg N _) q
    have hfK : ∀ a b, (Sep H).indicator f (x a, y b) ≤ K := by
      intro a b
      refine Set.indicator_apply_le' (fun _ => ?_) (fun _ => hK0.le)
      exact hNK _ _ (hxR a) (hyR b)
    have hb := cell_bound μ ν I n hn m k m' k' hm hk hm' hk' F F hFm hFm hFd hFd hmF hkF
      (fun a b => (Sep H).indicator f (x a, y b)) K hK0.le
      (fun a b => hf0 _) hfK h
      (fun q => add_nonneg (add_nonneg (hf0 q) h4)
        (mul_nonneg hK0.le (add_nonneg (hχ0 _) (hχ0 _)))) hhi
      (by
        intro i j s t' u hu v hv
        have h1 : ‖x (Sum.inl ⟨i, s⟩) - u‖ ≤ 2 * δ :=
          hclose _ _ _ (hxb (Sum.inl ⟨i, s⟩)) (hFball i u hu)
        have h2 : ‖y (Sum.inl ⟨j, t'⟩) - v‖ ≤ 2 * δ :=
          hclose _ _ _ (hyb (Sum.inl ⟨j, t'⟩)) (hFball j v hv)
        by_cases hnear : u ∈ A ∨ v ∈ A
        · have h3 : 1 ≤ χ u + χ v := by
            rcases hnear with hn' | hn'
            · have : χ u = 1 := Set.indicator_of_mem hn' _
              linarith [hχ0 v]
            · have : χ v = 1 := Set.indicator_of_mem hn' _
              linarith [hχ0 u]
          have h5 := mul_le_mul_of_nonneg_left h3 hK0.le
          rw [mul_one] at h5
          have h6 := hfK (Sum.inl ⟨i, s⟩) (Sum.inl ⟨j, t'⟩)
          have h7 := hf0 (u, v)
          simp only [hh]
          linarith
        · rw [not_or] at hnear
          have hside : ∀ w w' : E d, w' ∉ A → ‖w - w'‖ ≤ 2 * δ →
              (H.c < inner ℝ H.u w → H.c < inner ℝ H.u w') ∧
              (inner ℝ H.u w < H.c → inner ℝ H.u w' < H.c) := by
            intro w w' hw' hww
            have e1 : |inner ℝ H.u w - inner ℝ H.u w'| ≤ ‖H.u‖ * (2 * δ) := by
              rw [← inner_sub_right]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left hww (norm_nonneg _))
            have e2 : ‖H.u‖ * (2 * δ) < |inner ℝ H.u w' - H.c| := not_le.mp hw'
            rw [abs_le] at e1
            rcases lt_abs.mp e2 with e3 | e3
            · exact ⟨fun _ => by linarith [e1.1, e1.2], fun h => by linarith [e1.1, e1.2]⟩
            · exact ⟨fun h => by linarith [e1.1, e1.2], fun _ => by linarith [e1.1, e1.2]⟩
          have hsx := hside _ u hnear.1 h1
          have hsy := hside _ v hnear.2 h2
          have hmain : (Sep H).indicator f (x (Sum.inl ⟨i, s⟩), y (Sum.inl ⟨j, t'⟩))
              ≤ (Sep H).indicator f (u, v) + 4 * M * δ := by
            by_cases hsep : (x (Sum.inl ⟨i, s⟩), y (Sum.inl ⟨j, t'⟩)) ∈ Sep H
            · have hsep' : (u, v) ∈ Sep H := by
                rcases hsep with ⟨p1, p2⟩ | ⟨p1, p2⟩
                · exact Or.inl ⟨hsx.1 p1, hsy.2 p2⟩
                · exact Or.inr ⟨hsx.2 p1, hsy.1 p2⟩
              rw [Set.indicator_of_mem hsep, Set.indicator_of_mem hsep']
              change N (x (Sum.inl ⟨i, s⟩) - y (Sum.inl ⟨j, t'⟩)) ≤ N (u - v) + 4 * M * δ
              set a := x (Sum.inl ⟨i, s⟩)
              set b := y (Sum.inl ⟨j, t'⟩)
              have e : a - b = (u - v) + ((a - u) - (b - v)) := by abel
              have h3 : N (a - b) ≤ N (u - v) + (N (a - u) + N (b - v)) := by
                rw [e]
                exact (map_add_le_add N _ _).trans (by
                  have := map_sub_le_add N (a - u) (b - v); linarith)
              have h5 : N (a - u) ≤ M * (2 * δ) :=
                (hM _).trans (mul_le_mul_of_nonneg_left h1 hM0.le)
              have h6 : N (b - v) ≤ M * (2 * δ) :=
                (hM _).trans (mul_le_mul_of_nonneg_left h2 hM0.le)
              linarith
            · rw [Set.indicator_of_notMem hsep]
              exact add_nonneg (hf0 _) h4
          have h8 := mul_nonneg hK0.le (add_nonneg (hχ0 u) (hχ0 v))
          simp only [hh]
          linarith)
    have hint_h : ∫ q, h q ∂(μ.prod ν)
        = cutVal N μ ν H + 4 * M * δ + K * (μ.real A + ν.real A) := by
      have e1 : ∫ q, χ q.1 ∂(μ.prod ν) = μ.real A := by
        rw [integral_fun_fst χ, probReal_univ, one_smul, hχ, integral_indicator_const _ hAm,
          smul_eq_mul, mul_one]
      have e2 : ∫ q, χ q.2 ∂(μ.prod ν) = ν.real A := by
        rw [integral_fun_snd χ, probReal_univ, one_smul, hχ, integral_indicator_const _ hAm,
          smul_eq_mul, mul_one]
      have e3 : ∫ q, (Sep H).indicator f q ∂(μ.prod ν) = cutVal N μ ν H := by
        rw [integral_indicator (measurableSet_Sep H)]; rfl
      rw [hh, integral_add i1 i2, integral_add hfi (integrable_const _), integral_const_mul K,
        integral_add hχ1 hχ2, e1, e2, e3]
      simp
    have hCn : cutVal N (disc n x) (disc n y) H
        = (n : ℝ)⁻¹ ^ 2 * ∑ a, ∑ b, (Sep H).indicator f (x a, y b) := by
      rw [← disc_prod_integral n hn hβc x y, integral_indicator (measurableSet_Sep H)]
      rfl
    rw [← hCn, hint_h] at hb
    have hA1 : μ.real A ≤ ε1 := by
      refine (measureReal_mono ?_).trans (hs1 H)
      exact fun w (hw : w ∈ A) => le_trans hw (mul_le_mul_of_nonneg_left hδη1 (norm_nonneg _))
    have hA2 : ν.real A ≤ ε1 := by
      refine (measureReal_mono ?_).trans (hs2 H)
      exact fun w (hw : w ∈ A) => le_trans hw (mul_le_mul_of_nonneg_left hδη2 (norm_nonneg _))
    have hA3 := mul_le_mul_of_nonneg_left (add_le_add hA1 hA2) hK0.le
    change cutVal N (disc n x) (disc n y) H ≤ cutVal N μ ν H + τ
    linarith

/-! ### Lemma 6.7 -/

theorem approx_Pbc (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (p : Measure (E d) × Measure (E d))
    (hp : p ∈ Pbc d N) (τ : ℝ) (hτ : 0 < τ) :
    ∃ q ∈ PN d N, totalDist N p.1 p.2 - τ ≤ totalDist N q.1 q.2 ∧
      ∀ H : Hyp d, cutVal N q.1 q.2 H ≤ cutVal N p.1 p.2 H + τ := by
  obtain ⟨⟨⟨⟨h1, h2, h3, h4⟩, _⟩, R, hR1, hR2⟩, hac1, hac2⟩ := hp
  have hsub : (Metric.closedBall (0 : E d) (max R 1))ᶜ ⊆ (Metric.closedBall 0 R)ᶜ :=
    Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (le_max_left _ _))
  exact approx hd N p.1 p.2 h3 h4 hac1 hac2 (max R 1) (le_max_right _ _)
    (measure_mono_null hsub hR1) (measure_mono_null hsub hR2) τ hτ

theorem PN_nonempty (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0) :
    ∃ p ∈ PN d N, 0 < totalDist N p.1 p.2 := by
  obtain ⟨p, hp, hL⟩ := Pbc_nonempty hd N hN
  obtain ⟨q, hq, hLq, _⟩ := approx_Pbc hd N p hp (totalDist N p.1 p.2 / 2) (half_pos hL)
  exact ⟨q, hq, by linarith⟩

theorem PN_subset_P (N : Seminorm ℝ (E d)) : PN d N ⊆ P d N := by
  intro p hp
  obtain ⟨n, _, h⟩ := Set.mem_iUnion₂.mp hp
  exact h.1

theorem PN_le_Pbc (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0) :
    cutRatio N (PN d N) ≤ cutRatio N (Pbc d N) := by
  obtain ⟨p0, hp0, hL0⟩ := Pbc_nonempty hd N hN
  haveI : Nonempty {p : Measure (E d) × Measure (E d) // p ∈ Pbc d N ∧ 0 < totalDist N p.1 p.2} :=
    ⟨⟨p0, hp0, hL0⟩⟩
  haveI := hyp_nonempty hd
  conv_rhs => unfold cutRatio
  refine le_ciInf fun ⟨p, hp, hL⟩ => ?_
  set L := totalDist N p.1 p.2 with hLdef
  haveI : IsProbabilityMeasure p.1 := hp.1.1.1.1
  haveI : IsProbabilityMeasure p.2 := hp.1.1.1.2.1
  have hm1 : FiniteFirstMoment N p.1 := hp.1.1.1.2.2.1
  have hm2 : FiniteFirstMoment N p.2 := hp.1.1.1.2.2.2
  change cutRatio N (PN d N) ≤ ⨆ H : Hyp d, cutVal N p.1 p.2 H / L
  set S := ⨆ H : Hyp d, cutVal N p.1 p.2 H / L with hS
  have hS0 : 0 ≤ S :=
    Real.iSup_nonneg fun H => div_nonneg (cutVal_nonneg _ _ _ _) (totalDist_nonneg _ _ _)
  have hS1 : S ≤ 1 := ciSup_le fun H =>
    div_le_one_of_le₀ (cutVal_le_totalDist N hm1 hm2 H) (totalDist_nonneg N _ _)
  have hSH : ∀ H : Hyp d, cutVal N p.1 p.2 H ≤ S * L := by
    intro H
    have := le_ciSup (bddAbove_ratio N hm1 hm2) H
    rw [← hLdef, ← hS] at this
    rwa [div_le_iff₀ hL] at this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set τ : ℝ := ε * L / (2 + ε) with hτdef
  have hτ : 0 < τ := div_pos (mul_pos hε hL) (by linarith)
  have hτeq : τ * (2 + ε) = ε * L := by
    have : 2 + ε ≠ 0 := by linarith
    rw [hτdef]; field_simp
  have hτL : τ < L := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 + ε by linarith)
    nlinarith
  obtain ⟨q, hq, hLq, hCq⟩ := approx_Pbc hd N p hp τ hτ
  rw [← hLdef] at hLq
  have hLqpos : 0 < totalDist N q.1 q.2 := by linarith
  unfold cutRatio
  refine le_trans (ciInf_le ⟨0, ?_⟩ (⟨q, hq, hLqpos⟩ :
    {z : Measure (E d) × Measure (E d) // z ∈ PN d N ∧ 0 < totalDist N z.1 z.2})) ?_
  · rintro _ ⟨r, rfl⟩
    exact Real.iSup_nonneg fun H => div_nonneg (cutVal_nonneg _ _ _ _) (totalDist_nonneg _ _ _)
  · refine ciSup_le fun H => ?_
    change cutVal N q.1 q.2 H / totalDist N q.1 q.2 ≤ _
    rw [div_le_iff₀ hLqpos]
    have h1 := hCq H
    have h2 := hSH H
    have h3 := mul_le_mul_of_nonneg_left hLq (show 0 ≤ S + ε by linarith)
    have h4 := mul_le_mul_of_nonneg_left hS1 hτ.le
    nlinarith

end SepMeasures.Dev.S12

namespace SepMeasures

namespace Supplement

theorem chk_theorem_1_2 (d : ℕ) (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0) :
    cutRatio N (P d N) = cutRatio N (Pb d N) ∧
    cutRatio N (Pb d N) = cutRatio N (Pbc d N) ∧
    cutRatio N (Pbc d N) = cutRatio N (PN d N) := by
  have hbc := SepMeasures.Dev.Common.Pbc_nonempty hd N hN
  have hb : ∃ p ∈ Pb d N, 0 < totalDist N p.1 p.2 := by
    obtain ⟨p, hp, hL⟩ := hbc
    exact ⟨p, hp.1, hL⟩
  have h1 : cutRatio N (P d N) = cutRatio N (Pb d N) :=
    le_antisymm (SepMeasures.Dev.Common.cutRatio_mono hd N (fun p hp => hp.1) hb)
      (SepMeasures.lemma_6_1 d hd N hN)
  have h2 : cutRatio N (Pb d N) = cutRatio N (Pbc d N) :=
    le_antisymm (SepMeasures.Dev.Common.cutRatio_mono hd N (fun p hp => hp.1) hbc)
      (SepMeasures.lemma_6_2 d hd N hN)
  refine ⟨h1, h2, le_antisymm ?_ (Dev.S12.PN_le_Pbc hd N hN)⟩
  rw [← h2, ← h1]
  exact SepMeasures.Dev.Common.cutRatio_mono hd N (Dev.S12.PN_subset_P N)
    (Dev.S12.PN_nonempty hd N hN)

end Supplement

end SepMeasures
end

theorem solution : type_of% @SepMeasures.Supplement.chk_theorem_1_2 := @SepMeasures.Supplement.chk_theorem_1_2
