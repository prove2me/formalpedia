-- Prove2me | solution 1 for BorsukRetracts.isAR_of_isANR_contractible
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:25:37.07526+00:00
-- url     : https://prove2.me/submissions/3f773ee7-0402-44df-a235-5b8f9883ba9d

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib

universe u v

open BorsukRetracts

theorem dug
    {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set X} (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (f : C(A, E)) :
    ∃ F : C(X, E), (∀ a : A, F a = f a) ∧
      Set.range F ⊆ convexHull ℝ (Set.range f) := by
  classical
  obtain ⟨hXm, hXt⟩ := hX
  letI : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  -- the open complement as a space
  let Ω : Set X := Aᶜ
  have hΩ : IsOpen Ω := hA_closed.isOpen_compl
  have hpos : ∀ x : Ω, 0 < Metric.infDist (x : X) A := fun x =>
    (hA_closed.notMem_iff_infDist_pos hA_ne).mp x.2
  -- radii and the cover
  let r : Ω → ℝ := fun x => Metric.infDist (x : X) A
  let U : Ω → Set Ω := fun i => {y | dist (y : X) (i : X) < r i / 4}
  have hUo : ∀ i, IsOpen (U i) := by
    intro i
    exact isOpen_lt ((continuous_subtype_val).dist continuous_const) continuous_const
  have hUc : (Set.univ : Set Ω) ⊆ ⋃ i, U i := by
    intro y _
    refine Set.mem_iUnion.2 ⟨y, ?_⟩
    show dist (y : X) (y : X) < r y / 4
    simp only [dist_self]
    have := hpos y
    positivity
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo hUc
  -- chosen points of A
  have hchoose : ∀ i : Ω, ∃ a ∈ A, dist (i : X) a < 2 * r i := by
    intro i
    have := hpos i
    exact (Metric.infDist_lt_iff hA_ne).1 (by simp only [r]; linarith)
  choose a ha hda using hchoose
  let F₀ : Ω → E := fun y => ∑ᶠ i, ρ i y • f ⟨a i, ha i⟩
  have hF₀c : Continuous F₀ := by
    exact ρ.continuous_finsum_smul (fun i x _ => continuousAt_const)
  -- key estimate
  have hkey : ∀ (i : Ω) (y : Ω), ρ i y ≠ 0 → ∀ b ∈ A, dist (a i) b ≤ 4 * dist (y : X) b := by
    intro i y h b hb
    have hy : dist (y : X) (i : X) < r i / 4 :=
      hρ i (subset_tsupport _ (Function.mem_support.2 h))
    have h1 : r i ≤ Metric.infDist (y : X) A + dist (i : X) (y : X) :=
      Metric.infDist_le_infDist_add_dist
    have h2 : Metric.infDist (y : X) A ≤ dist (y : X) b := Metric.infDist_le_dist_of_mem hb
    have h3 := hda i
    have t1 := dist_triangle (a i) (i : X) b
    have t2 := dist_triangle (i : X) (y : X) b
    rw [dist_comm (a i) (i : X)] at t1
    have e := dist_comm (i : X) (y : X)
    linarith
  have hF₀hull : ∀ y : Ω, F₀ y ∈ convexHull ℝ (Set.range f) := by
    intro y
    exact ρ.finsum_smul_mem_convex (g := fun i _ => f ⟨a i, ha i⟩) (Set.mem_univ y)
      (fun i _ => subset_convexHull ℝ (Set.range f) (Set.mem_range_self _))
      (convex_convexHull ℝ _)
  let F : X → E := fun x => if h : x ∈ A then f ⟨x, h⟩ else F₀ ⟨x, h⟩
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ A
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hfδ⟩ := Metric.continuous_iff.1 f.continuous ⟨x, hx⟩ (ε / 2) (by linarith)
      refine ⟨δ / 4, by linarith, ?_⟩
      intro y hy
      have hFx : F x = f ⟨x, hx⟩ := by simp [F, hx]
      rw [hFx]
      by_cases hyA : y ∈ A
      · have hFy : F y = f ⟨y, hyA⟩ := by simp [F, hyA]
        rw [hFy]
        have : dist (⟨y, hyA⟩ : A) ⟨x, hx⟩ < δ := by
          rw [Subtype.dist_eq]; linarith
        linarith [hfδ _ this]
      · have hFy : F y = F₀ ⟨y, hyA⟩ := by simp [F, hyA]
        rw [hFy]
        have hmem : F₀ ⟨y, hyA⟩ ∈ Metric.closedBall (f ⟨x, hx⟩) (ε / 2) := by
          refine ρ.finsum_smul_mem_convex (g := fun i _ => f ⟨a i, ha i⟩) (Set.mem_univ _)
            ?_ (convex_closedBall _ _)
          intro i hi
          have h4 := hkey i ⟨y, hyA⟩ hi x hx
          have : dist (⟨a i, ha i⟩ : A) ⟨x, hx⟩ < δ := by
            rw [Subtype.dist_eq]; simp only at h4 ⊢; linarith
          exact Metric.mem_closedBall.2 (hfδ _ this).le
        have := Metric.mem_closedBall.1 hmem
        linarith
    · have hcont : ContinuousOn F Ω := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : Ω.domRestrict F = F₀ := by
          funext y
          show F y = F₀ y
          have hy : (y : X) ∉ A := y.2
          simp only [F, hy, dite_false]
        rw [this]
        exact hF₀c
      exact hcont.continuousAt (hΩ.mem_nhds hx)
  refine ⟨⟨F, hFc⟩, ?_, ?_⟩
  · intro b
    simp [F, b.2]
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ A
    · simp only [ContinuousMap.coe_mk, F, hx, dite_true]
      exact subset_convexHull ℝ _ ⟨_, rfl⟩
    · simp only [ContinuousMap.coe_mk, F, hx, dite_false]
      exact hF₀hull _

theorem isAE_convex
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty) :
    IsAE ClassMetrizable.{u} C := by
  intro X _ hX A hA f
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · obtain ⟨c, hc⟩ := hC_ne
    refine ⟨ContinuousMap.const X ⟨c, hc⟩, ?_⟩
    intro a
    exact absurd a.2 (by simp [hAe])
  · let f' : C(A, E) := (ContinuousMap.mk Subtype.val continuous_subtype_val).comp f
    obtain ⟨F, hF, hFr⟩ := dug hX hA hAne f'
    have hsub : Set.range f' ⊆ C := by
      rintro _ ⟨a, rfl⟩
      exact (f a).2
    have hin : ∀ x, F x ∈ C := fun x =>
      (convexHull_min hsub hC_conv) (hFr ⟨x, rfl⟩)
    refine ⟨⟨fun x => ⟨F x, hin x⟩, F.continuous.subtype_mk _⟩, ?_⟩
    intro a
    apply Subtype.ext
    simp [hF a, f']

/-- The embedding `y ↦ d(y, ·) - d(y₀, ·)` into bounded continuous functions. -/
noncomputable def emb {Y : Type u} [MetricSpace Y] (y₀ y : Y) : BoundedContinuousFunction Y ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => dist y z - dist y₀ z)
    (by fun_prop) (dist y y₀) (fun z => by
      rw [Real.norm_eq_abs]; exact abs_dist_sub_le y y₀ z)

lemma emb_apply {Y : Type u} [MetricSpace Y] (y₀ y z : Y) :
    emb y₀ y z = dist y z - dist y₀ z := rfl

lemma emb_isometry {Y : Type u} [MetricSpace Y] (y₀ : Y) : Isometry (emb y₀) := by
  refine Isometry.of_dist_eq fun x y => le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun z => ?_
    rw [emb_apply, emb_apply, Real.dist_eq]
    have := abs_dist_sub_le x y z
    rwa [show dist x z - dist y₀ z - (dist y z - dist y₀ z) = dist x z - dist y z by ring]
  · have := BoundedContinuousFunction.dist_coe_le_dist (f := emb y₀ x) (g := emb y₀ y) y
    rw [emb_apply, emb_apply, Real.dist_eq] at this
    simp only [dist_self] at this
    have h2 := le_abs_self (dist x y - dist y₀ y - (0 - dist y₀ y))
    linarith

/-- A point of the convex hull is controlled by finitely many points of `Y`. -/
lemma hull_near {Y : Type u} [MetricSpace Y] (y₀ : Y) {c : BoundedContinuousFunction Y ℝ}
    (hc : c ∈ convexHull ℝ (Set.range (emb y₀))) :
    ∃ t : Finset Y, ∀ x : Y, ∃ y ∈ t, dist y x ≤ dist c (emb y₀ x) := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hc
  obtain ⟨ι, _, w, z, hw, hw1, hz, hcz⟩ := hc
  choose p hp using hz
  refine ⟨Finset.univ.image p, fun x => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ i, dist c (emb y₀ x) < dist (p i) x := fun i =>
    hcon _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have hval : c x - emb y₀ x x = ∑ i, w i * dist (p i) x := by
    have h1 : c x = ∑ i, w i * (dist (p i) x - dist y₀ x) := by
      rw [← hcz]
      simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply,
        BoundedContinuousFunction.coe_smul, smul_eq_mul, ← hp, emb_apply]
    rw [h1, emb_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, dist_self]
    ring
  have hle : ∑ i, w i * dist (p i) x ≤ dist c (emb y₀ x) := by
    rw [← hval]
    refine (le_abs_self _).trans ?_
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist x
  have hge : dist c (emb y₀ x) < ∑ i, w i * dist (p i) x := by
    have h0 : dist c (emb y₀ x) = ∑ i, w i * dist c (emb y₀ x) := by
      rw [← Finset.sum_mul, hw1, one_mul]
    rw [h0]
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < w i := by
      by_contra h
      push_neg at h
      have : ∑ i, w i ≤ 0 := Finset.sum_nonpos h
      linarith
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (hw i))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hlt i) hi⟩
  exact absurd hle (not_le.2 hge)

/-- Wojdysławski: `Y` is closed in the convex hull of its image. -/
lemma closure_inter_hull {Y : Type u} [MetricSpace Y] (y₀ : Y) {c : BoundedContinuousFunction Y ℝ}
    (hc : c ∈ convexHull ℝ (Set.range (emb y₀))) (hcl : c ∈ closure (Set.range (emb y₀))) :
    c ∈ Set.range (emb y₀) := by
  classical
  obtain ⟨t, ht⟩ := hull_near y₀ hc
  have hfin : IsClosed (emb y₀ '' (t : Set Y)) := (t.finite_toSet.image _).isClosed
  have : c ∈ closure (emb y₀ '' (t : Set Y)) := by
    rw [Metric.mem_closure_iff] at hcl ⊢
    intro ε hε
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hcl (ε / 2) (by linarith)
    obtain ⟨y, hy, hyx⟩ := ht x
    refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
    have h1 := dist_triangle c (emb y₀ x) (emb y₀ y)
    rw [(emb_isometry y₀).dist_eq, dist_comm x y] at h1
    linarith
  rw [hfin.closure_eq] at this
  exact Set.image_subset_range _ _ this

/-- Every metrizable space embeds as a closed subset of a convex set in a normed space. -/
lemma exists_closed_embedding {Y : Type u} [TopologicalSpace Y] (hY : ClassMetrizable Y)
    (hne : Nonempty Y) :
    ∃ C : Set (BoundedContinuousFunction Y ℝ), Convex ℝ C ∧ C.Nonempty ∧
      ∃ e : Y → C, Topology.IsClosedEmbedding e := by
  obtain ⟨_, _⟩ := hY
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨y₀⟩ := hne
  have hin : ∀ y, emb y₀ y ∈ convexHull ℝ (Set.range (emb y₀)) := fun y =>
    subset_convexHull ℝ _ ⟨y, rfl⟩
  refine ⟨convexHull ℝ (Set.range (emb y₀)), convex_convexHull ℝ _, ⟨_, hin y₀⟩,
    fun y => ⟨emb y₀ y, hin y⟩, ?_⟩
  have hiso : Isometry (fun y => (⟨emb y₀ y, hin y⟩ : convexHull ℝ (Set.range (emb y₀)))) :=
    fun a b => emb_isometry y₀ a b
  refine ⟨hiso.isEmbedding, ?_⟩
  have : Set.range (fun y => (⟨emb y₀ y, hin y⟩ : convexHull ℝ (Set.range (emb y₀))))
      = Subtype.val ⁻¹' closure (Set.range (emb y₀)) := by
    ext c
    constructor
    · rintro ⟨y, rfl⟩
      exact subset_closure ⟨y, rfl⟩
    · intro h
      obtain ⟨y, hy⟩ := closure_inter_hull y₀ c.2 h
      exact ⟨y, Subtype.ext hy⟩
  rw [this]
  exact isClosed_closure.preimage continuous_subtype_val

lemma classMetrizable_of_metric (Z : Type u) [MetricSpace Z] : ClassMetrizable Z :=
  ⟨inferInstance, inferInstance⟩

/-- `ANR(𝔐) ⇒ ANE(𝔐)`. -/
theorem isANE_of_isANR' {Y : Type u} [TopologicalSpace Y] (hY : IsANR ClassMetrizable.{u} Y) :
    IsANE ClassMetrizable.{u} Y := by
  intro X _ hX A hA f
  rcases isEmpty_or_nonempty Y with hE | hne
  · have hAe : ∀ x, x ∉ A := fun x hx => hE.elim (f ⟨x, hx⟩)
    exact ⟨∅, isOpen_empty, fun x hx => (hAe x hx).elim,
      ⟨fun x => x.2.elim, continuous_of_const fun x => x.2.elim⟩, fun a => (hAe a a.2).elim⟩
  obtain ⟨C, hCc, hCn, e, he⟩ := exists_closed_embedding hY.1 hne
  obtain ⟨N, hN, hsub, r, hr⟩ := hY.2 C (classMetrizable_of_metric C) e he
  obtain ⟨G, hG⟩ := isAE_convex.{u} hCc hCn X hX A hA ((⟨e, he.continuous⟩ : C(Y, C)).comp f)
  let e' : Y ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
  have hAU : A ⊆ G ⁻¹' N := by
    intro a ha
    have := hG ⟨a, ha⟩
    simp only at this
    show G a ∈ N
    rw [this]
    exact hsub ⟨_, rfl⟩
  refine ⟨G ⁻¹' N, hN.preimage G.continuous, hAU,
    ⟨fun x => e'.symm (r ⟨G x.1, x.2⟩), ?_⟩, ?_⟩
  · exact e'.symm.continuous.comp (r.continuous.comp
      ((G.continuous.comp continuous_subtype_val).subtype_mk _))
  · intro a
    have h1 : G a = e (f a) := hG a
    have h2 : r ⟨G a, hAU a.2⟩ = ⟨e (f a), ⟨_, rfl⟩⟩ := by
      have := hr ⟨e (f a), ⟨_, rfl⟩⟩
      rw [← this]
      congr 1
      exact Subtype.ext h1
    show e'.symm (r ⟨G a, hAU a.2⟩) = f a
    rw [h2]
    exact e'.symm_apply_apply (f a)

theorem isAR_of_isAE_aux {Y : Type u} [TopologicalSpace Y]
    (hYm : ClassMetrizable Y) (hY : IsAE ClassMetrizable.{u} Y) :
    IsAR ClassMetrizable.{u} Y := by
  refine ⟨hYm, ?_⟩
  intro X _ hX e he
  let e' : Y ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
  obtain ⟨F, hF⟩ := hY X hX (Set.range e) he.isClosed_range ⟨e'.symm, e'.symm.continuous⟩
  refine ⟨(⟨e', e'.continuous⟩ : C(Y, Set.range e)).comp F, ?_⟩
  intro a
  change e' (F a) = a
  rw [hF]
  exact e'.apply_symm_apply a


theorem solution {X : Type u} [TopologicalSpace X]
    (hX : IsANR ClassMetrizable.{u} X) (hC : ContractibleSpace X) :
    IsAR ClassMetrizable.{u} X := by
  have hXm : ClassMetrizable X := hX.1
  have hANE := isANE_of_isANR' hX
  obtain ⟨c, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).1 hC
  refine isAR_of_isAE_aux hXm ?_
  intro Z _ hZ A hA f
  obtain ⟨U, hUo, hAU, F, hF⟩ := hANE Z hZ A hA f
  obtain ⟨hZm, hZt⟩ := id hZ
  letI : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  obtain ⟨W, hWo, hAW, hWU⟩ := normal_exists_closure_subset hA hUo hAU
  obtain ⟨ψ, hψ0, hψ1, hψI⟩ := exists_continuous_zero_one_of_isClosed hA hWo.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.mpr hAW)
  let ψI : Z → unitInterval := fun z => ⟨ψ z, hψI z⟩
  have hψIc : Continuous ψI := ψ.continuous.subtype_mk _
  classical
  let G : Z → X := fun z => if h : z ∈ U then H (ψI z, F ⟨z, h⟩) else c
  have hG1 : ∀ z (h : z ∈ U), z ∉ W → G z = c := by
    intro z h hz
    have : ψI z = 1 := Subtype.ext (hψ1 (show z ∈ Wᶜ from hz))
    simp only [G, dif_pos h, this]
    exact H.apply_one _
  have hcont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ U
    · have hc : ContinuousOn G U := by
        rw [continuousOn_iff_continuous_restrict]
        have : U.domRestrict G = fun q : U => H (ψI q.1, F q) := by
          funext q; show G q.1 = _; simp only [G, dif_pos q.2]
        rw [this]
        exact H.continuous.comp ((hψIc.comp continuous_subtype_val).prodMk F.continuous)
      exact hc.continuousAt (hUo.mem_nhds hz)
    · have hzc : z ∉ closure W := fun h => hz (hWU h)
      have hev : G =ᶠ[nhds z] fun _ => c := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzc] with w hw
        have hwW : w ∉ W := fun h => hw (subset_closure h)
        by_cases hwU : w ∈ U
        · exact hG1 w hwU hwW
        · simp [G, hwU]
      exact (continuousAt_const).congr hev.symm
  refine ⟨⟨G, hcont⟩, ?_⟩
  intro a
  have hψa : ψI a.1 = 0 := Subtype.ext (hψ0 a.2)
  show G a.1 = f a
  simp only [G, dif_pos (hAU a.2), hψa]
  rw [H.apply_zero]
  exact hF a
