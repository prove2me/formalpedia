-- Prove2me | solution 1 for BorsukRetracts.isAE_convex_normed
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:11:13.05353+00:00
-- url     : https://prove2.me/submissions/6b178af0-c204-4282-ad82-7f7a393ac571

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

theorem solution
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
