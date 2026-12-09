-- Prove2me | solution 1 for PoincareFormalization.exists_smooth_structure_three
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-09T13:20:19.900539+00:00
-- url     : https://prove2.me/submissions/172f3dc2-d7b0-4338-9002-c5ff480eab14
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_52.hex_7c.Thm_PoincareFormalization_exists_diffeomorph_approx_homeomorph_three

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace SmoothStructureAux

/-- **Gluing a chart.** Let `φ` be a chart of `M` with values in `ℝ³`, `O ⊆ source φ` open, and
`g : O ≃ₜ φ(O)` a homeomorphism which is close to `φ`, with error at most half the distance from
`φ x` to any point outside `φ(O)`. Then the map equal to `g` on `O` and to `φ` on
`source φ \ O` is again a chart with the same source and target as `φ`. -/
theorem exists_glued_chart {M : Type*} [TopologicalSpace M]
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    {O : Set M} (hOo : IsOpen O) (hOs : O ⊆ φ.source) (g : O ≃ₜ (φ '' O))
    (hg : ∀ (x : O), ∀ z ∉ φ '' O,
      dist (g x : EuclideanSpace ℝ (Fin 3)) (φ x) ≤ dist (φ x) z / 2) :
    ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), ψ.source = φ.source ∧
      ψ.target = φ.target ∧ (∀ x (hx : x ∈ O), ψ x = g ⟨x, hx⟩) ∧
      (∀ y (hy : y ∈ φ '' O), ψ.symm y = g.symm ⟨y, hy⟩) := by
  classical
  have hVo : IsOpen (φ '' O) := φ.isOpen_image_of_subset_source hOo hOs
  have hVT : (φ '' O) ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hOs hx)
  have hmemV : ∀ x ∈ φ.source, φ x ∈ (φ '' O) → x ∈ O := by
    rintro x hx ⟨x', hx', hxx'⟩
    rwa [← φ.injOn (hOs hx') hx hxx']
  have hmemO : ∀ y ∈ φ.target, φ.symm y ∈ O → y ∈ (φ '' O) := fun y hy hyO =>
    ⟨φ.symm y, hyO, φ.right_inv hy⟩
  let F : M → EuclideanSpace ℝ (Fin 3) := fun x =>
    if hx : x ∈ O then (g ⟨x, hx⟩ : EuclideanSpace ℝ (Fin 3)) else φ x
  let G : EuclideanSpace ℝ (Fin 3) → M := fun y =>
    if hy : y ∈ (φ '' O) then (g.symm ⟨y, hy⟩ : M) else φ.symm y
  have hFO : ∀ x (hx : x ∈ O), F x = g ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hFn : ∀ x, x ∉ O → F x = φ x := fun x hx => dif_neg hx
  have hGV : ∀ y (hy : y ∈ (φ '' O)), G y = g.symm ⟨y, hy⟩ := fun y hy => dif_pos hy
  have hGn : ∀ y, y ∉ (φ '' O) → G y = φ.symm y := fun y hy => dif_neg hy
  have map_source : ∀ x ∈ φ.source, F x ∈ φ.target := by
    intro x hx
    by_cases hxO : x ∈ O
    · rw [hFO x hxO]
      exact hVT (g ⟨x, hxO⟩).2
    · rw [hFn x hxO]
      exact φ.map_source hx
  have map_target : ∀ y ∈ φ.target, G y ∈ φ.source := by
    intro y hy
    by_cases hyV : y ∈ (φ '' O)
    · rw [hGV y hyV]
      exact hOs (g.symm ⟨y, hyV⟩).2
    · rw [hGn y hyV]
      exact φ.map_target hy
  have left_inv : ∀ x ∈ φ.source, G (F x) = x := by
    intro x hx
    by_cases hxO : x ∈ O
    · rw [hFO x hxO, hGV _ (g ⟨x, hxO⟩).2]
      simp
    · rw [hFn x hxO, hGn _ (fun h => hxO (hmemV x hx h)), φ.left_inv hx]
  have right_inv : ∀ y ∈ φ.target, F (G y) = y := by
    intro y hy
    by_cases hyV : y ∈ (φ '' O)
    · rw [hGV y hyV, hFO _ (g.symm ⟨y, hyV⟩).2]
      simp
    · rw [hGn y hyV, hFn _ (fun h => hyV (hmemO y hy (by simpa [hGn y hyV] using h))),
        φ.right_inv hy]
  -- Quantitative control near points where the new chart coincides with `φ`.
  have boundF : ∀ x₀ ∈ φ.source, x₀ ∉ O → ∀ x ∈ φ.source,
      dist (F x) (F x₀) ≤ 2 * dist (φ x) (φ x₀) := by
    intro x₀ hx₀ hx₀O x _
    have hz : φ x₀ ∉ (φ '' O) := fun h => hx₀O (hmemV x₀ hx₀ h)
    rw [hFn x₀ hx₀O]
    by_cases hxO : x ∈ O
    · rw [hFO x hxO]
      have h1 := hg ⟨x, hxO⟩ (φ x₀) hz
      have h2 := dist_triangle ((g ⟨x, hxO⟩ : EuclideanSpace ℝ (Fin 3))) (φ x) (φ x₀)
      have h3 := dist_nonneg (x := φ x) (y := φ x₀)
      simp only at h1
      linarith
    · rw [hFn x hxO]
      linarith [dist_nonneg (x := φ x) (y := φ x₀)]
  have boundG : ∀ y₀ ∈ φ.target, y₀ ∉ (φ '' O) → ∀ y ∈ φ.target,
      dist (φ (G y)) y₀ ≤ 2 * dist y y₀ := by
    intro y₀ _ hy₀V y hy
    by_cases hyV : y ∈ (φ '' O)
    · rw [hGV y hyV]
      have h1 := hg (g.symm ⟨y, hyV⟩) y₀ hy₀V
      rw [Homeomorph.apply_symm_apply] at h1
      have h2 := dist_triangle (φ (g.symm ⟨y, hyV⟩ : M)) y y₀
      rw [dist_comm] at h1
      linarith
    · rw [hGn y hyV, φ.right_inv hy]
      linarith [dist_nonneg (x := y) (y := y₀)]
  have contF : ContinuousOn F φ.source := by
    intro x₀ hx₀
    by_cases hx₀O : x₀ ∈ O
    · have hcont : ContinuousOn F O := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : O.domRestrict F = fun x : O => (g x : EuclideanSpace ℝ (Fin 3)) := by
          funext x
          exact hFO x x.2
        rw [this]
        exact continuous_subtype_val.comp g.continuous
      exact (hcont.continuousAt (hOo.mem_nhds hx₀O)).continuousWithinAt
    · have hφ : Tendsto (fun x => dist (φ x) (φ x₀)) (𝓝[φ.source] x₀) (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 (φ.continuousOn x₀ hx₀).tendsto
      rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
        (by simpa using hφ.const_mul 2)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact boundF x₀ hx₀ hx₀O x hx
  have contG : ContinuousOn G φ.target := by
    intro y₀ hy₀
    by_cases hy₀V : y₀ ∈ (φ '' O)
    · have hcont : ContinuousOn G (φ '' O) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (φ '' O).domRestrict G = fun y : (φ '' O) => (g.symm y : M) := by
          funext y
          exact hGV y y.2
        rw [this]
        exact continuous_subtype_val.comp g.symm.continuous
      exact (hcont.continuousAt (hVo.mem_nhds hy₀V)).continuousWithinAt
    · have hK : Tendsto (fun y => φ (G y)) (𝓝[φ.target] y₀) (𝓝[φ.target] y₀) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · rw [tendsto_iff_dist_tendsto_zero]
          have h0 : Tendsto (fun y => dist y y₀) (𝓝[φ.target] y₀) (𝓝 0) :=
            tendsto_iff_dist_tendsto_zero.1 (tendsto_id.mono_left nhdsWithin_le_nhds)
          refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
            (by simpa using h0.const_mul 2)
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact boundG y₀ hy₀ hy₀V y hy
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact φ.map_source (map_target y hy)
      have hsymm := (φ.continuousOn_symm y₀ hy₀).tendsto.comp hK
      rw [ContinuousWithinAt, hGn y₀ hy₀V]
      refine hsymm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact φ.left_inv (map_target y hy)
  let ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := F
      invFun := G
      source := φ.source
      target := φ.target
      map_source' := map_source
      map_target' := map_target
      left_inv' := left_inv
      right_inv' := right_inv
      open_source := φ.open_source
      open_target := φ.open_target
      continuousOn_toFun := contF
      continuousOn_invFun := contG }
  exact ⟨ψ, rfl, rfl, hFO, hGV⟩

/-- Transition maps read through the model `𝓡 3` are the plain transition maps. -/
theorem contDiffOn_model_iff
    (f : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    ContDiffOn ℝ ∞ ((𝓡 3) ∘ f ∘ (𝓡 3).symm) ((𝓡 3).symm ⁻¹' f.source ∩ range (𝓡 3)) ↔
      ContDiffOn ℝ ∞ f f.source := by
  simp

/-- The charts of a partial atlas `A`, restricted to an open set `O` covered by their sources. -/
@[instance_reducible]
noncomputable def restrChartedSpace {M : Type*} [TopologicalSpace M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))))
    (O : TopologicalSpace.Opens M) (hne : Nonempty O)
    (hcov : ∀ x : O, ∃ e ∈ A, (x : M) ∈ e.source) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) O where
  atlas := (fun e => e.subtypeRestr hne) '' A
  chartAt x := (Classical.choose (hcov x)).subtypeRestr hne
  mem_chart_source x := ⟨trivial, (Classical.choose_spec (hcov x)).2⟩
  chart_mem_atlas x := ⟨_, (Classical.choose_spec (hcov x)).1, rfl⟩

/-- If the charts of `A` are pairwise smoothly compatible, their restrictions to `O` form a
smooth atlas of `O`. -/
theorem restrChartedSpace_isManifold {M : Type*} [TopologicalSpace M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))))
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source)
    (O : TopologicalSpace.Opens M) (hne : Nonempty O)
    (hcov : ∀ x : O, ∃ e ∈ A, (x : M) ∈ e.source) :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡 3) ∞ O _ (restrChartedSpace A O hne hcov) := by
  let _ := restrChartedSpace A O hne hcov
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  rw [contDiffOn_model_iff]
  refine ((hA e he e' he').mono ?_).congr ?_
  · rintro y ⟨hy1, hy2⟩
    have hsymm := e.subtypeRestr_symm_apply hne hy1
    refine ⟨e.subtypeRestr_target_subset hne hy1, ?_⟩
    have hy2' : (((e.subtypeRestr hne).symm y : O) : M) ∈ e'.source := hy2.2
    simp only [Function.comp_apply] at hsymm
    rw [hsymm] at hy2'
    exact hy2'
  · rintro y ⟨hy1, -⟩
    have hsymm := e.subtypeRestr_symm_apply hne hy1
    simp only [Function.comp_apply] at hsymm
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, hsymm]

/-- **The key step.** Given pairwise smoothly compatible charts `A` and an arbitrary chart `φ`,
`φ` can be modified on the part of its source covered by `A` into a chart `ψ` with the same
source that is smoothly compatible with every chart of `A`. -/
theorem exists_compatible_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))))
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) :
    ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), ψ.source = φ.source ∧
      ∀ e ∈ A, ContDiffOn ℝ ∞ (e.symm ≫ₕ ψ) (e.symm ≫ₕ ψ).source ∧
        ContDiffOn ℝ ∞ (ψ.symm ≫ₕ e) (ψ.symm ≫ₕ e).source := by
  classical
  have heW : ∀ e ∈ A, e.source ⊆ ⋃ e ∈ A, e.source := fun e he =>
    subset_biUnion_of_mem (u := fun e => e.source) he
  have hWo : IsOpen (⋃ e ∈ A, e.source) := isOpen_biUnion fun e _ => e.open_source
  have hOo : IsOpen ((⋃ e ∈ A, e.source) ∩ φ.source) := hWo.inter φ.open_source
  have hOs : (⋃ e ∈ A, e.source) ∩ φ.source ⊆ φ.source := inter_subset_right
  have hOe : ∀ e ∈ A, ∀ x ∈ e.source, x ∈ φ.source → x ∈ (⋃ e ∈ A, e.source) ∩ φ.source :=
    fun e he x hx hx' => ⟨heW e he hx, hx'⟩
  rcases ((⋃ e ∈ A, e.source) ∩ φ.source).eq_empty_or_nonempty with hOemp | hOne
  · -- `φ` does not meet the charts of `A`: keep it.
    refine ⟨φ, rfl, fun e he => ⟨?_, ?_⟩⟩
    · have : (e.symm ≫ₕ φ).source = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        have := hOe e he _ (e.map_target hy.1) hy.2
        rw [hOemp] at this
        exact this
      rw [this]
      exact contDiffOn_empty
    · have : (φ.symm ≫ₕ e).source = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        have := hOe e he _ hy.2 (φ.map_target hy.1)
        rw [hOemp] at this
        exact this
      rw [this]
      exact contDiffOn_empty
  -- The overlap `O` carries the smooth structure given by `A`.
  set O : Set M := (⋃ e ∈ A, e.source) ∩ φ.source with hO
  let O' : TopologicalSpace.Opens M := ⟨O, hOo⟩
  have hne : Nonempty O' := hOne.to_subtype
  have hcov : ∀ x : O', ∃ e ∈ A, (x : M) ∈ e.source := by
    intro x
    have hx : (x : M) ∈ ⋃ e ∈ A, e.source := x.2.1
    simpa only [mem_iUnion, exists_prop] using hx
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) O' := restrChartedSpace A O' hne hcov
  have : IsManifold (𝓡 3) ∞ O' := restrChartedSpace_isManifold A hA O' hne hcov
  -- `φ` maps it homeomorphically onto the open set `V = φ(O) ⊆ ℝ³`.
  have hVo : IsOpen (φ '' O) := φ.isOpen_image_of_subset_source hOo hOs
  let V' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨φ '' O, hVo⟩
  let h : O' ≃ₜ V' := φ.homeomorphOfImageSubsetSource hOs rfl
  -- Error allowed: half the distance to the complement of `V`.
  let ε : O' → ℝ := fun x =>
    if ((φ '' O)ᶜ).Nonempty then infDist (φ x) (φ '' O)ᶜ / 2 else 1
  have hεc : Continuous ε := by
    by_cases hc : ((φ '' O)ᶜ).Nonempty
    · simp only [ε, hc, if_true]
      exact ((continuous_infDist_pt _).comp
        (φ.continuousOn.comp_continuous continuous_subtype_val fun x => hOs x.2)).div_const 2
    · simp only [ε, hc, if_false]
      exact continuous_const
  have hεpos : ∀ x, 0 < ε x := by
    intro x
    by_cases hc : ((φ '' O)ᶜ).Nonempty
    · simp only [ε, hc, if_true]
      have hmem : φ x ∉ closure (φ '' O)ᶜ := by
        rw [hVo.isClosed_compl.closure_eq]
        exact fun hx => hx ⟨x, x.2, rfl⟩
      have := (infDist_pos_iff_notMem_closure hc).1 hmem
      linarith
    · simp only [ε, hc, if_false]
      exact one_pos
  -- The neighbourhood of the diagonal of `V` defined by the error `ε`.
  let U : Set (V' × V') :=
    {p | dist (p.1 : EuclideanSpace ℝ (Fin 3)) (p.2 : EuclideanSpace ℝ (Fin 3)) < ε (h.symm p.1)}
  have hU : U ∈ 𝓝ˢ (Set.diagonal V') := by
    have hUo : IsOpen U :=
      isOpen_lt ((continuous_subtype_val.comp continuous_fst).dist
        (continuous_subtype_val.comp continuous_snd)) (hεc.comp (h.symm.continuous.comp
          continuous_fst))
    refine hUo.mem_nhdsSet.2 ?_
    rintro ⟨y, y'⟩ hyy
    obtain rfl : y = y' := hyy
    show dist (y : EuclideanSpace ℝ (Fin 3)) y < ε (h.symm y)
    rw [dist_self]
    exact hεpos _
  -- Approximate `h` by a diffeomorphism `g` (the imported approximation theorem).
  obtain ⟨g, hg⟩ :=
    PoincareFormalization.exists_diffeomorph_approx_homeomorph_three O' V' h U hU
  have hbound : ∀ (x : O), ∀ z ∉ φ '' O,
      dist (g x : EuclideanSpace ℝ (Fin 3)) (φ x) ≤ dist (φ x) z / 2 := by
    intro x z hz
    have hc : ((φ '' O)ᶜ).Nonempty := ⟨z, hz⟩
    have h1 : dist ((h x : V') : EuclideanSpace ℝ (Fin 3)) ((g x : V') : EuclideanSpace ℝ (Fin 3))
        < ε (h.symm (h x)) := hg x
    rw [h.symm_apply_apply] at h1
    simp only [ε, hc, if_true] at h1
    have h3 : infDist (φ x) (φ '' O)ᶜ ≤ dist (φ x) z := infDist_le_dist_of_mem hz
    have h2 : ((h x : V') : EuclideanSpace ℝ (Fin 3)) = φ x := rfl
    rw [h2, dist_comm] at h1
    linarith
  -- Glue `g` into `φ`.
  obtain ⟨ψ, hψs, hψt, hψO, hψV⟩ :=
    exists_glued_chart φ hOo hOs (g.toHomeomorph : O ≃ₜ (φ '' O)) hbound
  refine ⟨ψ, hψs, fun e he => ⟨?_, ?_⟩⟩
  · -- `e.symm ≫ₕ ψ = g ∘ (e restricted to O).symm` is smooth.
    have hfA : e.subtypeRestr hne ∈ atlas (EuclideanSpace ℝ (Fin 3)) O' := ⟨e, he, rfl⟩
    have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (fun y => ((g ((e.subtypeRestr hne).symm y) : V') : EuclideanSpace ℝ (Fin 3)))
        (e.subtypeRestr hne).target :=
      (contMDiff_subtype_val.comp g.contMDiff).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hfA))
    have hcd := hsm.contDiffOn
    have key : ∀ y ∈ (e.symm ≫ₕ ψ).source, ∃ hxO : e.symm y ∈ O,
        y ∈ (e.subtypeRestr hne).target ∧ (e.subtypeRestr hne).symm y = ⟨e.symm y, hxO⟩ := by
      rintro y ⟨hy1, hy2⟩
      have hy2' : e.symm y ∈ φ.source := by
        have : e.symm y ∈ ψ.source := hy2
        rwa [hψs] at this
      have hxO : e.symm y ∈ O := hOe e he _ (e.map_target hy1) hy2'
      have hyT : y ∈ (e.subtypeRestr hne).target := by
        have := e.map_subtype_source hne (s := O') (x := ⟨e.symm y, hxO⟩) (e.map_target hy1)
        simpa [e.right_inv hy1] using this
      refine ⟨hxO, hyT, Subtype.ext ?_⟩
      simpa only [Function.comp_apply] using e.subtypeRestr_symm_apply hne hyT
    refine (hcd.mono fun y hy => (key y hy).2.1).congr fun y hy => ?_
    obtain ⟨hxO, -, hsy⟩ := key y hy
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsy]
    exact hψO _ hxO
  · -- `ψ.symm ≫ₕ e = (e restricted to O) ∘ g.symm` is smooth.
    have hfA : e.subtypeRestr hne ∈ atlas (EuclideanSpace ℝ (Fin 3)) O' := ⟨e, he, rfl⟩
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hy1' : y ∈ φ.target := hψt ▸ hy1
    have hxs : ψ.symm y ∈ e.source := hy2
    have hxφ : ψ.symm y ∈ φ.source := hψs ▸ ψ.map_target hy1
    have hxO : ψ.symm y ∈ O := hOe e he _ hxs hxφ
    have hyV : y ∈ φ '' O := by
      have h1 : ψ (ψ.symm y) = y := ψ.right_inv hy1
      rw [hψO _ hxO] at h1
      rw [← h1]
      exact (g ⟨ψ.symm y, hxO⟩).2
    -- smoothness at `y` of the map on `V`
    have hfun : (fun z : V' => (ψ.symm ≫ₕ e) (z : EuclideanSpace ℝ (Fin 3))) =
        (e.subtypeRestr hne) ∘ g.symm := by
      funext z
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]
      rw [hψV _ z.2]
      rfl
    have hat : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z : V' => (ψ.symm ≫ₕ e) (z : EuclideanSpace ℝ (Fin 3)))
        (⟨y, hyV⟩ : V') := by
      rw [hfun]
      refine ContMDiffAt.comp (⟨y, hyV⟩ : V') ?_ g.symm.contMDiff.contMDiffAt
      refine contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hfA) ?_
      have : ((g.symm ⟨y, hyV⟩ : O') : M) = ψ.symm y := (hψV y hyV).symm
      refine ⟨trivial, ?_⟩
      show ((g.symm ⟨y, hyV⟩ : O') : M) ∈ e.source
      rw [this]
      exact hxs
    exact (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 hat)).contDiffWithinAt

end SmoothStructureAux

open SmoothStructureAux in
theorem solution (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 3) ∞ M _ cs := by
  classical
  -- Zorn: a maximal family of pairwise smoothly compatible charts.
  let S : Set (Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))) :=
    {A | ∀ e ∈ A, ∀ e' ∈ A, ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source}
  obtain ⟨A, hAmax⟩ := zorn_subset S (by
    intro c hcS hc
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    rintro e ⟨s, hs, hes⟩ e' ⟨s', hs', hes'⟩
    rcases hc.total hs hs' with hss | hss
    · exact hcS hs' e (hss hes) e' hes'
    · exact hcS hs e hes e' (hss hes'))
  have hA : ∀ e ∈ A, ∀ e' ∈ A, ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := hAmax.1
  -- A maximal family covers `M`: otherwise adjoin a modified chart at an uncovered point.
  have hcov : ∀ x : M, ∃ e ∈ A, x ∈ e.source := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨ψ, hψs, hψ⟩ := exists_compatible_chart A hA (chartAt (EuclideanSpace ℝ (Fin 3)) x)
    have hxψ : x ∈ ψ.source := hψs ▸ mem_chart_source _ x
    have hins : insert ψ A ∈ S := by
      intro e he e' he'
      rcases he with he | he <;> rcases he' with he' | he'
      · rw [he, he']
        exact contDiffOn_id.congr fun y hy => ψ.right_inv hy.1
      · rw [he]
        exact (hψ e' he').2
      · rw [he']
        exact (hψ e he).1
      · exact hA e he e' he'
    exact hx ψ (hAmax.2 hins (subset_insert ψ A) (mem_insert ψ A)) hxψ
  -- The resulting smooth atlas.
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    { atlas := A
      chartAt := fun x => Classical.choose (hcov x)
      mem_chart_source := fun x => (Classical.choose_spec (hcov x)).2
      chart_mem_atlas := fun x => (Classical.choose_spec (hcov x)).1 }
  refine ⟨cs, @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡 3) ∞ M _ cs ?_⟩
  intro e e' he he'
  rw [contDiffOn_model_iff]
  exact hA e he e' he'
