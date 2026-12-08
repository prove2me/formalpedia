-- Prove2me | solution 1 for GarrettFA.isQuasiComplete_testFunction
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-08T10:30:15.616663+00:00
-- url     : https://prove2.me/submissions/89f31e68-2d5d-4cf4-8aa4-8a8f27507206

import Definitions.hex_30.hex_a6.Def_GarrettFA_IsQuasiComplete

open Distributions Filter Topology BoundedContinuousFunction TopologicalSpace Set

namespace GarrettFA.TestFunctionQC

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Help instance synthesis for bounded continuous functions valued in multilinear maps. -/
noncomputable local instance instSNG (i : ℕ) :
    SeminormedAddCommGroup (E →ᵇ (E [×i]→L[ℝ] ℂ)) := inferInstance
noncomputable local instance instNSR (i : ℕ) :
    NormedSpace ℝ (E →ᵇ (E [×i]→L[ℝ] ℂ)) := inferInstance
noncomputable local instance instNSC (i : ℕ) :
    NormedSpace ℂ (E →ᵇ (E [×i]→L[ℝ] ℂ)) := inferInstance

/-- A test function, viewed in the space of test functions supported in its own topological
support. -/
noncomputable def toK (f : 𝓓((⊤ : Opens E), ℂ)) :
    𝓓_{(⟨tsupport f, f.hasCompactSupport⟩ : Compacts E)}(E, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset f.contDiff subset_closure

/-- The `i`-th iterated derivative, as a continuous linear map from test functions to bounded
continuous functions. -/
noncomputable def derivCLM (i : ℕ) :
    𝓓((⊤ : Opens E), ℂ) →L[ℂ] (E →ᵇ (E [×i]→L[ℝ] ℂ)) :=
  TestFunction.limitCLM ℂ (fun f => ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ i (toK f))
    (fun K _ => (ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ i :
      𝓓_{K}(E, ℂ) →L[ℂ] (E →ᵇ (E [×i]→L[ℝ] ℂ))))
    (fun K hK f => by
      ext x : 1
      rw [ContDiffMapSupportedIn.structureMapCLM_top_apply,
        ContDiffMapSupportedIn.structureMapCLM_top_apply]
      rfl)

lemma derivCLM_apply (i : ℕ) (f : 𝓓((⊤ : Opens E), ℂ)) (x : E) :
    derivCLM i f x = iteratedFDeriv ℝ i f x := by
  show ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ i (toK f) x = _
  rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
  rfl

omit [NormedSpace ℝ E] in
/-- A compactly supported function vanishes outside some ball. -/
lemma exists_eq_zero_of_lt_norm (g : E → ℂ) (hg : HasCompactSupport g) :
    ∃ r : ℝ, ∀ y : E, r < ‖y‖ → g y = 0 := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hg.isCompact.isBounded
  refine ⟨r, fun y hy => image_eq_zero_of_notMem_tsupport fun hy' => ?_⟩
  exact absurd (hr y hy') (not_le.2 hy)

/-- **Bounded sets of test functions have a common support.** -/
theorem exists_support_bound_of_isVonNBounded {B : Set 𝓓((⊤ : Opens E), ℂ)}
    (hB : Bornology.IsVonNBounded ℂ B) : ∃ R : ℝ, ∀ f ∈ B, ∀ x : E, R < ‖x‖ → f x = 0 := by
  by_contra! h
  choose f hfB x hx hfx using fun k : ℕ => h k
  -- the coefficient sequence attached to a function
  let a : (E → ℂ) → ℕ → ℂ := fun g k => ((k : ℂ) / f k (x k)) * g (x k)
  have key : ∀ (g : E → ℂ) (r : ℝ), (∀ y, r < ‖y‖ → g y = 0) → ∀ M : ℝ, (∀ y, ‖g y‖ ≤ M) →
      ∀ k, ‖a g k‖ ≤ (∑ j ∈ Finset.range (⌈r⌉₊ + 1), ‖(j : ℂ) / f j (x j)‖) * M := by
    intro g r hg M hM k
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    by_cases hk : k < ⌈r⌉₊ + 1
    · simp only [a, norm_mul]
      refine mul_le_mul ?_ (hM _) (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      exact Finset.single_le_sum (f := fun j : ℕ => ‖(j : ℂ) / f j (x j)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hk)
    · have hrk : r < (k : ℝ) := Nat.lt_of_ceil_lt (by omega)
      have : g (x k) = 0 := hg _ (hrk.trans (hx k))
      simp only [a, this, mul_zero, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hM0
  have hbdd : ∀ g : 𝓓((⊤ : Opens E), ℂ), ∃ C, ∀ k, ‖a g k‖ ≤ C := by
    intro g
    obtain ⟨r, hr⟩ := exists_eq_zero_of_lt_norm g g.hasCompactSupport
    exact ⟨_, key g r hr _ fun y =>
      BoundedContinuousFunction.norm_coe_le_norm (TestFunction.toBoundedContinuousFunctionCLM ℂ g) y⟩
  let A : 𝓓((⊤ : Opens E), ℂ) → (ℕ →ᵇ ℂ) := fun g =>
    ofNormedAddCommGroupDiscrete (a g) (hbdd g).choose (hbdd g).choose_spec
  have hA : ∀ g k, A g k = a g k := fun _ _ => rfl
  let T : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] (ℕ →ᵇ ℂ) :=
    TestFunction.mkCLM ℂ A
      (fun g₁ g₂ => by ext k; simp [hA, a, mul_add])
      (fun c g => by ext k; simp [hA, a]; ring)
      (fun K hK => by
        obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 K.isCompact.isBounded
        let C := ∑ j ∈ Finset.range (⌈r⌉₊ + 1), ‖(j : ℂ) / f j (x j)‖
        have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
        let L := ContDiffMapSupportedIn.mkCLMtoNormedSpace ℂ (A ∘ TestFunction.ofSupportedIn hK)
          (fun g₁ g₂ => by ext k; simp [hA, a, mul_add])
          (fun c g => by ext k; simp [hA, a]; ring)
          ⟨{0}, C, hC, fun g => by
            rw [Finset.sup_singleton]
            refine (BoundedContinuousFunction.norm_le
              (mul_nonneg hC (apply_nonneg _ _))).2 fun k => ?_
            simp only [Function.comp_apply, hA]
            refine key _ r (fun y hy => ?_) _ (fun y => ?_) k
            · rw [TestFunction.coe_ofSupportedIn]
              exact g.zero_on_compl fun hyK => absurd (hr y hyK) (not_le.2 hy)
            · rw [TestFunction.coe_ofSupportedIn]
              exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ⟩
        exact L.continuous)
  have hTB := hB.image T
  rw [NormedSpace.isVonNBounded_iff] at hTB
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hTB
  set k : ℕ := ⌈M⌉₊ + 1 with hk
  have h1 : ‖T (f k)‖ ≤ M := hM _ ⟨f k, hfB k, rfl⟩
  have h2 : ‖T (f k) k‖ ≤ ‖T (f k)‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
  have h3 : T (f k) k = (k : ℂ) := by
    change a (f k) k = _
    simp only [a]
    field_simp [hfx k]
  rw [h3, Complex.norm_natCast] at h2
  have h4 : M < (k : ℝ) := Nat.lt_of_ceil_lt (by omega)
  linarith

/-- A continuous linear image of a Cauchy net in a complete normed space converges. -/
lemma exists_tendsto_of_cauchy {I : Type} [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    {W : Type*} [NormedAddCommGroup W] [CompleteSpace W]
    (Φ : 𝓓((⊤ : Opens E), ℂ) → W) (hΦ : Continuous Φ) (hΦ0 : Φ 0 = 0)
    (hΦs : ∀ a b, Φ (a - b) = Φ a - Φ b) (v : I → 𝓓((⊤ : Opens E), ℂ))
    (hc : ∀ N ∈ 𝓝 (0 : 𝓓((⊤ : Opens E), ℂ)), ∃ i₀ : I, ∀ i ≥ i₀, ∀ j ≥ i₀, v i - v j ∈ N) :
    ∃ b : W, Tendsto (fun i => Φ (v i)) atTop (𝓝 b) := by
  have hcau : Cauchy (map (fun i => Φ (v i)) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hN : Φ ⁻¹' Metric.ball 0 ε ∈ 𝓝 (0 : 𝓓((⊤ : Opens E), ℂ)) := by
      have := hΦ.tendsto 0
      rw [hΦ0] at this
      exact this (Metric.ball_mem_nhds 0 hε)
    obtain ⟨i₀, hi₀⟩ := hc _ hN
    refine ⟨(fun i => Φ (v i)) '' Ici i₀, ?_, ?_⟩
    · rw [mem_map]
      exact mem_of_superset (mem_atTop i₀) fun i hi => ⟨i, hi, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      have := hi₀ i hi j hj
      simpa [dist_eq_norm, ← hΦs] using this
  obtain ⟨b, hb⟩ := cauchy_iff_exists_le_nhds.1 hcau
  exact ⟨b, hb⟩

theorem isQuasiComplete [ProperSpace E] : IsQuasiComplete ℂ 𝓓((⊤ : Opens E), ℂ) := by
  intro I _ _ v hbdd hc
  obtain ⟨R, hR⟩ := exists_support_bound_of_isVonNBounded hbdd
  have hR' : ∀ j x, R < ‖x‖ → v j x = 0 := fun j x hx => hR _ ⟨j, rfl⟩ x hx
  have : Nonempty I := by
    obtain ⟨i₀, -⟩ := hc univ univ_mem
    exact ⟨i₀⟩
  choose b hb using fun i : ℕ => exists_tendsto_of_cauchy (derivCLM (E := E) i)
    (derivCLM i).continuous (derivCLM i).map_zero (fun a b => (derivCLM i).map_sub a b) v hc
  have hU : ∀ i, TendstoUniformly (fun j => iteratedFDeriv ℝ i (v j)) (b i) atTop := by
    intro i
    have e : (fun j => iteratedFDeriv ℝ i (v j)) = fun j => ⇑(derivCLM i (v j)) :=
      funext fun j => funext fun x => (derivCLM_apply i (v j) x).symm
    rw [e]
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hb i)
  let h : E → ℂ := fun x => b 0 x 0
  have hpt : ∀ x, Tendsto (fun j => v j x) atTop (𝓝 (h x)) := by
    intro x
    have := ((hU 0).tendsto_at x)
    have hc0 : Continuous fun m : (E [×0]→L[ℝ] ℂ) => m 0 :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℂ 0).continuous
    refine ((hc0.tendsto _).comp this).congr fun j => ?_
    simp only [Function.comp_apply, iteratedFDeriv_zero_apply]
  -- derivative step
  let e : ∀ i : ℕ, (E [×(i + 1)]→L[ℝ] ℂ) ≃ₗᵢ[ℝ] (E →L[ℝ] (E [×i]→L[ℝ] ℂ)) := fun i =>
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℂ
  have hderiv : ∀ (f : E → ℂ) (i : ℕ) (x : E), DifferentiableAt ℝ (iteratedFDeriv ℝ i f) x →
      HasFDerivAt (iteratedFDeriv ℝ i f) (e i (iteratedFDeriv ℝ (i + 1) f x)) x := by
    intro f i x hfx
    rw [iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply]
    exact hfx.hasFDerivAt
  have hsmooth_v : ∀ j i, Differentiable ℝ (iteratedFDeriv ℝ i (v j)) := by
    intro j i
    exact (v j).contDiff.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top i)
  have step : ∀ i, iteratedFDeriv ℝ i h = b i →
      ∀ x, HasFDerivAt (iteratedFDeriv ℝ i h) (e i (b (i + 1) x)) x := by
    intro i hi x
    have hU' : TendstoUniformly (fun j y => e i (iteratedFDeriv ℝ (i + 1) (v j) y))
        (fun y => e i (b (i + 1) y)) atTop :=
      (e i).isometry.uniformContinuous.comp_tendstoUniformly (hU (i + 1))
    refine hasFDerivAt_of_tendstoUniformly hU'
      (fun j y => hderiv (v j) i y (hsmooth_v j i y)) (fun y => ?_) x
    rw [hi]
    exact (hU i).tendsto_at y
  have main : ∀ i, iteratedFDeriv ℝ i h = b i := by
    intro i
    induction i with
    | zero =>
      funext x
      ext m
      rw [iteratedFDeriv_zero_apply, Subsingleton.elim m 0]
    | succ i ih =>
      funext x
      have h1 := (step i ih x).fderiv
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1,
        LinearIsometryEquiv.symm_apply_apply]
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h :=
    contDiff_of_differentiable_iteratedFDeriv fun m _ x =>
      (step m (main m) x).differentiableAt
  have hzero : ∀ x, R < ‖x‖ → h x = 0 := by
    intro x hx
    refine tendsto_nhds_unique (hpt x) ?_
    simp only [hR' _ x hx]
    exact tendsto_const_nhds
  set R' := max R 0
  let K : Compacts E := ⟨Metric.closedBall 0 R', isCompact_closedBall 0 R'⟩
  have hsuppK : ∀ g : E → ℂ, (∀ x, R < ‖x‖ → g x = 0) → Function.support g ⊆ K := by
    intro g hg x hx
    simp only [K, Compacts.coe_mk, Metric.mem_closedBall, dist_zero_right]
    by_contra hxr
    exact hx (hg x (lt_of_le_of_lt (le_max_left _ _) (not_le.1 hxr)))
  have hK : (K : Set E) ⊆ ((⊤ : Opens E) : Set E) := by simp
  let w : I → 𝓓_{K}(E, ℂ) := fun j =>
    ContDiffMapSupportedIn.of_support_subset (v j).contDiff (hsuppK _ (hR' j))
  let gK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset hsmooth (hsuppK _ hzero)
  have hw : Tendsto w atTop (𝓝 gK) := by
    rw [(ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ).isUniformInducing.isInducing.tendsto_nhds_iff,
      tendsto_pi_nhds]
    intro i
    have e1 : ∀ j, (ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤)
        ∘ w) j i = derivCLM i (v j) := by
      intro j
      ext x : 1
      simp [derivCLM_apply, w]
      rfl
    have e2 : ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤) gK i = b i := by
      ext x : 1
      simp only [ContinuousLinearMap.pi_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
      rw [← main i]
      rfl
    simp only [e1, e2]
    exact hb i
  let g : 𝓓((⊤ : Opens E), ℂ) := TestFunction.ofSupportedIn hK gK
  have hv : Tendsto v atTop (𝓝 g) := by
    have := ((TestFunction.continuous_ofSupportedIn hK).tendsto gK).comp hw
    refine this.congr fun j => ?_
    ext x
    simp [w]
  refine ⟨g, fun N hN => ?_⟩
  have hv' : Tendsto (fun j => v j - g) atTop (𝓝 0) := by
    simpa using hv.sub_const g
  exact Filter.tendsto_atTop'.1 hv' N hN

end GarrettFA.TestFunctionQC

theorem solution (n : ℕ) :
    GarrettFA.IsQuasiComplete ℂ
      (TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℂ ⊤) :=
  GarrettFA.TestFunctionQC.isQuasiComplete
