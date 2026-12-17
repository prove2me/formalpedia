-- Prove2me | solution 1 for WhitneyEmbedding.immersion_bad_linear_maps_lower_dim_cover
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:39:34.506489+00:00
-- url     : https://prove2.me/submissions/c6aafdab-5d8d-4740-8e0a-06e435e5132e

import Theorems.hex_99.hex_ff.Thm_WhitneyEmbedding_kernel_linear_maps_column_parametrization
import Theorems.hex_37.hex_d5.Thm_WhitneyEmbedding_countable_chart_representatives

open Function Filter Module Set Topology
open scoped Manifold ContDiff

/-- A `C¹` map on an open subset of a space of dimension `≤ dim X` has its image covered by
countably many images of compact sets under `C¹` maps defined on convex subsets of `X`. -/
private lemma imm_cover_aux {E X H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hdim : finrank ℝ E ≤ finrank ℝ X) (O : Set E) (hO : IsOpen O) (F : E → H)
    (hF : ContDiffOn ℝ 1 F O) :
    ∃ (f : ℕ → X → H) (U K : ℕ → Set X),
      (∀ i, Convex ℝ (U i)) ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U i) ∧
      (∀ i, ContDiffOn ℝ 1 (f i) (U i)) ∧ ∀ p ∈ O, ∃ i, F p ∈ f i '' K i := by
  classical
  obtain ⟨J, S, hJS⟩ : ∃ (J : X →L[ℝ] E) (S : E →L[ℝ] X), ∀ y, J (S y) = y := by
    obtain ⟨r, hr⟩ : ∃ r, finrank ℝ X = finrank ℝ E + r :=
      ⟨_, (Nat.add_sub_cancel' hdim).symm⟩
    have h : finrank ℝ (E × EuclideanSpace ℝ (Fin r)) = finrank ℝ X := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, hr]
    let e := ContinuousLinearEquiv.ofFinrankEq h
    exact ⟨(ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin r))).comp
        e.symm.toContinuousLinearMap,
      e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ (Fin r))),
      fun y => by simp⟩
  rcases O.eq_empty_or_nonempty with hOe | hOne
  · refine ⟨fun _ _ => 0, fun _ => univ, fun _ => ∅, fun _ => convex_univ,
      fun _ => isCompact_empty, fun _ => empty_subset _, fun _ => contDiffOn_const, ?_⟩
    intro p hp
    rw [hOe] at hp
    exact hp.elim
  have hr : ∀ p : O, ∃ r > 0, Metric.ball (p : E) (2 * r) ⊆ O := fun p => by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO p p.2
    exact ⟨ε / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  choose r hr0 hrO using hr
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : O => Metric.ball (p : E) (r p)) (fun _ => Metric.isOpen_ball)
  have hcovT : ∀ p ∈ O, ∃ q ∈ T, p ∈ Metric.ball (q : E) (r q) := by
    intro p hp
    have : p ∈ ⋃ q : O, Metric.ball (q : E) (r q) :=
      mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (hr0 _)⟩
    rw [← hTU] at this
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 this
    exact ⟨q, hq, hpq⟩
  have hTne : T.Nonempty := by
    obtain ⟨p, hp⟩ := hOne
    obtain ⟨q, hq, -⟩ := hcovT p hp
    exact ⟨q, hq⟩
  obtain ⟨σ, hσ⟩ := hTc.exists_eq_range hTne
  refine ⟨fun _ => F ∘ J, fun i => J ⁻¹' Metric.ball (σ i : E) (2 * r (σ i)),
    fun i => S '' Metric.closedBall (σ i : E) (r (σ i)), fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_, ?_⟩
  · exact (convex_ball _ _).linear_preimage J.toLinearMap
  · exact (isCompact_closedBall _ _).image S.continuous
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_preimage, hJS]
    exact Metric.closedBall_subset_ball (by linarith [hr0 (σ i)]) hy
  · exact hF.comp J.contDiff.contDiffOn (fun x hx => hrO _ hx)
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := hcovT p hp
    rw [hσ] at hq
    obtain ⟨i, rfl⟩ := hq
    refine ⟨i, S p, ⟨p, Metric.ball_subset_closedBall hpq, rfl⟩, ?_⟩
    show F (J (S p)) = F p
    rw [hJS]

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G)
    (hGd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) G x))
    (k : ℕ) (hk : 2 * n ≤ k) :
    ∃ (f : ℕ → EuclideanSpace ℝ (Fin (N * k - 1)) →
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)))
      (U K : ℕ → Set (EuclideanSpace ℝ (Fin (N * k - 1)))),
      (∀ i, Convex ℝ (U i)) ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U i) ∧
      (∀ i, ContDiffOn ℝ 1 (f i) (U i)) ∧
      ∀ L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k),
        (∃ x, ¬ Injective (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) x)) → ∃ i, L ∈ f i '' K i := by
  classical
  -- `n = 0`: every derivative is injective
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨fun _ _ => 0, fun _ => univ, fun _ => ∅, fun _ => convex_univ,
      fun _ => isCompact_empty, fun _ => empty_subset _, fun _ => contDiffOn_const, ?_⟩
    rintro L ⟨x, hx⟩
    exact (hx (fun u v _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) u v)).elim
  -- `N = 0`: the space of linear maps is trivial
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨fun _ _ => 0, fun _ => univ, fun _ => {0}, fun _ => convex_univ,
      fun _ => isCompact_singleton, fun _ => subset_univ _, fun _ => contDiffOn_const, ?_⟩
    rintro L -
    refine ⟨0, 0, rfl, ?_⟩
    show (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin k)) = L
    ext1 v
    rw [Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0]
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨Kj, hKj⟩ : ∃ Kj : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ j, Kj j = LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, V, hV, hg, hrep⟩ := WhitneyEmbedding.countable_chart_representatives n N G hG
  choose Ψ Φ hΨs hΦ hΨr using
    WhitneyEmbedding.kernel_linear_maps_column_parametrization N k
  have hNk : k * (N - 1) + k = N * k := by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_lt hN
    simp only [zero_add, Nat.add_sub_cancel]
    ring
  -- local covers, one for each chart `j0`, normalized coordinate `j` and column `m`
  have hloc : ∀ t : ℕ × Fin n × Fin N, ∃ (f : ℕ → EuclideanSpace ℝ (Fin (N * k - 1)) →
        (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)))
      (U K : ℕ → Set (EuclideanSpace ℝ (Fin (N * k - 1)))),
      (∀ i, Convex ℝ (U i)) ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U i) ∧
      (∀ i, ContDiffOn ℝ 1 (f i) (U i)) ∧
      ∀ p : EuclideanSpace ℝ (Fin n) × (Kj t.2.1 ×
          EuclideanSpace ℝ (Fin (k * (N - 1)))),
        p.1 ∈ V t.1 →
        fderiv ℝ (g t.1) p.1 (EuclideanSpace.single t.2.1 (1 : ℝ) + (p.2.1 : EuclideanSpace ℝ (Fin n)))
          t.2.2 ≠ 0 →
        ∃ i, Ψ t.2.2 (fderiv ℝ (g t.1) p.1
          (EuclideanSpace.single t.2.1 (1 : ℝ) + (p.2.1 : EuclideanSpace ℝ (Fin n)))) p.2.2 ∈
            f i '' K i := by
    rintro ⟨j0, j, m⟩
    have hker : finrank ℝ (Kj j) < n := by
      rw [hKj]
      have hlt : LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro h
        have : EuclideanSpace.single j (1 : ℝ) ∈
            LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
        simp at this
      simpa using Submodule.finrank_lt hlt.ne
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n) ×
        (Kj j ×
          EuclideanSpace ℝ (Fin (k * (N - 1))))) ≤
        finrank ℝ (EuclideanSpace ℝ (Fin (N * k - 1))) := by
      simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
      omega
    have hfd : ContDiffOn ℝ 1 (fun z => fderiv ℝ (g j0) z) (V j0) :=
      (hg j0).fderiv_of_isOpen (hV j0) (WithTop.coe_le_coe.2 le_top)
    have hwf : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) ×
        (Kj j ×
          EuclideanSpace ℝ (Fin (k * (N - 1)))) =>
        fderiv ℝ (g j0) p.1 (EuclideanSpace.single j (1 : ℝ) + (p.2.1 : EuclideanSpace ℝ (Fin n))))
        (V j0 ×ˢ univ) :=
      (hfd.comp contDiff_fst.contDiffOn (fun p hp => hp.1)).clm_apply
        (contDiff_const.add (((Kj j).subtypeL).contDiff.comp
          (contDiff_fst.comp contDiff_snd))).contDiffOn
    have hopen : IsOpen ((V j0 ×ˢ (univ : Set (Kj j ×
          EuclideanSpace ℝ (Fin (k * (N - 1)))))) ∩
        (fun p : EuclideanSpace ℝ (Fin n) × (Kj j ×
          EuclideanSpace ℝ (Fin (k * (N - 1)))) =>
          fderiv ℝ (g j0) p.1 (EuclideanSpace.single j (1 : ℝ) + (p.2.1 : EuclideanSpace ℝ (Fin n))))
          ⁻¹' {w | w m ≠ 0}) :=
      hwf.continuousOn.isOpen_inter_preimage ((hV j0).prod isOpen_univ)
        (isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) m).continuous continuous_const)
    have hF := (((hΨs m).of_le (by exact_mod_cast le_top)).comp
      (hwf.mono inter_subset_left) (fun p hp => hp.2)).clm_apply
        (contDiff_snd.comp contDiff_snd).contDiffOn
    obtain ⟨f, U, K, hU, hK, hKU, hf, hcov⟩ := imm_cover_aux hdim _ hopen _ hF
    exact ⟨f, U, K, hU, hK, hKU, hf, fun p h1 h2 => hcov p ⟨⟨h1, mem_univ _⟩, h2⟩⟩
  choose f' U' K' hU' hK' hKU' hf' hcov' using hloc
  obtain ⟨σ, hσ⟩ := exists_surjective_nat ((ℕ × Fin n × Fin N) × ℕ)
  refine ⟨fun i => f' (σ i).1 (σ i).2, fun i => U' (σ i).1 (σ i).2,
    fun i => K' (σ i).1 (σ i).2, fun i => hU' _ _, fun i => hK' _ _, fun i => hKU' _ _,
    fun i => hf' _ _, ?_⟩
  rintro L ⟨x, hx⟩
  -- chain rule
  have key : ∀ v, mfderiv (𝓡 n) (𝓡 k) (⇑L ∘ G) x v = L (mfderiv (𝓡 n) (𝓡 N) G x v) := by
    have hc := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 N) (I'' := 𝓡 k) x
      (L.mdifferentiableAt) (hG.mdifferentiableAt (by simp))
    intro v; rw [hc]; simp [L.mfderiv_eq]; rfl
  obtain ⟨t, ht0, htL⟩ : ∃ t : EuclideanSpace ℝ (Fin n), t ≠ 0 ∧
      L (mfderiv (𝓡 n) (𝓡 N) G x t) = 0 := by
    by_contra hcon
    push Not at hcon
    apply hx
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra h
    exact hcon v h (by rw [← key]; exact hv)
  obtain ⟨j0, a, ha, -, hra⟩ := hrep x
  have hmem : (mfderiv (𝓡 n) (𝓡 N) G x t : EuclideanSpace ℝ (Fin N)) ∈
      Set.range (fderiv ℝ (g j0) a) := by
    rw [hra]; exact ⟨t, rfl⟩
  obtain ⟨u, hu⟩ := hmem
  have hw0 : fderiv ℝ (g j0) a u ≠ 0 := by
    rw [hu]; exact (map_ne_zero_iff _ (hGd x)).2 ht0
  have hLw : L (fderiv ℝ (g j0) a u) = 0 := by rw [hu]; exact htL
  have hu0 : u ≠ 0 := by rintro rfl; simp at hw0
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu0 (by ext i; simpa using hcon i)
  have hy : (u j)⁻¹ • u - EuclideanSpace.single j (1 : ℝ) ∈
      Kj j := by
    rw [hKj, LinearMap.mem_ker]; simp [hj]
  have hw'0 : fderiv ℝ (g j0) a ((u j)⁻¹ • u) ≠ 0 := by
    rw [map_smul]; exact smul_ne_zero (inv_ne_zero hj) hw0
  have hLw' : L (fderiv ℝ (g j0) a ((u j)⁻¹ • u)) = 0 := by
    rw [map_smul, map_smul, hLw, smul_zero]
  obtain ⟨m, hm⟩ : ∃ m, fderiv ℝ (g j0) a ((u j)⁻¹ • u) m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw'0 (by ext i; simpa using hcon i)
  obtain ⟨c, hc⟩ := (hΨr m _ hm L).1 hLw'
  obtain ⟨i0, hi0⟩ := hcov' (j0, j, m) (a, ⟨_, hy⟩, c) ha
    (by show fderiv ℝ (g j0) a (EuclideanSpace.single j (1 : ℝ) +
          ((u j)⁻¹ • u - EuclideanSpace.single j (1 : ℝ))) m ≠ 0
        rw [add_sub_cancel]; exact hm)
  have hval : Ψ m (fderiv ℝ (g j0) a (EuclideanSpace.single j (1 : ℝ) +
      ((u j)⁻¹ • u - EuclideanSpace.single j (1 : ℝ)))) c = L := by
    rw [add_sub_cancel]; exact hc
  obtain ⟨s, hs⟩ := hσ ((j0, j, m), i0)
  refine ⟨s, ?_⟩
  show L ∈ f' (σ s).1 (σ s).2 '' K' (σ s).1 (σ s).2
  rw [hs, ← hval]
  exact hi0
