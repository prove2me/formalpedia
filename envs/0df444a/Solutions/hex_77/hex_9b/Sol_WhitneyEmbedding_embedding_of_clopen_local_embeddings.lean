-- Prove2me | solution 1 for WhitneyEmbedding.embedding_of_clopen_local_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:15:50.149478+00:00
-- url     : https://prove2.me/submissions/ad4aac84-5581-49ff-bbf6-902a91f4d451

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem solution (n m : ℕ) (hm : 1 ≤ m)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (h : ∀ x : M, ∃ C : Set M, IsClopen C ∧ x ∈ C ∧ ∃ φ : M → EuclideanSpace ℝ (Fin m),
      ContMDiff (𝓡 n) (𝓡 m) ∞ φ ∧ MapsTo φ C (Metric.ball 0 1) ∧
      IsEmbedding (C.restrict φ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 n) (𝓡 m) φ y)) :
    ∃ f : M → EuclideanSpace ℝ (Fin m),
      ContMDiff (𝓡 n) (𝓡 m) ∞ f ∧ IsEmbedding f ∧
      ∀ x, Injective (mfderiv (𝓡 n) (𝓡 m) f x) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => 0, contMDiff_const, IsEmbedding.of_subsingleton _, fun x => isEmptyElim x⟩
  choose C hC hxC φ hφs hφb hφe hφd using h
  -- countably many of the clopen pieces cover `M`
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable C (fun x => (hC x).isOpen)
  have hcovT : ∀ x, ∃ y ∈ T, x ∈ C y := by
    intro x
    have : x ∈ ⋃ y, C y := mem_iUnion.2 ⟨x, hxC x⟩
    rw [← hTU] at this
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 this
    exact ⟨y, hy, hxy⟩
  have hTne : T.Nonempty := by
    obtain ⟨x⟩ := hM
    obtain ⟨y, hy, -⟩ := hcovT x
    exact ⟨y, hy⟩
  obtain ⟨σ, hσ⟩ := hTc.exists_eq_range hTne
  have hcov : ∀ x, ∃ i, x ∈ C (σ i) := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hcovT x
    rw [hσ] at hy
    obtain ⟨i, rfl⟩ := hy
    exact ⟨i, hxy⟩
  -- `idx x` is the first piece containing `x`; it is locally constant
  obtain ⟨idx, hidx⟩ : ∃ idx : M → ℕ, ∀ x, idx x = Nat.find (hcov x) := ⟨_, fun _ => rfl⟩
  have hidxC : ∀ x, x ∈ C (σ (idx x)) := fun x => by rw [hidx]; exact Nat.find_spec (hcov x)
  have hloc : ∀ x, ∀ᶠ y in 𝓝 x, idx y = idx x := by
    intro x
    have hopen : IsOpen (C (σ (idx x)) \ ⋃ j ∈ Finset.range (idx x), C (σ j)) :=
      (hC _).isOpen.sdiff (isClosed_biUnion_finset (fun j _ => (hC _).isClosed))
    have hmem : x ∈ C (σ (idx x)) \ ⋃ j ∈ Finset.range (idx x), C (σ j) := by
      refine ⟨hidxC x, ?_⟩
      simp only [mem_iUnion, Finset.mem_range, not_exists]
      intro j hj hxj
      rw [hidx] at hj
      exact Nat.find_min (hcov x) hj hxj
    filter_upwards [hopen.mem_nhds hmem] with y hy
    rw [hidx y, Nat.find_eq_iff]
    refine ⟨hy.1, fun j hj hyj => hy.2 ?_⟩
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨j, (hidx x) ▸ hj, hyj⟩
  -- the glued map: piece `i` is translated by `3 i e₁`
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin m), e = EuclideanSpace.single ⟨0, hm⟩ 1 :=
    ⟨_, rfl⟩
  have hne : ‖e‖ = 1 := by rw [he]; simp
  obtain ⟨f, hf⟩ : ∃ f : M → EuclideanSpace ℝ (Fin m),
      ∀ y, f y = φ (σ (idx y)) y + ((3 : ℝ) * idx y) • e := ⟨_, fun _ => rfl⟩
  have hfloc : ∀ x, f =ᶠ[𝓝 x] fun y => φ (σ (idx x)) y + ((3 : ℝ) * idx x) • e := by
    intro x
    filter_upwards [hloc x] with y hy
    rw [hf, hy]
  have hfs : ContMDiff (𝓡 n) (𝓡 m) ∞ f := fun x =>
    ((hφs (σ (idx x)) x).add contMDiffAt_const).congr_of_eventuallyEq (hfloc x)
  have hfd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 m) f x) := by
    intro x
    have hd := ((hφs (σ (idx x)) x).mdifferentiableAt (by simp)).hasMFDerivAt.add
      (hasMFDerivAt_const (((3 : ℝ) * idx x) • e) x)
    have hfl : f =ᶠ[𝓝 x] (φ (σ (idx x)) + fun _ => ((3 : ℝ) * idx x) • e) := hfloc x
    rw [hfl.mfderiv_eq, hd.mfderiv]
    intro u v huv
    have h2 : mfderiv (𝓡 n) (𝓡 m) (φ (σ (idx x))) x u + 0 =
        mfderiv (𝓡 n) (𝓡 m) (φ (σ (idx x))) x v + 0 := huv
    exact hφd _ x (hidxC x) (by simpa using h2)
  -- images of different pieces are at distance `≥ 1`
  have hsep : ∀ x y, dist (f y) (f x) < 1 → idx y = idx x := by
    intro x y hxy
    by_contra hne'
    have hbx : ‖φ (σ (idx x)) x‖ < 1 := mem_ball_zero_iff.1 (hφb _ (hidxC x))
    have hby : ‖φ (σ (idx y)) y‖ < 1 := mem_ball_zero_iff.1 (hφb _ (hidxC y))
    have h1 : (1 : ℝ) ≤ |(idx y : ℝ) - idx x| := by
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have : (idx y : ℝ) + 1 ≤ idx x := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (idx x : ℝ) + 1 ≤ idx y := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : ‖((3 : ℝ) * idx y) • e - ((3 : ℝ) * idx x) • e‖ =
        3 * |(idx y : ℝ) - idx x| := by
      rw [← sub_smul, norm_smul, hne, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h3 : ‖((3 : ℝ) * idx y) • e - ((3 : ℝ) * idx x) • e‖ ≤
        dist (f y) (f x) + ‖φ (σ (idx y)) y‖ + ‖φ (σ (idx x)) x‖ := by
      rw [dist_eq_norm, hf, hf]
      calc ‖((3 : ℝ) * idx y) • e - ((3 : ℝ) * idx x) • e‖
          = ‖(φ (σ (idx y)) y + ((3 : ℝ) * idx y) • e -
              (φ (σ (idx x)) x + ((3 : ℝ) * idx x) • e)) - φ (σ (idx y)) y +
              φ (σ (idx x)) x‖ := by congr 1; abel
        _ ≤ ‖(φ (σ (idx y)) y + ((3 : ℝ) * idx y) • e -
              (φ (σ (idx x)) x + ((3 : ℝ) * idx x) • e)) - φ (σ (idx y)) y‖ +
              ‖φ (σ (idx x)) x‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    linarith
  have hinj : Injective f := by
    intro y x hfxy
    have hi : idx y = idx x := hsep x y (by rw [hfxy, dist_self]; norm_num)
    have hy' : y ∈ C (σ (idx x)) := by rw [← hi]; exact hidxC y
    have hφeq : φ (σ (idx x)) y = φ (σ (idx x)) x := by
      have := hfxy
      rw [hf, hf, hi] at this
      exact add_right_cancel this
    have := (hφe (σ (idx x))).injective
      (show (C (σ (idx x))).restrict (φ (σ (idx x))) ⟨y, hy'⟩ =
        (C (σ (idx x))).restrict (φ (σ (idx x))) ⟨x, hidxC x⟩ from hφeq)
    exact congrArg Subtype.val this
  have hind : IsInducing f := by
    rw [isInducing_iff_nhds]
    intro x
    refine le_antisymm (hfs.continuous.tendsto x).le_comap ?_
    intro s hs
    rw [mem_comap]
    have hs' : (Subtype.val ⁻¹' s : Set (C (σ (idx x)))) ∈
        𝓝 (⟨x, hidxC x⟩ : C (σ (idx x))) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hs
    rw [(hφe (σ (idx x))).isInducing.nhds_eq_comap, mem_comap] at hs'
    obtain ⟨t', ht', hts⟩ := hs'
    refine ⟨(fun z => z - ((3 : ℝ) * idx x) • e) ⁻¹' t' ∩ Metric.ball (f x) 1,
      inter_mem ?_ (Metric.ball_mem_nhds _ one_pos), ?_⟩
    · apply (continuous_sub_right _).continuousAt.preimage_mem_nhds
      rw [hf, add_sub_cancel_right]
      exact ht'
    · rintro y ⟨hy1, hy2⟩
      have hi : idx y = idx x := hsep x y hy2
      have hyC : y ∈ C (σ (idx x)) := by rw [← hi]; exact hidxC y
      have hmem : (⟨y, hyC⟩ : C (σ (idx x))) ∈ Subtype.val ⁻¹' s := hts (by
        show φ (σ (idx x)) y ∈ t'
        have := hy1
        simp only [mem_preimage, hf, hi, add_sub_cancel_right] at this
        exact this)
      exact hmem
  exact ⟨f, hfs, IsEmbedding.mk hind hinj, hfd⟩
