-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P17.frechet_inclusion_continuous
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:03.097716+00:00
-- url     : https://prove2.me/submissions/b7ad8cac-48ec-45c7-8d13-915234a83d4d

import Definitions.hex_6a.hex_39.Def_QAlgorithms_Papers_Independent_Intake100_P17

open Filter Set TopologicalSpace
open scoped Topology Pointwise Uniformity

-- Baire category gives the neighborhood property up to closure in the domain.
private theorem preimage_closure_nhds
    {K E F : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul K E] [BaireSpace E]
    [AddCommGroup F] [Module K F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul K F] (f : E →ₗ[K] F) (U : Set F) (hU : U ∈ 𝓝 0) :
    closure (f ⁻¹' U) ∈ 𝓝 (0 : E) := by
  obtain ⟨W, hW, -, hneg, hadd⟩ := exists_closed_nhds_zero_neg_eq_add_subset hU
  obtain ⟨c, hc, hc'⟩ := NormedField.exists_norm_lt_one K
  let A := closure (f ⁻¹' W)
  let S (n : ℕ) := (fun z : E => c ^ n • z) ⁻¹' A
  have hclosed (n : ℕ) : IsClosed (S n) :=
    isClosed_closure.preimage (continuous_const_smul _)
  have hcover : (⋃ n, S n) = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
    have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc').zero_smul_const (f z)
    obtain ⟨n, hn⟩ := (ht.eventually hW).exists
    refine ⟨n, subset_closure ?_⟩
    rw [mem_preimage, map_smul]
    exact hn
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hA : A ∈ 𝓝 (c ^ n • x) :=
    mem_of_superset ((isOpenMap_smul₀ (pow_ne_zero n (norm_pos_iff.mp hc))).image_mem_nhds
      (mem_interior_iff_mem_nhds.mp hx)) (image_preimage_subset _ _)
  generalize c ^ n • x = y at hA
  have hy := mem_of_mem_nhds hA
  rw [← map_add_left_nhds_zero y, mem_map] at hA
  filter_upwards [hA] with z hz
  rw [← add_sub_cancel_left y z]
  refine map_mem_closure₂ continuous_sub hz hy ?_
  intro a ha b hb
  have hb' : -(f b) ∈ -W := neg_mem_neg.mpr hb
  rw [hneg] at hb'
  rw [mem_preimage, map_sub, sub_eq_add_neg]
  exact hadd (add_mem_add ha hb')

-- Approximate the initial residual by successive corrections with small images.
private theorem continuity_of_cauchy_images
    {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [FirstCountableTopology E] [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]
    [FirstCountableTopology F] (f : E →+ F)
    (hnear : ∀ U ∈ 𝓝 (0 : F), closure (f ⁻¹' U) ∈ 𝓝 (0 : E))
    (hlim : ∀ r : ℕ → E, Tendsto r atTop (𝓝 0) → CauchySeq (f ∘ r) →
      Tendsto (f ∘ r) atTop (𝓝 0)) : Continuous f := by
  apply continuous_of_tendsto_nhds_zero f
  intro V hV
  obtain ⟨D, hD, hDc, hDV⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨u, hu, huadd⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  obtain ⟨k, hk⟩ := hu.mem_iff.mp hD
  let U (n : ℕ) := u (k + n)
  have hU : (𝓝 (0 : F)).HasAntitoneBasis U :=
    hu.comp_strictMono (show StrictMono (fun n : ℕ => k + n) from
      fun _ _ h => Nat.add_lt_add_left h k)
  have hadd (n : ℕ) : U (n + 1) + U (n + 1) ⊆ U n := huadd (k + n)
  obtain ⟨B, hB⟩ := (𝓝 (0 : E)).exists_antitone_basis
  let A (n : ℕ) := closure (f ⁻¹' U (n + 1))
  have hA (n : ℕ) : A n ∈ 𝓝 0 := hnear _ (hU.mem _)
  refine mem_map.mpr (mem_of_superset (hA 0) ?_)
  intro x hx
  have step (n : ℕ) (z : E) (hz : z ∈ A n) :
      ∃ t ∈ A (n + 1), t ∈ B n ∧ f z - f t ∈ U (n + 1) := by
    have ht : Tendsto (fun a : E => z - a) (𝓝 z) (𝓝 (z - z)) :=
      (continuous_const.sub continuous_id).tendsto z
    rw [sub_self] at ht
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff_nhds.mp hz _
      (mem_map.mp (ht (inter_mem (hA (n + 1)) (hB.mem n))))
    refine ⟨z - a, ha.1, ha.2, ?_⟩
    rw [map_sub, sub_sub_cancel]
    exact ha'
  choose! next hnext hsmall hdiff using step
  let r : ℕ → E := Nat.rec x next
  have hr (n : ℕ) : r n ∈ A n := by
    induction n with
    | zero => exact hx
    | succ n ih => exact hnext n (r n) ih
  have hr0 : Tendsto r atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (hB.tendsto fun n => hsmall n (r n) (hr n))
  have htail (m n : ℕ) (hmn : m ≤ n) : f (r m) - f (r n) ∈ U m := by
    induction hmn using Nat.decreasingInduction with
    | self =>
      rw [sub_self]
      exact mem_of_mem_nhds (hU.mem n)
    | of_succ l _ ih =>
      rw [← sub_add_sub_cancel (f (r l)) (f (r (l + 1))) (f (r n))]
      exact hadd l (add_mem_add (hdiff l (r l) (hr l)) ih)
  have hc : CauchySeq (f ∘ r) :=
    hU.toHasBasis.uniformity_of_nhds_zero.cauchySeq_iff'.mpr
      fun m _ => ⟨m, fun n hmn => htail m n hmn⟩
  have ht : Tendsto (fun n => f x - f (r n)) atTop (𝓝 (f x)) := by
    simpa only [Function.comp_def, sub_zero] using (hlim r hr0 hc).const_sub (f x)
  exact hDV (hDc.mem_of_tendsto ht (Eventually.of_forall fun n => hk (htail 0 n (Nat.zero_le _))))

theorem solution
    {K : Type*} [RCLike K] {X F1 F2 : Type*}
    [AddCommGroup X] [Module K X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul K X] [T2Space X]
    [AddCommGroup F1] [Module K F1] [Module ℝ F1] [IsScalarTower ℝ K F1] [UniformSpace F1] [IsUniformAddGroup F1]
    [T2Space F1] [CompleteSpace F1] [TopologicalSpace.MetrizableSpace F1]
    [ContinuousSMul K F1] [ContinuousSMul ℝ F1] [LocallyConvexSpace ℝ F1]
    [AddCommGroup F2] [Module K F2] [Module ℝ F2] [IsScalarTower ℝ K F2] [UniformSpace F2] [IsUniformAddGroup F2]
    [T2Space F2] [CompleteSpace F2] [TopologicalSpace.MetrizableSpace F2]
    [ContinuousSMul K F2] [ContinuousSMul ℝ F2] [LocallyConvexSpace ℝ F2]
    (j1 : F1 →L[K] X) (j2 : F2 →L[K] X)
    (hj1 : Function.Injective j1) (hj2 : Function.Injective j2)
    (i : F1 →ₗ[K] F2) (hcompat : ∀ v, j2 (i v) = j1 v) :
    Continuous i := by
  have : (𝓤 F1).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  refine continuity_of_cauchy_images i.toAddMonoidHom (preimage_closure_nhds i) ?_
  intro r hr hc
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have h₁ : Tendsto (fun n => j2 (i (r n))) atTop (𝓝 (j2 0)) := by
    simpa only [hcompat, map_zero, Function.comp_def] using (j1.continuous.tendsto 0).comp hr
  have he : y = 0 := hj2 (tendsto_nhds_unique ((j2.continuous.tendsto y).comp hy) h₁)
  exact he ▸ hy
