-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P94.initialLinearEmbedding_regular_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T10:07:19.592133+00:00
-- url     : https://prove2.me/submissions/dc430d7a-3842-4698-866e-07a328cf6a84

import Definitions.hex_eb.hex_a5.Def_QAlgorithms_Papers_Independent_Intake100_P94

open Set Filter Topology
open QAlgorithms.Papers.Independent.Gap48.P05

namespace SectionsEmbeddingAux

/-- Composing with a continuous real-linear map preserves a finite-order tower. -/
theorem ck_comp {E F F' : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F'] [AddCommGroup F'] [Module ℝ F']
    (L : F →L[ℝ] F') {k : ℕ} {U : Set E} {f : E → F} (hf : BastianiCkOn k U f) :
    BastianiCkOn k U (fun x => L (f x)) := by
  obtain ⟨d, h0, hc, hl⟩ := hf
  refine ⟨fun n x a => L (d n x a), fun x hx => congrArg L (h0 x hx),
    fun n hn => L.continuous.comp_continuousOn (hc n hn), ?_⟩
  intro n hn x hx a h
  refine ((L.continuous.tendsto _).comp (hl n hn x hx a h)).congr (fun t => ?_)
  simp [Function.comp, map_sub, map_smul]

/-- A tower for `G ∘ f` descends to `f` when `G` is an embedding with sequentially
closed range. -/
theorem ck_of_comp {E F P : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace P] [AddCommGroup P] [Module ℝ P]
    (G : F →L[ℝ] P) (hG : IsEmbedding G) (hS : IsSeqClosed (range G))
    {k : ℕ} {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : BastianiCkOn k U (fun x => G (f x))) : BastianiCkOn k U f := by
  classical
  obtain ⟨D, h0, hc, hl⟩ := hf
  have hev : ∀ x ∈ U, ∀ h : E, ∀ᶠ t in 𝓝[≠] (0:ℝ), x + t • h ∈ U := by
    intro x hx h
    apply nhdsWithin_le_nhds
    have hcont : Continuous (fun t : ℝ => x + t • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have := hcont.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this (hU.mem_nhds hx)
  have hu : Tendsto (fun j : ℕ => (1:ℝ) / ((j:ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => ?_⟩
    exact (by positivity : (0:ℝ) < 1 / ((j:ℝ) + 1)).ne'
  have hmem : ∀ n, n ≤ k → ∀ x ∈ U, ∀ a, D n x a ∈ range G := by
    intro n
    induction n with
    | zero =>
      intro _ x hx a
      have : a = fun i => Fin.elim0 i := Subsingleton.elim _ _
      subst this
      exact ⟨f x, (h0 x hx).symm⟩
    | succ n ih =>
      intro hn x hx a
      rw [← Fin.snoc_init_self a]
      have hlim := (hl n hn x hx (Fin.init a) (a (Fin.last n))).comp hu
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hev x hx (a (Fin.last n))))
      refine hS (x := fun j => _ ) (fun j => ?_) ((tendsto_add_atTop_iff_nat N).2 hlim)
      obtain ⟨y1, hy1⟩ := ih (by omega) _ (hN (j + N) (by omega)) (Fin.init a)
      obtain ⟨y2, hy2⟩ := ih (by omega) x hx (Fin.init a)
      exact ⟨(1 / ((((j + N : ℕ)) : ℝ) + 1))⁻¹ • (y1 - y2), by
        simp only [Function.comp, map_smul, map_sub, hy1, hy2]⟩
  let d : (n : ℕ) → E → (Fin n → E) → F := fun n x a =>
    if h : D n x a ∈ range G then h.choose else 0
  have hd : ∀ n, n ≤ k → ∀ x ∈ U, ∀ a, G (d n x a) = D n x a := by
    intro n hn x hx a
    have h := hmem n hn x hx a
    simp only [d, dif_pos h]
    exact h.choose_spec
  refine ⟨d, ?_, ?_, ?_⟩
  · intro x hx
    apply hG.injective
    rw [hd 0 (Nat.zero_le _) x hx, h0 x hx]
  · intro n hn
    rw [hG.continuousOn_iff]
    refine (hc n hn).congr ?_
    rintro ⟨x, a⟩ ⟨hx, -⟩
    exact hd n hn x hx a
  · intro n hn x hx a h
    rw [hG.tendsto_nhds_iff, hd (n + 1) hn x hx]
    refine (hl n hn x hx a h).congr' ?_
    filter_upwards [hev x hx h] with t ht
    simp only [Function.comp, map_smul, map_sub, hd n (by omega) _ ht a, hd n (by omega) x hx a]

end SectionsEmbeddingAux

section

universe u v w z

open QAlgorithms.Papers.Independent.Intake100.P94 in
theorem solution
    {K : Type u} [RCLike K]
    {E : Type v} [TopologicalSpace E] [AddCommGroup E]
    [Module K E] [Module ℝ E] [IsScalarTower ℝ K E]
    [IsTopologicalAddGroup E] [ContinuousSMul K E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    {F : Type w} [TopologicalSpace F] [AddCommGroup F]
    [Module K F] [Module ℝ F] [IsScalarTower ℝ K F]
    [IsTopologicalAddGroup F] [ContinuousSMul K F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [T2Space F]
    {I : Type*} {Fi : I → Type z}
    [∀ i, TopologicalSpace (Fi i)] [∀ i, AddCommGroup (Fi i)]
    [∀ i, Module K (Fi i)] [∀ i, Module ℝ (Fi i)]
    [∀ i, IsScalarTower ℝ K (Fi i)]
    [∀ i, IsTopologicalAddGroup (Fi i)]
    [∀ i, ContinuousSMul K (Fi i)] [∀ i, ContinuousSMul ℝ (Fi i)]
    [∀ i, LocallyConvexSpace ℝ (Fi i)] [∀ i, T2Space (Fi i)]
    (r : WithTop ℕ) (U : Set E) (hU : IsOpen U) (f : E → F)
    (rho : ∀ i, F →L[K] Fi i)
    (hEmbedding : Topology.IsEmbedding (fun y : F => fun i => rho i y))
    (hSequential : IsSeqClosed (Set.range (fun y : F => fun i => rho i y))) :
    MBOrder r U f ↔ ∀ i, MBOrder r U (fun x => rho i (f x)) := by
  constructor
  · intro hf i n hn
    exact SectionsEmbeddingAux.ck_comp ((rho i).restrictScalars ℝ) (hf n hn)
  · intro hf n hn
    let G : F →L[ℝ] (∀ i, Fi i) := ContinuousLinearMap.pi fun i => (rho i).restrictScalars ℝ
    refine SectionsEmbeddingAux.ck_of_comp G hEmbedding hSequential hU ?_
    choose D h0 hc hl using fun i => hf i n hn
    refine ⟨fun m x a i => D i m x a, ?_, ?_, ?_⟩
    · intro x hx
      funext i
      exact h0 i x hx
    · intro m hm
      exact continuousOn_pi.2 fun i => hc i m hm
    · intro m hm x hx a h
      exact tendsto_pi_nhds.2 fun i => hl i m hm x hx a h

end
