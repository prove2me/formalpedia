-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P09.corollary_1_8
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:41:02.2015+00:00
-- url     : https://prove2.me/submissions/7529401d-3303-4c81-b2a6-28289b2f577f

import Definitions.hex_93.hex_97.Def_QAlgorithms_Papers_Independent_Intakenext100_P09

open QAlgorithms.Papers.Independent.Intakenext100.P09
open Set

universe u v w

private theorem mem_germCochains_iff {X : Type u} {V : Type v}
    [TopologicalSpace X] [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
    {n : ℕ} {f : Cochain X V n} :
    f ∈ germCochains n ↔ ∃ U : OpenCover X, ContinuousOn f (coverDiagonal U n) := by
  have : Nonempty (OpenCover X) := ⟨{
    sets := {univ}
    isOpen := by simp
    covers := fun x => ⟨univ, mem_singleton _, mem_univ x⟩ }⟩
  have hDirected : Directed (· ≤ ·) (fun U : OpenCover X => coverCochains (V := V) U n) := by
    intro U W
    let R : OpenCover X := {
      sets := {s | ∃ A ∈ U.sets, ∃ B ∈ W.sets, s = A ∩ B}
      isOpen := by
        rintro _ ⟨A, hA, B, hB, rfl⟩
        exact (U.isOpen A hA).inter (W.isOpen B hB)
      covers := by
        intro x
        obtain ⟨A, hA, hxA⟩ := U.covers x
        obtain ⟨B, hB, hxB⟩ := W.covers x
        exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, hxA, hxB⟩ }
    refine ⟨R, ?_, ?_⟩
    · intro a (ha : ContinuousOn a (coverDiagonal U n))
      refine ha.mono ?_
      rintro x ⟨_, ⟨A, hA, B, hB, rfl⟩, hx⟩
      exact ⟨A, hA, fun i => (hx i).1⟩
    · intro a (ha : ContinuousOn a (coverDiagonal W n))
      refine ha.mono ?_
      rintro x ⟨_, ⟨A, hA, B, hB, rfl⟩, hx⟩
      exact ⟨B, hB, fun i => (hx i).2⟩
  exact AddSubgroup.mem_iSup_of_directed hDirected

private theorem coverDiagonal_isOpen {X : Type u} [TopologicalSpace X]
    (U : OpenCover X) (n : ℕ) : IsOpen (coverDiagonal U n) := by
  have h : coverDiagonal U n = ⋃ W : U.sets, univ.pi (fun _ : Fin (n + 1) => W.val) := by
    ext x
    simp [coverDiagonal, Set.mem_pi]
  rw [h]
  exact isOpen_iUnion fun W => isOpen_set_pi finite_univ fun _ _ => U.isOpen W.val W.property

private theorem exists_coverDiagonal_subset {X : Type u} [TopologicalSpace X]
    {n : ℕ} {N : Set (Fin (n + 1) → X)} (hOpen : IsOpen N)
    (hDiag : ∀ x : X, (fun _ => x) ∈ N) :
    ∃ U : OpenCover X, coverDiagonal U n ⊆ N := by
  let U : OpenCover X := {
    sets := {W | IsOpen W ∧ univ.pi (fun _ : Fin (n + 1) => W) ⊆ N}
    isOpen := fun _ hW => hW.1
    covers := by
      intro x
      obtain ⟨B, hB, hBN⟩ := isOpen_pi_iff'.mp hOpen (fun _ => x) (hDiag x)
      refine ⟨⋂ i, B i, ⟨isOpen_iInter_of_finite (fun i => (hB i).1), ?_⟩,
        mem_iInter.mpr (fun i => (hB i).2)⟩
      intro y hy
      apply hBN
      exact mem_pi.mpr fun i _ => mem_iInter.mp (mem_pi.mp hy i (mem_univ i)) i }
  refine ⟨U, ?_⟩
  rintro x ⟨W, hW, hx⟩
  exact hW.2 (mem_pi.mpr fun i _ => hx i)

private theorem exists_invariantDiagonal_continuousOn {G : Type w} {X : Type u} {V : Type v}
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [AddCommGroup V] [TopologicalSpace V] [DistribMulAction G V] [ContinuousSMul G V]
    {n : ℕ} {f : Cochain X V n} (hfEquiv : f ∈ equivariantCochains G n)
    (U : OpenCover X) (hf : ContinuousOn f (coverDiagonal U n)) :
    ∃ N : Set (Fin (n + 1) → X), IsInvariantDiagonalNeighborhood G n N ∧ ContinuousOn f N := by
  let N : Set (Fin (n + 1) → X) := ⋃ g : G, (fun x => g • x) '' coverDiagonal U n
  refine ⟨N, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact isOpen_iUnion fun g => isOpenMap_smul g _ (coverDiagonal_isOpen U n)
  · intro x
    obtain ⟨W, hW, hxW⟩ := U.covers x
    exact mem_iUnion.mpr ⟨1, _, ⟨W, hW, fun _ => hxW⟩, one_smul _ _⟩
  · intro g y hy
    obtain ⟨h, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨g * h, x, hx, mul_smul g h x⟩
  · intro y hy
    obtain ⟨g, x, hx, rfl⟩ := mem_iUnion.mp hy
    have hfx := hf.continuousAt ((coverDiagonal_isOpen U n).mem_nhds hx)
    have hInv : Continuous (fun y : Fin (n + 1) → X => g⁻¹ • y) := continuous_const_smul _
    have hTranslate : ContinuousAt (fun y => g • f (g⁻¹ • y)) (g • x) :=
      (hfx.comp_of_eq hInv.continuousAt (inv_smul_smul g x)).const_smul g
    have hEq : (fun y : Fin (n + 1) → X => g • f (g⁻¹ • y)) = f := by
      funext y
      calc
        g • f (g⁻¹ • y) = f (g • (g⁻¹ • y)) := (hfEquiv g (g⁻¹ • y)).symm
        _ = f y := by rw [smul_inv_smul]
    rw [hEq] at hTranslate
    exact hTranslate.continuousWithinAt

theorem solution {G : Type w} {X : Type u} {V : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [DistribMulAction G V] [ContinuousSMul G V] :
    (∀ n : ℕ, germEquivariant G (X := X) (V := V) n =
      invariantNeighborhoodCochains G (X := X) (V := V) n) ∧
    (∀ n : ℕ, Cohomology (germEquivariant G (X := X) (V := V)) n =
      Cohomology (invariantNeighborhoodCochains G (X := X) (V := V)) n) := by
  have hDegree (n : ℕ) : germEquivariant G (X := X) (V := V) n =
      invariantNeighborhoodCochains G (X := X) (V := V) n := by
    apply le_antisymm
    · intro f hf
      have hfEquiv : f ∈ equivariantCochains G n := hf.2
      obtain ⟨U, hU⟩ := mem_germCochains_iff.mp hf.1
      obtain ⟨N, hN, hCont⟩ := exists_invariantDiagonal_continuousOn hfEquiv U hU
      unfold invariantNeighborhoodCochains
      let N₀ : {N : Set (Fin (n + 1) → X) // IsInvariantDiagonalNeighborhood G n N} := ⟨N, hN⟩
      refine AddSubgroup.mem_iSup_of_mem N₀ ?_
      exact ⟨hCont, hfEquiv⟩
    · unfold invariantNeighborhoodCochains
      refine iSup_le fun N f hf => ⟨?_, hf.2⟩
      obtain ⟨U, hUN⟩ := exists_coverDiagonal_subset N.property.1 N.property.2.1
      exact mem_germCochains_iff.mpr ⟨U, (show ContinuousOn f N.val from hf.1).mono hUN⟩
  exact ⟨hDegree, fun n => congrArg (fun S => Cohomology S n) (funext hDegree)⟩
