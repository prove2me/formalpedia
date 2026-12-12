-- Prove2me | solution 1 for NearestDSM.lemma_3_12
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:02:54.792605+00:00
-- url     : https://prove2.me/submissions/2d7a3fac-38be-4361-a13c-e3cd469e548f

import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass

open Matrix NearestDSM Set

private theorem transpose_mulVec_entry {n : ℕ} (v : (Fin (n + 1) ⊕ Fin n) → ℝ)
    (a b : Fin (n + 1)) :
    ((Amat n)ᵀ *ᵥ v) (a, b) =
      v (Sum.inl b) + ∑ i : Fin n, if a = i.castSucc then v (Sum.inr i) else 0 := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Amat, ite_mul]

private theorem transpose_mulVec_injective (n : ℕ) :
    Function.Injective ((Amat n)ᵀ.mulVec) := by
  intro v w h
  have hcol (b : Fin (n + 1)) : v (Sum.inl b) = w (Sum.inl b) := by
    have hlast (i : Fin n) : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simpa [transpose_mulVec_entry, hlast] using congrFun h (Fin.last n, b)
  have hrow (i : Fin n) : v (Sum.inr i) = w (Sum.inr i) := by
    have hentry := congrFun h (i.castSucc, (0 : Fin (n + 1)))
    simpa [transpose_mulVec_entry, hcol] using hentry
  funext i
  cases i with
  | inl b => exact hcol b
  | inr a => exact hrow a

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Dual n) :
    (Set.extremePoints ℝ (equivClass Xh y)).Nonempty := by
  classical
  let P := Fin (n + 1) × Fin (n + 1)
  let coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ⊕ Fin n => ℝ)
  let L : Dual n →L[ℝ] (P → ℝ) :=
    ((Amat n)ᵀ.mulVecLin.comp coords.toLinearMap).toContinuousLinearMap
  have hL : Function.Injective L := (transpose_mulVec_injective n).comp coords.injective
  obtain ⟨_, _, hanti⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hL
  have hEmbedding : Topology.IsClosedEmbedding L := hanti.isClosedEmbedding L.uniformContinuous
  let X (z : Dual n) (i : P) : ℝ := max (Xh i.1 i.2 + L z i) 0
  let S := equivClass Xh y
  have hS : S = {z | X z = X y} := by
    ext z
    change (Xmat Xh z = Xmat Xh y) ↔ X z = X y
    constructor
    · intro hz
      funext i
      exact congrFun (congrFun hz i.1) i.2
    · intro hz
      funext a b
      exact congrFun hz (a, b)
  have hS_closed : IsClosed S := by
    rw [hS]
    exact isClosed_eq (continuous_pi fun i =>
      (continuous_const.add ((continuous_apply i).comp L.continuous)).max continuous_const)
      continuous_const
  have hy : y ∈ S := rfl
  -- The common clipped matrix gives a coordinatewise upper bound for L on the fiber.
  let U (i : P) := X y i - Xh i.1 i.2
  have hupper {z : Dual n} (hz : z ∈ S) (i : P) : L z i ≤ U i := by
    have heq : X z = X y := by
      rw [hS] at hz
      exact hz
    have h : Xh i.1 i.2 + L z i ≤ X z i := le_max_left _ _
    rw [heq] at h
    exact le_sub_iff_add_le.mpr (by simpa only [add_comm] using h)
  let f : Dual n →L[ℝ] ℝ := ∑ i : P, (ContinuousLinearMap.proj i).comp L
  have hf (z : Dual n) : f z = ∑ i : P, L z i := by simp [f]
  let K : Set (Dual n) := S ∩ {z | f y ≤ f z}
  have hyK : y ∈ K := ⟨hy, show f y ≤ f y from le_rfl⟩
  -- On this upper level set the sum of the nonnegative coordinate deficits is bounded.
  let D := (∑ i : P, U i) - f y
  have hK_box : K ⊆ L ⁻¹' Icc (fun i => U i - D) U := by
    rintro z ⟨hz, hlevel⟩
    refine ⟨fun i => ?_, hupper hz⟩
    have hsum : U i - L z i ≤ ∑ j : P, (U j - L z j) :=
      Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hupper hz j)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, ← hf] at hsum
    change f y ≤ f z at hlevel
    dsimp only [D]
    linarith
  have hK : IsCompact K :=
    (hEmbedding.isCompact_preimage isCompact_Icc).of_isClosed_subset
      (hS_closed.inter (isClosed_le continuous_const f.continuous)) hK_box
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn ⟨y, hyK⟩ f.continuous.continuousOn
  let F := f.toExposed S
  have hwF : w ∈ F := by
    refine ⟨hw.1, fun z hz => ?_⟩
    by_cases hlevel : f y ≤ f z
    · exact hmax ⟨hz, hlevel⟩
    · exact (le_of_not_ge hlevel).trans hw.2
  have hF_exposed : IsExposed ℝ S F := ContinuousLinearMap.toExposed.isExposed
  have hF : IsCompact F := hK.of_isClosed_subset (hF_exposed.isClosed hS_closed)
    (fun _ hz => ⟨hz.1, hz.2 y hy⟩)
  obtain ⟨z, hz⟩ := hF.extremePoints_nonempty ⟨w, hwF⟩
  exact ⟨z, hF_exposed.isExtreme.extremePoints_subset_extremePoints hz⟩
