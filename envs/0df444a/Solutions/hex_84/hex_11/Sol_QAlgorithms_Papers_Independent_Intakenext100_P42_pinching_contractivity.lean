-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P42.pinching_contractivity
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:44:42.072918+00:00
-- url     : https://prove2.me/submissions/34f57f54-650e-4de7-97d2-3c6090ac4890

import Definitions.hex_2e.hex_76.Def_QAlgorithms_Papers_Independent_Intakenext100_P42

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder Kronecker
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P42

/-- One nonzero column from each nonzero projector gives an independent family. -/
private theorem projector_labels {I L : Type} [Fintype I] [Fintype L] [DecidableEq I]
    (Q : L → Matrix I I ℂ) (hQ : CompleteProjectors Q) (hne : ∀ l, Q l ≠ 0) :
    Nonempty (L ↪ I) := by
  classical
  have hcol (l : L) : ∃ j, (Q l).col j ≠ 0 := by
    by_contra! hz
    apply hne l
    ext i j
    exact congrFun (hz j) i
  choose col hcol using hcol
  let v (l : L) : I → ℂ := Q l *ᵥ Pi.single (col l) 1
  have hv (l m : L) : (Q l).mulVecLin (v m) = if m = l then v l else 0 := by
    simp only [v, mulVecLin_apply, mulVec_mulVec]
    by_cases h : m = l
    · subst m
      simp [(hQ.1 l).2]
    · rw [hQ.2.1 l m (Ne.symm h), zero_mulVec, if_neg h]
  have hind : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc l
    have hl := congrArg (Q l).mulVecLin hc
    simp only [map_sum, map_smul, map_zero, hv, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at hl
    exact (smul_eq_zero.mp hl).resolve_right (by simpa [v, mulVec_single_one] using hcol l)
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Module.finrank_fintype_fun_eq_card] using hind.fintype_card_le_finrank

private theorem perm_conj {I : Type} [Fintype I] [DecidableEq I]
    (s t : Equiv.Perm I) (X : Matrix I I ℂ) :
    s.permMatrix ℂ * X * (t.permMatrix ℂ)ᴴ = X.submatrix s t := by
  rw [conjTranspose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

private theorem perm_mem_unitary {I : Type} [Fintype I] [DecidableEq I] (s : Equiv.Perm I) :
    s.permMatrix ℂ ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
    ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

private theorem traceLeft_kronecker {I : Type} [Fintype I]
    (A X : Matrix I I ℂ) : traceLeft (A ⊗ₖ X) = A.trace • X := by
  ext i j
  simp [traceLeft, Matrix.trace, Finset.sum_mul]

/-- A unitary dilation of the pinching map, with the discarded register first at the output. -/
private theorem pinching_dilation {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]
    (Q : L → Matrix I I ℂ) (hQ : CompleteProjectors Q) (tag : L ↪ I) (base : I) :
    ∃ U : Matrix.unitaryGroup (I × I) ℂ, ∀ X : Matrix I I ℂ,
      traceLeft ((U : Matrix (I × I) (I × I) ℂ) *
        (X ⊗ₖ Matrix.single base base 1) * (U : Matrix (I × I) (I × I) ℂ)ᴴ) =
          ∑ l, Q l * X * Q l := by
  classical
  let swapRegisters : Equiv.Perm (I × I) := Equiv.prodComm I I
  let swapLabel (l : L) : Equiv.Perm I := Equiv.swap base (tag l)
  let S := swapRegisters.permMatrix ℂ
  let A (l : L) := (swapLabel l).permMatrix ℂ
  let V := ∑ l, A l ⊗ₖ Q l
  have hstar (l : L) : (Q l)ᴴ = Q l := (hQ.1 l).1.eq
  have hV : V ∈ Matrix.unitaryGroup (I × I) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    dsimp only [V]
    rw [conjTranspose_sum, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, conjTranspose_kronecker, ← mul_kronecker_mul, hstar]
    calc
      _ = ∑ l, (1 : Matrix I I ℂ) ⊗ₖ Q l := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_eq_single l]
        · rw [(hQ.1 l).2]
          exact congrArg (fun T => T ⊗ₖ Q l)
            (by simpa only [star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff.mp (perm_mem_unitary (swapLabel l)))
        · intro m _ hm
          rw [hQ.2.1 l m (Ne.symm hm), kronecker_zero]
        · simp
      _ = 1 := by
        change (∑ l, kroneckerBilinear (R := ℂ) (1 : Matrix I I ℂ) (Q l)) = 1
        rw [← map_sum, hQ.2.2]
        exact one_kronecker_one
  let U : Matrix.unitaryGroup (I × I) ℂ :=
    (⟨V, hV⟩ : Matrix.unitaryGroup (I × I) ℂ) * ⟨S, perm_mem_unitary swapRegisters⟩
  refine ⟨U, fun X => ?_⟩
  let E : Matrix I I ℂ := Matrix.single base base 1
  have hS : S * (X ⊗ₖ E) * Sᴴ = (E ⊗ₖ X) := by
    rw [show S = swapRegisters.permMatrix ℂ from rfl, perm_conj]
    ext ⟨i, j⟩ ⟨k, l⟩
    exact mul_comm _ _
  have hA (l m : L) : A l * E * (A m)ᴴ = Matrix.single (tag l) (tag m) 1 := by
    change (swapLabel l).permMatrix ℂ * E * ((swapLabel m).permMatrix ℂ)ᴴ = _
    rw [perm_conj]
    have hlabel (n : L) (i : I) : base = swapLabel n i ↔ tag n = i := by
      rw [← show swapLabel n (tag n) = base from Equiv.swap_apply_right _ _]
      exact (swapLabel n).injective.eq_iff
    ext i j
    simp only [E, submatrix_apply, single_apply, hlabel]
  have htrace {L' : Type} (s : Finset L') (Y : L' → Matrix (I × I) (I × I) ℂ) :
      traceLeft (∑ l ∈ s, Y l) = ∑ l ∈ s, traceLeft (Y l) := by
    ext i j
    simp only [traceLeft, of_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  change traceLeft ((V * S) * (X ⊗ₖ E) * (V * S)ᴴ) = _
  rw [conjTranspose_mul, show (V * S) * (X ⊗ₖ E) * (Sᴴ * Vᴴ) =
      V * (S * (X ⊗ₖ E) * Sᴴ) * Vᴴ by simp only [mul_assoc], hS]
  dsimp only [V]
  simp_rw [conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, htrace,
    conjTranspose_kronecker, ← mul_kronecker_mul, hstar, hA, traceLeft_kronecker]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_eq_single l]
  · rw [trace_single_eq_same, one_smul]
  · intro m _ hm
    rw [trace_single_eq_of_ne _ _ _ (fun h => hm (tag.injective h.symm)), zero_smul]
  · simp

private theorem conjugate_density {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (hX : IsDensityMatrix X) (U : Matrix.unitaryGroup I ℂ) :
    IsDensityMatrix ((U : Matrix I I ℂ) * X * (U : Matrix I I ℂ)ᴴ) := by
  refine ⟨hX.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [trace_mul_cycle, ← star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self U, one_mul, hX.2]

theorem solution (D : DistanceFamily) (h2 : UnitaryInvariantDistance D) (h3 : F3 D)
    (h5a : F5a D) (h5b : F5b D)
    {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [Nonempty I]
    (P : K → Matrix I I ℂ) (hP : CompleteProjectors P)
    (sigma rho : Matrix I I ℂ) (hsigma : IsDensityMatrix sigma) (hrho : IsDensityMatrix rho) :
    (∑ k, D (P k * sigma * P k) (P k * rho * P k)) ≤ D sigma rho := by
  classical
  -- Zero projectors contribute zero to the pinching map. F5a is applied to the full family.
  let Q (k : {k : K // P k ≠ 0}) := P k.val
  have hsum (f : Matrix I I ℂ → Matrix I I ℂ) (hf : f 0 = 0) :
      (∑ k, f (Q k)) = ∑ k, f (P k) := by
    calc
      _ = ∑ k with P k ≠ 0, f (P k) :=
        (Finset.sum_subtype _ (Finset.mem_filter_univ (p := fun k => P k ≠ 0)) _).symm
      _ = ∑ k, f (P k) := Finset.sum_subset (Finset.filter_subset _ _) (fun k _ hk => by
        have hz : P k = 0 := by simpa using hk
        rw [hz, hf])
  have hQ : CompleteProjectors Q := by
    refine ⟨fun l => hP.1 l.val, fun l m h => hP.2.1 l.val m.val (fun e => h (Subtype.ext e)), ?_⟩
    exact (hsum id rfl).trans hP.2.2
  obtain ⟨tag⟩ := projector_labels Q hQ (fun l => l.property)
  let base : I := Classical.choice ‹Nonempty I›
  let alpha : EuclideanSpace ℂ I := ket base
  have hα : ‖alpha‖ = 1 := by
    simp [alpha, ket, EuclideanSpace.single, PiLp.norm_single]
  have hE : pureDensity alpha = Matrix.single base base 1 := by
    ext i j
    by_cases hi : i = base <;> by_cases hj : j = base <;>
      simp [alpha, ket, pureDensity, EuclideanSpace.single, PiLp.single_apply,
        hi, hj, eq_comm]
  have hAnc : IsDensityMatrix (pureDensity alpha) := by
    rw [hE]
    refine ⟨?_, trace_single_eq_same base 1⟩
    rw [← Matrix.diagonal_single]
    exact Matrix.PosSemidef.diagonal (fun i => by simp [Pi.single_apply, apply_ite])
  obtain ⟨U, hU⟩ := pinching_dilation Q hQ tag base
  let lift (X : Matrix I I ℂ) := X ⊗ₖ pureDensity alpha
  let moved (X : Matrix I I ℂ) :=
    (U : Matrix (I × I) (I × I) ℂ) * lift X * (U : Matrix (I × I) (I × I) ℂ)ᴴ
  have hlift (X : Matrix I I ℂ) (hX : IsDensityMatrix X) : IsDensityMatrix (lift X) := by
    refine ⟨hX.1.kronecker hAnc.1, ?_⟩
    dsimp only [lift]
    rw [Matrix.trace_kronecker, hX.2, hAnc.2, mul_one]
  have hmoved (X : Matrix I I ℂ) : traceLeft (moved X) = ∑ k, P k * X * P k := by
    dsimp only [moved, lift]
    rw [hE, hU]
    exact hsum (fun A => A * X * A) (by simp)
  calc
    _ = D (traceLeft (moved sigma)) (traceLeft (moved rho)) := by
      rw [hmoved, hmoved]
      exact (h5a P hP sigma rho hsigma hrho).symm
    _ ≤ D (moved sigma) (moved rho) :=
      h3 _ _ (conjugate_density _ (hlift sigma hsigma) U)
        (conjugate_density _ (hlift rho hrho) U)
    _ = D (lift sigma) (lift rho) := h2 _ _ (hlift sigma hsigma) (hlift rho hrho) U
    _ = D sigma rho := h5b sigma rho hsigma hrho alpha hα
