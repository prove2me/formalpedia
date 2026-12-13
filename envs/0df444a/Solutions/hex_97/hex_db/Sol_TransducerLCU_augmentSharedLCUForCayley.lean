-- Prove2me | solution 1 for TransducerLCU.augmentSharedLCUForCayley
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T14:05:18.78647+00:00
-- url     : https://prove2.me/submissions/98d6e7b5-28d3-45b3-ad13-a9e5831cd616

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

private def reorder {A B C : Type} : (A × B) × C ≃ A × (B × C) := Equiv.prodAssoc A B C

private def liftB {Sig Sys : Type} (M : Matrix (Sig × Sys) (Sig × Sys) ℂ) :
    Matrix ((Bool × Sig) × Sys) ((Bool × Sig) × Sys) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ M).submatrix reorder reorder

private theorem liftB_entry {Sig Sys : Type}
    (M : Matrix (Sig × Sys) (Sig × Sys) ℂ) (a b : (Bool × Sig) × Sys) :
    liftB M a b = if a.1.1 = b.1.1 then M (a.1.2, a.2) (b.1.2, b.2) else 0 := by
  simp [liftB, reorder, Matrix.kronecker_apply, Matrix.one_apply, ite_mul]

private theorem liftB_mul {Sig Sys : Type} [Fintype Sig] [Fintype Sys]
    (M N : Matrix (Sig × Sys) (Sig × Sys) ℂ) : liftB (M * N) = liftB M * liftB N := by
  unfold liftB
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

private theorem liftB_star {Sig Sys : Type} (M : Matrix (Sig × Sys) (Sig × Sys) ℂ) :
    liftB Mᴴ = (liftB M)ᴴ := by
  unfold liftB
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

private theorem liftB_one {Sig Sys : Type} [DecidableEq Sig] [DecidableEq Sys] :
    liftB (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ) = 1 := by
  unfold liftB
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem liftB_unitary {Sig Sys : Type} [Fintype Sig] [Fintype Sys]
    [DecidableEq Sig] [DecidableEq Sys] (M : Matrix (Sig × Sys) (Sig × Sys) ℂ)
    (hM : M ∈ Matrix.unitaryGroup _ ℂ) : liftB M ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change liftB M * (liftB M)ᴴ = 1
  have hh : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  rw [← liftB_star, ← liftB_mul, hh, liftB_one]

private theorem liftB_circuit {Sig Sys : Type} [Fintype Sig] [Fintype Sys]
    [DecidableEq Sig] [DecidableEq Sys] {L : ℕ}
    (G : Fin (L + 1) → Matrix (Sig × Sys) (Sig × Sys) ℂ)
    (Q : Fin L → Matrix (Sig × Sys) (Sig × Sys) ℂ) :
    circuitProd (fun j => liftB (G j)) (fun k => liftB (Q k)) = liftB (circuitProd G Q) := by
  have hf (xs : List (Matrix (Sig × Sys) (Sig × Sys) ℂ))
      (acc : Matrix (Sig × Sys) (Sig × Sys) ℂ) :
      (xs.map liftB).foldl (fun V M => M * V) (liftB acc) =
        liftB (xs.foldl (fun V M => M * V) acc) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons g gs ih => simp only [List.map_cons, List.foldl_cons, ← liftB_mul, ih]
  have hlist :
      (List.ofFn fun k : Fin L => liftB (G k.succ) * liftB (Q k)) =
        (List.ofFn fun k : Fin L => G k.succ * Q k).map liftB := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext k
    exact (liftB_mul _ _).symm
  unfold circuitProd
  rw [hlist]
  exact hf _ _

private abbrev AugI (Ix : Type) := Ix ⊕ Fin 2

private def augC {Ix : Type} (C : Ix → ℕ) : AugI Ix → ℕ
  | .inl j => C j
  | .inr _ => 0

private def augSlots {Ix : Type} (C : Ix → ℕ) :
    (Σ j : AugI Ix, Fin (augC C j)) ≃ (Σ j : Ix, Fin (C j)) where
  toFun
    | ⟨.inl j, k⟩ => ⟨j, k⟩
    | ⟨.inr _, k⟩ => Fin.elim0 k
  invFun x := ⟨.inl x.1, x.2⟩
  left_inv := by
    rintro ⟨j | k, t⟩
    · rfl
    · exact Fin.elim0 t
  right_inv := by rintro ⟨j, t⟩; rfl

private def slotLayout {Ix Sig Sys : Type} (C : Ix → ℕ) :
    ((Σ j : AugI Ix, Fin (augC C j)) × ((Bool × Sig) × Sys)) ≃
      (((Σ j : Ix, Fin (C j)) × (Sig × Sys)) × Bool) :=
  (Equiv.prodCongr (augSlots C) reorder).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)

private theorem unitary_submatrix_iff
    {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (e : S ≃ R) (U : Matrix R R ℂ) :
    U.submatrix e e ∈ Matrix.unitaryGroup S ℂ ↔ U ∈ Matrix.unitaryGroup R ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  change U.submatrix e e * (U.submatrix e e)ᴴ = 1 ↔ U * Uᴴ = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.submatrix_one_equiv e]
  constructor
  · intro h
    have hh := congrArg (fun A : Matrix S S ℂ => A.submatrix e.symm e.symm) h
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using hh
  · exact fun h => congrArg (fun M : Matrix R R ℂ => M.submatrix e e) h


open Matrix TransducerLCU

private theorem blockDiagonalUnitary
    {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
    (M : B → Matrix W W ℂ) (h : ∀ b, M b ∈ Matrix.unitaryGroup W ℂ) :
    Matrix.blockDiagonal M ∈ Matrix.unitaryGroup (W × B) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.blockDiagonal M * (Matrix.blockDiagonal M)ᴴ = 1
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  have hIdentity : (fun b => M b * (M b)ᴴ) = (1 : B → Matrix W W ℂ) := by
    funext b
    exact Matrix.mem_unitaryGroup_iff.mp (h b)
  change Matrix.blockDiagonal (fun b => M b * (M b)ᴴ) = 1
  rw [hIdentity, Matrix.blockDiagonal_one]


open Matrix WithLp
open scoped InnerProductSpace

private theorem unitaryPrepWeights {B : Type} [Fintype B] [DecidableEq B]
    (b0 : B) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b) (hs : ∑ b, q b = 1) :
    ∃ U : Matrix B B ℂ, U ∈ Matrix.unitaryGroup B ℂ ∧
      ∀ b, U b b0 = (Real.sqrt (q b) : ℂ) := by
  let E := EuclideanSpace ℂ B
  let x : E := toLp 2 (fun b => (Real.sqrt (q b) : ℂ))
  have hnorm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ b, ‖(Real.sqrt (q b) : ℂ)‖ ^ 2) = 1
    simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt, hq, hs]
  let s : Set B := {b0}
  have hx : Orthonormal ℂ (s.domRestrict (fun _ => x)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by
      apply Subtype.ext
      exact i.property.trans j.property.symm
    subst j
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, hnorm]
  have hdim : Module.finrank ℂ E = Fintype.card B :=
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun B ℂ).toBasis
  obtain ⟨b, hb⟩ := hx.exists_orthonormalBasis_extension_of_card_eq hdim
  let std := EuclideanSpace.basisFun B ℂ
  use std.toBasis.toMatrix b, std.toMatrix_orthonormalBasis_mem_unitary b
  intro i
  rw [Module.Basis.toMatrix_apply, hb b0 rfl]
  rfl

open Matrix TransducerLCU


private def bitLayout {A : Type} : Bool × A ≃ A ⊕ A where
  toFun p := if p.1 then .inr p.2 else .inl p.2
  invFun x := x.elim (fun a => (false, a)) (fun a => (true, a))
  left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

set_option maxHeartbeats 650000 in
private theorem hermitianDilation {A : Type} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℂ) (hM : Mᴴ = M) (hNorm : ‖M‖ ≤ 1) :
    ∃ U : Matrix (Bool × A) (Bool × A) ℂ, IsHermitianBlockEncoding U false M := by
  let hY : M.IsHermitian := hM
  let z : A → ℝ := hY.eigenvalues
  let φ : Matrix A A ℂ ≃⋆ₐ[ℂ] Matrix A A ℂ :=
    Unitary.conjStarAlgAut ℂ _ hY.eigenvectorUnitary
  let v : A → ℂ := fun a => (z a : ℂ)
  let d : A → ℂ := fun a => (Real.sqrt (1 - (z a)^2) : ℂ)
  let K := φ (Matrix.diagonal d)
  have he : M = φ (Matrix.diagonal v) := hY.spectral_theorem
  have hn : ‖v‖ ≤ 1 := by
    have hh := StarAlgEquiv.norm_map φ (Matrix.diagonal v)
    rw [← he, Matrix.l2_opNorm_diagonal] at hh
    rwa [← hh]
  have hz (a : A) : |z a| ≤ 1 := by
    have ha := (norm_le_pi_norm v a).trans hn
    simpa [v, Complex.norm_real, Real.norm_eq_abs] using ha
  have hK : Kᴴ = K := by
    change star (φ (Matrix.diagonal d)) = φ (Matrix.diagonal d)
    rw [← map_star]
    congr 1
    change (Matrix.diagonal d)ᴴ = _
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext a
    simp [d, RCLike.star_def]
  have hSwap : M * K = K * M := by
    rw [he]
    change φ (Matrix.diagonal v) * φ (Matrix.diagonal d) =
      φ (Matrix.diagonal d) * φ (Matrix.diagonal v)
    rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    apply congrArg φ
    apply congrArg Matrix.diagonal
    funext a
    exact mul_comm (v a) (d a)
  have hSq : M * M + K * K = 1 := by
    rw [he]
    change φ (Matrix.diagonal v) * φ (Matrix.diagonal v) +
      φ (Matrix.diagonal d) * φ (Matrix.diagonal d) = 1
    rw [← map_mul, ← map_mul, ← map_add, ← map_one φ, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, ← Matrix.diagonal_one]
    apply congrArg φ
    apply congrArg Matrix.diagonal
    funext a
    have hza : (z a)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hz a)
    have h := Real.mul_self_sqrt (sub_nonneg.mpr hza)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply, v, d]
    exact_mod_cast (show z a * z a +
      Real.sqrt (1 - (z a)^2) * Real.sqrt (1 - (z a)^2) = 1 by rw [h]; ring)
  let U := Matrix.fromBlocks M K K (-M)
  have hUs : Uᴴ = U := by simp [U, Matrix.fromBlocks_conjTranspose, hM, hK]
  have hU : U ∈ Matrix.unitaryGroup (A ⊕ A) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change U * Uᴴ = 1
    rw [hUs]
    unfold U
    simp [Matrix.fromBlocks_multiply, hSq, hSwap, add_comm, Matrix.fromBlocks_one]
  refine ⟨U.submatrix bitLayout bitLayout, (unitary_submatrix_iff _ _).mpr hU, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, hUs]
  · rfl

private def spreadSig {Sig A : Type} :
    (Bool × Sig) × A ≃ (Bool × A) × Sig where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv := by rintro ⟨⟨b, s⟩, a⟩; rfl
  right_inv := by rintro ⟨⟨b, a⟩, s⟩; rfl

private theorem varyingSignalDilation {Sig A : Type} [Fintype Sig] [DecidableEq Sig]
    [Fintype A] [DecidableEq A] (sig0 : Sig) (M : Matrix A A ℂ)
    (hM : Mᴴ = M) (hNorm : ‖M‖ ≤ 1) :
    ∃ U : Matrix ((Bool × Sig) × A) ((Bool × Sig) × A) ℂ,
      IsHermitianBlockEncoding U (false, sig0) M := by
  obtain ⟨U, hU, hUs, hUb⟩ := hermitianDilation M hM hNorm
  let B := Matrix.blockDiagonal (fun _ : Sig => U)
  have hB : B ∈ Matrix.unitaryGroup _ ℂ := blockDiagonalUnitary _ fun _ => hU
  refine ⟨B.submatrix spreadSig spreadSig, (unitary_submatrix_iff _ _).mpr hB, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix]
    have hb : Bᴴ = B := by simp [B, hUs]
    rw [hb]
  · ext a b
    simpa [blockOf, B, spreadSig, Matrix.blockDiagonal_apply] using
      congrFun (congrFun hUb a) b

private def addFreeBranches {Sys Sig Ix : Type}
    [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig] {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r)
    (F Z : Matrix ((Bool × Sig) × Sys) ((Bool × Sig) × Sys) ℂ)
    (hF : F ∈ Matrix.unitaryGroup _ ℂ) (hZ : Z ∈ Matrix.unitaryGroup _ ℂ) :
    SharedCircuits ((Bool × Sig) × Sys) (AugI Ix) r where
  C := augC D.C
  G
    | .inl j, k => liftB (D.G j k)
    | .inr j, _ => if j = 0 then F else Z
  G_unitary := by
    intro j k
    cases j with
    | inl j => exact liftB_unitary _ (D.G_unitary j k)
    | inr j =>
      change (if j = 0 then F else Z) ∈ Matrix.unitaryGroup _ ℂ
      split_ifs <;> assumption
  label
    | .inl j, k => D.label j k
    | .inr _, k => Fin.elim0 k

private theorem slotUnitary {H Ix : Type} [Fintype H] [DecidableEq H]
    [Fintype Ix] [DecidableEq Ix] {r : ℕ} (D : SharedCircuits H Ix r)
    (P : Fin r → Matrix H H ℂ) (hP : ∀ i, P i ∈ Matrix.unitaryGroup _ ℂ) :
    D.selQ P ∈ Matrix.unitaryGroup _ ℂ := by
  let B := Matrix.blockDiagonal (fun j : D.SelIdx => D.Q P j.1 j.2)
  have hB : B ∈ Matrix.unitaryGroup _ ℂ := by
    apply blockDiagonalUnitary
    intro j
    unfold SharedCircuits.Q
    split_ifs
    · apply Matrix.mem_unitaryGroup_iff.mpr
      change (P (D.label j.1 j.2).1)ᴴ * ((P (D.label j.1 j.2).1)ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (hP _)
    · exact hP _
  exact (unitary_submatrix_iff (Equiv.prodComm _ _) B).mpr hB

set_option maxHeartbeats 850000 in
theorem solution
    (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
    (F : Matrix Sys Sys ℂ) (u : Ix → ℝ) (b : ℝ)
    (hF : Fᴴ = F) (hb : ‖F‖ ≤ b) (hu : ∀ j, 0 ≤ u j) (hD : 1 ≤ D.Cmax)
    (hR : 0 < b + ∑ j, u j) :
    let R : ℝ := b + ∑ j, u j
    let W : ℝ := ∑ j, u j * D.C j
    let O := D.SelIdx × (Sig × Sys)
    let Ix' := Ix ⊕ Fin 2
    let Sig' := Bool × Sig
    let i0 : Ix' := Sum.inr 0
    ∃ (D' : SharedCircuits (Sig' × Sys) Ix' r) (q : Ix' → ℝ)
      (Up : Matrix Ix' Ix' ℂ) (s : (D'.SelIdx × (Sig' × Sys)) ≃ O × Bool),
      D'.Cmax = D.Cmax ∧ (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧
      (∑ j, q j * D'.C j) = W / (4 * R) ∧
      Up ∈ Matrix.unitaryGroup Ix' ℂ ∧ (∀ j, Up j i0 = (Real.sqrt (q j) : ℂ)) ∧
      (Nonempty O ∨ IsEmpty (Ix' × (Sig' × Sys))) ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
        (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (blockOf (D.U P j) sig0)) →
        let Y := ((4 * R)⁻¹ : ℂ) • (F + ∑ j, (u j : ℂ) • blockOf (D.U P j) sig0)
        D.selQ P ∈ Matrix.unitaryGroup O ℂ ∧ Yᴴ = Y ∧
        ∃ (P' : Fin r → Matrix (Sig' × Sys) (Sig' × Sys) ℂ) (H' : Ix' → Matrix Sys Sys ℂ),
          (∀ i, P' i ∈ Matrix.unitaryGroup (Sig' × Sys) ℂ) ∧
          (∀ j, IsHermitianBlockEncoding (D'.U P' j) (false, sig0) (H' j)) ∧
          D'.selQ P' = callOp s false (fun _ => true) (D.selQ P) ∧
          (∑ j, (q j : ℂ) • H' j) = Y := by
  classical
  dsimp only
  let R : ℝ := b + ∑ j, u j
  let W : ℝ := ∑ j, u j * D.C j
  let A : Matrix Sys Sys ℂ := ((b : ℂ)⁻¹) • F
  have hb₀ : 0 ≤ b := (norm_nonneg F).trans hb
  have hAherm : Aᴴ = A := by simp [A, Matrix.conjTranspose_smul, hF]
  have hAnorm : ‖A‖ ≤ 1 := by
    by_cases hz : b = 0
    · simp [A, hz]
    · have hpos : 0 < b := lt_of_le_of_ne hb₀ (Ne.symm hz)
      unfold A
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb₀]
      exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hb₀)).trans_eq (inv_mul_cancel₀ hz)
  have hAscale : (b : ℂ) • A = F := by
    by_cases hz : b = 0
    · have hzero : F = 0 := norm_le_zero_iff.mp (by simpa [hz] using hb)
      simp [hz, hzero]
    · have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hz
      simp [A, smul_smul, hbc]
  obtain ⟨Uf, hUf, hUfs, hUfb⟩ := varyingSignalDilation sig0 A hAherm hAnorm
  obtain ⟨Uz, hUz, hUzs, hUzb⟩ := varyingSignalDilation sig0 (0 : Matrix Sys Sys ℂ)
    (by simp) (by simp)
  let D' := addFreeBranches D Uf Uz hUf hUz
  let q : AugI Ix → ℝ := Sum.elim (fun j => u j / (4 * R)) (fun k => if k = 0 then b / (4 * R) else 3 / 4)
  have hq : ∀ j, 0 ≤ q j := by
    rintro (j | k)
    · exact div_nonneg (hu j) (by positivity)
    · change 0 ≤ if k = 0 then b / (4 * R) else 3 / 4
      split_ifs <;> positivity
  have hq1 : ∑ j, q j = 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ j, u j / (4 * R)) + (∑ k : Fin 2, if k = 0 then b / (4 * R) else 3 / 4) = 1
    rw [← Finset.sum_div, Fin.sum_univ_two]
    norm_num
    have hr : R ≠ 0 := ne_of_gt hR
    have hh : b + ∑ j, u j = R := rfl
    field_simp [hr]
    linarith
  have hmean : ∑ j, q j * D'.C j = W / (4 * R) := by
    rw [Fintype.sum_sum_type]
    change (∑ j, (u j / (4 * R)) * D.C j) +
      (∑ k : Fin 2, (if k = 0 then b / (4 * R) else 3 / 4) * ((0 : ℕ) : ℝ)) = W / (4 * R)
    simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero, div_mul_eq_mul_div, ← Finset.sum_div]
    rfl
  have hmax : D'.Cmax = D.Cmax := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro (j | k) _
      · exact Finset.le_sup (f := D.C) (Finset.mem_univ j)
      · exact Nat.zero_le _
    · apply Finset.sup_le
      intro j _
      exact Finset.le_sup (f := D'.C) (Finset.mem_univ (.inl j))
  obtain ⟨Up, hUp, hcol⟩ := unitaryPrepWeights (.inr (0 : Fin 2)) q hq hq1
  let s := slotLayout (Sig := Sig) (Sys := Sys) D.C
  have hO : Nonempty (D.SelIdx × (Sig × Sys)) ∨ IsEmpty (AugI Ix × ((Bool × Sig) × Sys)) := by
    by_cases hs : Nonempty Sys
    · left
      obtain ⟨x⟩ := hs
      have hj : ∃ j, 0 < D.C j := by
        by_contra hn
        push_neg at hn
        have hbad : D.Cmax ≤ 0 := Finset.sup_le fun j _ => hn j
        omega
      obtain ⟨j,hj⟩ := hj
      exact ⟨⟨⟨j, ⟨0,hj⟩⟩, sig0, x⟩⟩
    · right
      exact ⟨fun x => hs ⟨x.2.2⟩⟩
  refine ⟨D', q, Up, s, hmax, hq, hq1, hmean, hUp, hcol, hO, ?_⟩
  intro P hP hH
  let P' : Fin r → Matrix ((Bool × Sig) × Sys) ((Bool × Sig) × Sys) ℂ :=
    fun k => liftB (P k)
  let H (j : Ix) := blockOf (D.U P j) sig0
  let H' : AugI Ix → Matrix Sys Sys ℂ :=
    Sum.elim H (fun k => if k = 0 then A else 0)
  have hslot (j : Ix) (k : Fin (D.C j)) :
      D'.Q P' (.inl j) k = liftB (D.Q P j k) := by
    unfold SharedCircuits.Q
    change (if (D.label j k).2 then (liftB (P (D.label j k).1))ᴴ
      else liftB (P (D.label j k).1)) =
      liftB (if (D.label j k).2 then (P (D.label j k).1)ᴴ else P (D.label j k).1)
    split_ifs <;> simp [liftB_star]
  have hU (j : Ix) : D'.U P' (.inl j) = liftB (D.U P j) := by
    unfold SharedCircuits.U
    change circuitProd (fun k => liftB (D.G j k)) (D'.Q P' (.inl j)) =
      liftB (circuitProd (D.G j) (D.Q P j))
    have hs : D'.Q P' (.inl j) = fun k : Fin (D'.C (.inl j)) => liftB (D.Q P j k) := by
      funext k
      exact hslot j k
    rw [hs]
    exact liftB_circuit (D.G j) (D.Q P j)
  have hFree (k : Fin 2) : D'.U P' (.inr k) = if k = 0 then Uf else Uz := by
    change circuitProd (L := 0) (fun _ => if k = 0 then Uf else Uz) _ = _
    simp [circuitProd]
  have hH' : ∀ j, IsHermitianBlockEncoding (D'.U P' j) (false, sig0) (H' j) := by
    rintro (j | k)
    · rw [hU j]
      refine ⟨liftB_unitary _ (hH j).1, ?_, ?_⟩
      · rw [← liftB_star, (hH j).2.1]
      · ext a b
        simp [blockOf, H', H, liftB_entry]
    · rw [hFree k]
      change IsHermitianBlockEncoding (if k = 0 then Uf else Uz) (false, sig0) (if k = 0 then A else 0)
      split_ifs
      · exact ⟨hUf, hUfs, hUfb⟩
      · exact ⟨hUz, hUzs, hUzb⟩
  have hSel : D'.selQ P' = callOp s false (fun _ => true) (D.selQ P) := by
    ext a b
    obtain ⟨⟨j | k, jslot⟩, ⟨⟨c, x⟩, xa⟩⟩ := a
    · obtain ⟨⟨l | k, lslot⟩, ⟨⟨d, y⟩, ya⟩⟩ := b
      · have heq : (⟨Sum.inl j, jslot⟩ : D'.SelIdx) = ⟨Sum.inl l, lslot⟩ ↔
            (⟨j, jslot⟩ : D.SelIdx) = ⟨l, lslot⟩ :=
          (augSlots D.C).injective.eq_iff.symm
        simp only [SharedCircuits.selQ, heq]
        change _ = if c = d then
          (if (⟨j, jslot⟩ : D.SelIdx) = ⟨l, lslot⟩ then (D.Q P j jslot) (x, xa) (y, ya) else 0) else 0
        by_cases h : (⟨j, jslot⟩ : D.SelIdx) = ⟨l, lslot⟩
        · rw [if_pos h, hslot j jslot, liftB_entry, if_pos h]
        · simp [h]
      · exact Fin.elim0 lslot
    · exact Fin.elim0 jslot
  let Y : Matrix Sys Sys ℂ := ((4 * R)⁻¹ : ℂ) • (F + ∑ j, (u j : ℂ) • H j)
  have hHermH (j : Ix) : (H j)ᴴ = H j := by
    ext a b
    exact congrFun (congrFun (hH j).2.1 (sig0, a)) (sig0, b)
  have hY : Yᴴ = Y := by
    unfold Y
    simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hF, hHermH]
  have hdiv (t : ℝ) : ((t / (4 * R) : ℝ) : ℂ) = ((4 * R)⁻¹ : ℂ) * (t : ℂ) := by
    push_cast
    ring
  have hYsum : ∑ j, (q j : ℂ) • H' j = Y := by
    rw [Fintype.sum_sum_type]
    change (∑ j, ((u j / (4 * R) : ℝ) : ℂ) • H j) +
      (∑ k : Fin 2, ((if k = 0 then b / (4 * R) else 3 / 4 : ℝ) : ℂ) • (if k = 0 then A else 0)) = Y
    rw [Fin.sum_univ_two]
    have hone : (1 : Fin 2) ≠ 0 := by decide
    simp only [if_true, if_neg hone, smul_zero, add_zero]
    simp_rw [hdiv, ← smul_smul]
    rw [← Finset.smul_sum, hAscale]
    unfold Y
    rw [smul_add, add_comm]
  exact ⟨slotUnitary D P hP, hY, P', H', fun k => liftB_unitary _ (hP k), hH', hSel, hYsum⟩
