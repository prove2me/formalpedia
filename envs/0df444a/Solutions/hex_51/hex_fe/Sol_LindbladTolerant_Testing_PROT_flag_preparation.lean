-- Prove2me | solution 1 for LindbladTolerant.Testing.PROT.flag_preparation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:13:03.943123+00:00
-- url     : https://prove2.me/submissions/3cb77a4e-4379-4acc-9f75-4c3f541d682b

import Definitions.hex_69.hex_6f.Def_LindbladTolerant_Testing_algorithm

set_option autoImplicit false
open scoped ComplexOrder Matrix BigOperators
noncomputable section

namespace LindbladTolerant.Testing.FPR
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false

section gen
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

def pair (P : Op (I × J)) (Y : Op K) : Op (I × (J × K)) :=
  fun i j => P (i.1, i.2.1) (j.1, j.2.1) * Y i.2.2 j.2.2

lemma pair_mul (P P' : Op (I × J)) (Y Y' : Op K) :
    pair P Y * pair P' Y' = pair (P * P') (Y * Y') := by
  ext i j
  simp only [pair, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

lemma pair_conjTranspose (P : Op (I × J)) (Y : Op K) : (pair P Y)ᴴ = pair Pᴴ Yᴴ := by
  ext i j; simp [pair, Matrix.conjTranspose_apply]

lemma pair_one : pair (1 : Op (I × J)) (1 : Op K) = 1 := by
  ext ⟨a, b, k⟩ ⟨a', b', k'⟩
  simp only [pair, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : k = k' <;> simp [h1, h2, h3]

lemma pair_add (P P' : Op (I × J)) (Y : Op K) : pair (P + P') Y = pair P Y + pair P' Y := by
  ext i j; simp [pair, add_mul]

lemma pair_smul (c : ℂ) (P : Op (I × J)) (Y : Op K) : pair (c • P) Y = c • pair P Y := by
  ext i j; simp [pair, mul_assoc]

lemma trace_pair (P : Op (I × J)) (Y : Op K) : (pair P Y).trace = P.trace * Y.trace := by
  simp only [Matrix.trace, Matrix.diag, pair, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

lemma tensorId_pair (g : Super I I) (P : Op (I × J)) (Y : Op K) :
    tensorId g (pair P Y) = pair (tensorId g P) Y := by
  ext i j; simp [tensorId, pair, Finset.sum_mul, mul_assoc]

lemma tensorId_smul_right (g : Super I I) (c : ℂ) (x : Op (I × K)) :
    tensorId g (c • x) = c • tensorId g x := by
  ext i j; simp only [tensorId, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma applySuper_conjugation (l : Matrix J I ℂ) (x : Op I) :
    applySuper (conjugation l) x = l * x * lᴴ := by
  ext i j
  simp only [applySuper, conjugation, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma applySuper_add (g h : Super I J) (x : Op I) :
    applySuper (g + h) x = applySuper g x + applySuper h x := by
  ext i j; simp [applySuper, add_mul, Finset.sum_add_distrib]

lemma applySuper_zero (x : Op I) : applySuper (0 : Super I J) x = 0 := by
  ext i j; simp [applySuper]

lemma applySuper_sum {ι : Type} (s : Finset ι) (g : ι → Super I J) (x : Op I) :
    applySuper (∑ a ∈ s, g a) x = ∑ a ∈ s, applySuper (g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [applySuper_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, applySuper_add, ih]

lemma tensorId_add' (g h : Super I J) (x : Op (I × K)) :
    tensorId (g + h) x = tensorId g x + tensorId h x := by
  ext i j; simp [tensorId, add_mul, Finset.sum_add_distrib]

lemma tensorId_zero' (x : Op (I × K)) : tensorId (0 : Super I J) x = 0 := by
  ext i j; simp [tensorId]

lemma tensorId_sum {ι : Type} (s : Finset ι) (g : ι → Super I J) (x : Op (I × K)) :
    tensorId (∑ a ∈ s, g a) x = ∑ a ∈ s, tensorId (g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorId_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorId_add', ih]

def ampL (l : Matrix J I ℂ) : Matrix (J × K) (I × K) ℂ :=
  fun u v => l u.1 v.1 * if u.2 = v.2 then 1 else 0

lemma tensorId_conjugation (l : Matrix J I ℂ) (x : Op (I × K)) :
    tensorId (conjugation l) x = ampL (K := K) l * x * (ampL (K := K) l)ᴴ := by
  ext i j
  simp [tensorId, conjugation, ampL, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

lemma isCP_conjugation (l : Matrix J I ℂ) : IsCP (conjugation l) := by
  intro r x hx
  rw [tensorId_conjugation (K := Fin r)]
  exact hx.mul_mul_conjTranspose_same _

lemma isCP_sum {ι : Type} (s : Finset ι) (g : ι → Super I J) (h : ∀ a ∈ s, IsCP (g a)) :
    IsCP (∑ a ∈ s, g a) := by
  intro r x hx
  rw [tensorId_sum]
  exact Matrix.posSemidef_sum s fun a ha => h a ha r x hx

lemma tensorId_psd_of_isCP (g : Super I I) (hg : IsCP g) (x : Op (I × K)) (hx : x.PosSemidef) :
    (tensorId g x).PosSemidef := by
  let e := Fintype.equivFin K
  have h1 : (x.submatrix (Prod.map id e.symm) (Prod.map id e.symm)).PosSemidef := hx.submatrix _
  have h2 := hg _ _ h1
  have hs : tensorId g (x.submatrix (Prod.map id e.symm) (Prod.map id e.symm)) =
      (tensorId g x).submatrix (Prod.map id e.symm) (Prod.map id e.symm) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [tensorId, Matrix.submatrix_apply]
  rw [hs] at h2
  have h3 := h2.submatrix (Prod.map id e)
  have : ((tensorId g x).submatrix (Prod.map id e.symm) (Prod.map id e.symm)).submatrix
      (Prod.map id e) (Prod.map id e) = tensorId g x := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp
  rwa [this] at h3

/-- product operator on functions -/
def prodOp {C : ℕ} (Z : Fin C → Op I) : Op (Fin C → I) :=
  Matrix.of (fun i j => ∏ c, Z c (i c) (j c))

lemma trace_prodOp {C : ℕ} (Z : Fin C → Op I) : (prodOp Z).trace = ∏ c, (Z c).trace := by
  simp only [Matrix.trace, Matrix.diag, prodOp, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma prodOp_update {C : ℕ} (Z : Fin C → Op I) (c : Fin C) (N : Op I) (y y' : Fin C → I) :
    prodOp (Function.update Z c N) y y' = N (y c) (y' c) * ∏ d ∈ {c}ᶜ, Z d (y d) (y' d) := by
  simp only [prodOp, Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_compl c]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun d hd => ?_
  have : d ≠ c := by simpa using hd
  simp [Function.update_of_ne this]

lemma prodOp_at_update {C : ℕ} (Z : Fin C → Op I) (c : Fin C) (u : I) (y y' : Fin C → I) :
    prodOp Z (Function.update y c u) (Function.update y' c u) =
      Z c u u * ∏ d ∈ {c}ᶜ, Z d (y d) (y' d) := by
  simp only [prodOp, Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_compl c]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun d hd => ?_
  have : d ≠ c := by simpa using hd
  simp [Function.update_of_ne this]

end gen

end LindbladTolerant.Testing.FPR

namespace LindbladTolerant.Testing.FPR
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false

section phis
variable {I : Type} [Fintype I] [DecidableEq I]

lemma outer_mul_outer (a b c d : I → ℂ) :
    outer a b * outer c d = (∑ k, star (b k) * c k) • outer a d := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma outer_mul_mul_outer (a b c d : I → ℂ) (M : Op I) :
    outer a b * M * outer c d = (∑ k, ∑ l, star (b k) * M k l * c l) • outer a d := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma trace_outer_mul (a b : I → ℂ) (M : Op I) :
    (outer a b * M).trace = ∑ k, ∑ l, star (b k) * M k l * a l := by
  simp only [Matrix.trace, Matrix.diag, outer, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma outer_conjTranspose (a b : I → ℂ) : (outer a b)ᴴ = outer b a := by
  ext i j; simp [outer, Matrix.conjTranspose_apply, mul_comm]

lemma trace_outer (a b : I → ℂ) : (outer a b).trace = ∑ k, star (b k) * a k := by
  simp only [Matrix.trace, Matrix.diag, outer]
  refine Finset.sum_congr rfl fun _ _ => by ring

variable [Nonempty I]

lemma phi_norm : ∑ k, star ((phi : I × I → ℂ) k) * phi k = 1 := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hs : ((Real.sqrt (Fintype.card I : ℝ) : ℂ)) * (Real.sqrt (Fintype.card I : ℝ) : ℂ)
      = (Fintype.card I : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN.le]; simp
  have hs0 : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Fintype.sum_prod_type]
  simp only [phi, ket, Matrix.one_apply]
  have : ∀ a b : I, star (((if a = b then 1 else 0 : ℂ)) / (Real.sqrt (Fintype.card I : ℝ) : ℂ)) *
      ((if a = b then 1 else 0 : ℂ) / (Real.sqrt (Fintype.card I : ℝ) : ℂ)) =
      if a = b then (Fintype.card I : ℂ)⁻¹ else 0 := by
    intro a b
    split_ifs
    · simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, one_mul, hs, one_div]
    · simp
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma phiP_herm : (phiProjector : Op (I × I))ᴴ = phiProjector := by
  simp [phiProjector, outer_conjTranspose]

lemma phiP_trace : (phiProjector : Op (I × I)).trace = 1 := by
  rw [phiProjector, trace_outer, phi_norm]

lemma phiP_sandwich (M : Op (I × I)) :
    phiProjector * M * phiProjector = (phiProjector * M).trace • phiProjector := by
  rw [phiProjector, outer_mul_mul_outer, trace_outer_mul]

lemma phiP_idem : (phiProjector : Op (I × I)) * phiProjector = phiProjector := by
  have := phiP_sandwich (I := I) 1
  rw [Matrix.mul_one, phiP_trace, one_smul] at this
  exact this

lemma orth_herm : (orthogonalProjector : Op (I × I))ᴴ = orthogonalProjector := by
  simp [orthogonalProjector, Matrix.conjTranspose_sub, phiP_herm]

lemma orth_idem : (orthogonalProjector : Op (I × I)) * orthogonalProjector = orthogonalProjector := by
  simp only [orthogonalProjector, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, phiP_idem]
  abel

lemma phiP_add_orth : (phiProjector : Op (I × I)) + orthogonalProjector = 1 := by
  simp [orthogonalProjector]

lemma phiP_psd : (phiProjector : Op (I × I)).PosSemidef := by
  have h := (Matrix.PosSemidef.one (n := I × I) (R := ℂ)).mul_mul_conjTranspose_same
    (phiProjector : Op (I × I))
  rwa [Matrix.mul_one, phiP_herm, phiP_idem] at h

lemma choi_eq_tensorId (g : Super I I) : choi g = tensorId g phiProjector := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hs : ((Real.sqrt (Fintype.card I : ℝ) : ℂ)) * (Real.sqrt (Fintype.card I : ℝ) : ℂ)
      = (Fintype.card I : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN.le]; simp
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [choi, tensorId, phiProjector, outer, phi, ket, Matrix.one_apply]
  rw [Finset.sum_eq_single b (fun r _ hr => by simp [hr]) (by simp)]
  rw [Finset.sum_eq_single b' (fun r _ hr => by simp [hr]) (by simp)]
  simp only [if_true, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
  rw [div_mul_div_comm, one_mul, hs, mul_one_div]

end phis

section model
variable {n C : ℕ}

abbrev SR (n : ℕ) := Qubits n × Qubits n
abbrev Sl (n C : ℕ) := Fin C → Qubits n × Qubits n
abbrev Xs (n C : ℕ) := Qubits n × (Qubits n × Sl n C)

def P0 : Matrix (Xs n C) (Xs n C) ℂ := pair phiProjector (1 : Op (Sl n C))
def Q0 : Matrix (Xs n C) (Xs n C) ℂ := pair orthogonalProjector (1 : Op (Sl n C))
def delta (v : SR n) : SR n → ℂ := fun j => if j = v then 1 else 0
def Tv (v : SR n) : Matrix (Xs n C) (Xs n C) ℂ := pair (outer phi (delta v)) (1 : Op (Sl n C))
def kap (c : Fin C) (u : SR n) (y : Sl n C) : Xs n C :=
  ((y c).1, ((y c).2, Function.update y c u))
def Su (c : Fin C) (u : SR n) : Matrix (Xs n C) (Xs n C) ℂ :=
  fun i k => phi (i.1, i.2.1) * if k = kap c u i.2.2 then 1 else 0

lemma P0_herm : (P0 : Matrix (Xs n C) (Xs n C) ℂ)ᴴ = P0 := by
  simp [P0, pair_conjTranspose, phiP_herm]
lemma Q0_herm : (Q0 : Matrix (Xs n C) (Xs n C) ℂ)ᴴ = Q0 := by
  simp [Q0, pair_conjTranspose, orth_herm]
lemma P0_idem : (P0 : Matrix (Xs n C) (Xs n C) ℂ) * P0 = P0 := by
  simp [P0, pair_mul, phiP_idem]
lemma Q0_idem : (Q0 : Matrix (Xs n C) (Xs n C) ℂ) * Q0 = Q0 := by
  simp [Q0, pair_mul, orth_idem]
lemma P0_add_Q0 : (P0 : Matrix (Xs n C) (Xs n C) ℂ) + Q0 = 1 := by
  rw [P0, Q0, ← pair_add, phiP_add_orth, pair_one]

lemma sandwich_mul (A B x : Matrix (Xs n C) (Xs n C) ℂ) :
    A * B * x * (A * B)ᴴ = A * (B * x * Bᴴ) * Aᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma trace_sandwich (A x : Matrix (Xs n C) (Xs n C) ℂ) :
    (A * x * Aᴴ).trace = (Aᴴ * A * x).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

lemma Su_mul (c : Fin C) (u : SR n) (M : Matrix (Xs n C) (Xs n C) ℂ) (i l : Xs n C) :
    (Su c u * M) i l = phi (i.1, i.2.1) * M (kap c u i.2.2) l := by
  simp only [Su, Matrix.mul_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

lemma mul_SuH (c : Fin C) (u : SR n) (M : Matrix (Xs n C) (Xs n C) ℂ) (i j : Xs n C) :
    (M * (Su c u)ᴴ) i j = M i (kap c u j.2.2) * star (phi (j.1, j.2.1)) := by
  simp only [Su, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul', apply_ite star,
    star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

lemma Su_sandwich (c : Fin C) (u : SR n) (M : Matrix (Xs n C) (Xs n C) ℂ) (i j : Xs n C) :
    (Su c u * M * (Su c u)ᴴ) i j =
      phi (i.1, i.2.1) * M (kap c u i.2.2) (kap c u j.2.2) * star (phi (j.1, j.2.1)) := by
  rw [mul_SuH, Su_mul]

lemma write_slot (Z : Fin C → Op (SR n)) (c : Fin C) (hZ : (Z c).trace = 1) (N : Op (SR n)) :
    ∑ u, Su c u * pair N (prodOp Z) * (Su c u)ᴴ =
      pair phiProjector (prodOp (Function.update Z c N)) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Su_sandwich, pair, kap, Prod.mk.eta, prodOp_at_update, prodOp_update,
    phiProjector, outer]
  have : ∀ u : SR n, phi (i.1, i.2.1) * (N (i.2.2 c) (j.2.2 c) * (Z c u u *
      ∏ d ∈ {c}ᶜ, Z d (i.2.2 d) (j.2.2 d))) * star (phi (j.1, j.2.1)) =
      Z c u u * (phi (i.1, i.2.1) * star (phi (j.1, j.2.1)) *
        (N (i.2.2 c) (j.2.2 c) * ∏ d ∈ {c}ᶜ, Z d (i.2.2 d) (j.2.2 d))) := fun u => by ring
  simp only [this, ← Finset.sum_mul]
  have ht : ∑ u, Z c u u = 1 := hZ
  rw [ht, one_mul]

def kapEquiv (c : Fin C) : (SR n × Sl n C) ≃ Xs n C where
  toFun p := kap c p.1 p.2
  invFun k := (k.2.2 c, Function.update k.2.2 c (k.1, k.2.1))
  left_inv p := by
    obtain ⟨u, y⟩ := p
    simp [kap]
  right_inv k := by
    obtain ⟨a, b, y⟩ := k
    simp [kap]

lemma trace_write (c : Fin C) (x : Matrix (Xs n C) (Xs n C) ℂ) :
    ∑ u, (Su c u * x * (Su c u)ᴴ).trace = x.trace := by
  have h1 : ∀ u, (Su c u * x * (Su c u)ᴴ).trace = ∑ y, x (kap c u y) (kap c u y) := by
    intro u
    simp only [Matrix.trace, Matrix.diag, Su_sandwich, Fintype.sum_prod_type]
    have : ∀ (a b : Qubits n) (y : Sl n C), phi (a, b) * x (kap c u y) (kap c u y) *
        star (phi (a, b)) = (star (phi (a, b)) * phi (a, b)) * x (kap c u y) (kap c u y) :=
      fun a b y => by ring
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Fintype.sum_prod_type (f := fun p : Qubits n × Qubits n => star (phi p) * phi p)]
    rw [phi_norm, one_mul]
  simp only [h1]
  rw [← Fintype.sum_prod_type']
  simp only [Matrix.trace, Matrix.diag]
  exact (kapEquiv c).sum_comp (fun k => x k k)

lemma sum_delta_outer : ∑ v : SR n, outer (delta v) (delta v) = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [outer, delta, Matrix.one_apply, apply_ite star, star_one, star_zero]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end model

end LindbladTolerant.Testing.FPR

namespace LindbladTolerant.Testing.FPR
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false

section maps
variable {n C : ℕ}

lemma pair_sum {ι : Type} (s : Finset ι) (A : ι → Op (SR n)) (Y : Op (Sl n C)) :
    ∑ v ∈ s, pair (A v) Y = pair (∑ v ∈ s, A v) Y := by
  ext i j
  simp [pair, Matrix.sum_apply, Finset.sum_mul]

lemma Tv_sandwich (v : SR n) (B : Op (SR n)) (Y : Op (Sl n C)) :
    Tv v * pair B Y * (Tv v)ᴴ = B v v • pair phiProjector Y := by
  rw [Tv, pair_conjTranspose, pair_mul, pair_mul, outer_conjTranspose, outer_mul_mul_outer,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, pair_smul]
  congr 1
  simp [delta]

lemma Tv_complete : ∑ v : SR n, (Tv (C := C) v)ᴴ * Tv v = 1 := by
  have h : ∀ v : SR n, (Tv (C := C) v)ᴴ * Tv v = pair (outer (delta v) (delta v)) 1 := by
    intro v
    rw [Tv, pair_conjTranspose, pair_mul, outer_conjTranspose, outer_mul_outer, phi_norm,
      one_smul, Matrix.conjTranspose_one, Matrix.one_mul]
  simp only [h]
  rw [pair_sum, sum_delta_outer, pair_one]

lemma trace_overflow (x : Matrix (Xs n C) (Xs n C) ℂ) :
    ∑ v : SR n, (Tv v * x * (Tv v)ᴴ).trace = x.trace := by
  simp only [trace_sandwich]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, Tv_complete, Matrix.one_mul]

/-- The flag-step instrument branches. -/
def Fm (C : ℕ) (h : List Bool) (b : Bool) : Super (Xs n C) (Xs n C) :=
  if b then
    (if hc : h.count true < C then ∑ u : SR n, conjugation (Su ⟨h.count true, hc⟩ u * Q0)
     else ∑ v : SR n, conjugation (Tv v * Q0))
  else conjugation P0

lemma Fm_cp (h : List Bool) (b : Bool) : IsCP (Fm (n := n) C h b) := by
  unfold Fm
  cases b
  · exact isCP_conjugation _
  · simp only [if_true]
    split
    · exact isCP_sum _ _ fun _ _ => isCP_conjugation _
    · exact isCP_sum _ _ fun _ _ => isCP_conjugation _

lemma Fm_true_trace (h : List Bool) (x : Op (Xs n C)) :
    (applySuper (Fm (n := n) C h true) x).trace = (Q0 * x).trace := by
  have hq : (Q0 * x * Q0ᴴ : Op (Xs n C)).trace = (Q0 * x).trace := by
    rw [trace_sandwich, Q0_herm, Q0_idem]
  unfold Fm
  simp only [if_true]
  split
  · rw [applySuper_sum, Matrix.trace_sum]
    simp only [applySuper_conjugation, sandwich_mul]
    rw [trace_write, hq]
  · rw [applySuper_sum, Matrix.trace_sum]
    simp only [applySuper_conjugation, sandwich_mul]
    rw [trace_overflow, hq]

lemma Fm_tp (h : List Bool) (x : Op (Xs n C)) :
    (applySuper (Fm (n := n) C h false) x).trace + (applySuper (Fm C h true) x).trace = x.trace := by
  rw [Fm_true_trace]
  have : (applySuper (Fm (n := n) C h false) x).trace = (P0 * x).trace := by
    simp only [Fm, Bool.false_eq_true, if_false, applySuper_conjugation]
    rw [trace_sandwich, P0_herm, P0_idem]
  rw [this, ← Matrix.trace_add, ← Matrix.add_mul, P0_add_Q0, Matrix.one_mul]

end maps

section state
variable {n C : ℕ}

def E0 : Op (SR n) := fun x y => if x = default ∧ y = default then 1 else 0

lemma E0_trace : (E0 : Op (SR n)).trace = 1 := by
  simp [E0, Matrix.trace, Matrix.diag]

def Zs (B : Op (SR n)) (m : ℕ) : Fin C → Op (SR n) := fun c => if (c : ℕ) < m then B else E0

def initSt : Op (Xs n C) := pair phiProjector (prodOp (fun _ : Fin C => (E0 : Op (SR n))))

def stt (q0 q1 : ℂ) (B : Op (SR n)) (l : List Bool) : Op (Xs n C) :=
  (q0 ^ (l.count false) * q1 ^ (l.count true - C)) •
    pair phiProjector (prodOp (Zs (C := C) B (min (l.count true) C)))

lemma stt_nil (q0 q1 : ℂ) (B : Op (SR n)) : stt (C := C) q0 q1 B [] = initSt := by
  have : Zs (C := C) B 0 = fun _ => E0 := by
    funext c; simp [Zs]
  simp [stt, this, initSt]

lemma Q0_sandwich (s : ℂ) (M : Op (SR n)) (Y : Op (Sl n C)) :
    Q0 * (s • pair M Y) * Q0ᴴ = s • pair (orthogonalProjector * M * orthogonalProjector) Y := by
  rw [Q0_herm, Matrix.mul_smul, Matrix.smul_mul, Q0, pair_mul, pair_mul, Matrix.one_mul,
    Matrix.mul_one]

lemma P0_sandwich (s : ℂ) (M : Op (SR n)) (Y : Op (Sl n C)) :
    P0 * (s • pair M Y) * P0ᴴ = (s * (phiProjector * M).trace) • pair phiProjector Y := by
  rw [P0_herm, Matrix.mul_smul, Matrix.smul_mul, P0, pair_mul, pair_mul, Matrix.one_mul,
    Matrix.mul_one, phiP_sandwich, pair_smul, smul_smul]

lemma step_eq (G : Super (Qubits n) (Qubits n)) (B : Op (SR n))
    (hB : B = orthogonalProjector * choi G * orthogonalProjector) (l : List Bool) (b : Bool) :
    applySuper (Fm C l b) (tensorId G (stt (C := C) (phiProjector * choi G).trace B.trace B l)) =
      stt (C := C) (phiProjector * choi G).trace B.trace B (l ++ [b]) := by
  set q0 := (phiProjector * choi G).trace
  set q1 := B.trace
  set s := q0 ^ (l.count false) * q1 ^ (l.count true - C)
  have hT : tensorId G (stt (C := C) q0 q1 B l) =
      s • pair (choi G) (prodOp (Zs (C := C) B (min (l.count true) C))) := by
    rw [stt, tensorId_smul_right, tensorId_pair, ← choi_eq_tensorId]
  rw [hT]
  cases b
  · simp only [Fm, Bool.false_eq_true, if_false, applySuper_conjugation]
    have h1 : (l ++ [false]).count false = l.count false + 1 := by simp
    have h2 : (l ++ [false]).count true = l.count true := by simp
    rw [P0_sandwich, stt, h1, h2, pow_succ]
    congr 1
    ring
  · simp only [Fm, if_true]
    split
    · rename_i hc
      rw [applySuper_sum]
      simp only [applySuper_conjugation, sandwich_mul]
      simp only [Q0_sandwich, ← hB]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [← Finset.smul_sum, write_slot]
      · have hcnt : (l ++ [true]).count true = l.count true + 1 := by simp
        have hcnt' : (l ++ [true]).count false = l.count false := by simp
        have h1 : min (l.count true) C = l.count true := min_eq_left hc.le
        have h2 : min (l.count true + 1) C = l.count true + 1 := min_eq_left hc
        have h3 : l.count true + 1 - C = l.count true - C := by omega
        have hz : Function.update (Zs (C := C) B (l.count true)) ⟨l.count true, hc⟩ B =
            Zs B (l.count true + 1) := by
          funext d
          simp only [Zs]
          by_cases hd : d = ⟨l.count true, hc⟩
          · subst hd; simp
          · rw [Function.update_of_ne hd]
            have : (d : ℕ) ≠ l.count true := fun e => hd (Fin.ext e)
            by_cases h' : (d : ℕ) < l.count true
            · simp [Zs, h', show (d : ℕ) < l.count true + 1 by omega]
            · simp [Zs, h', show ¬ ((d : ℕ) < l.count true + 1) by omega]
        rw [h1, hz, stt, hcnt, hcnt', h2, h3]
      · simp [Zs, min_eq_left hc.le, E0_trace]
    · rename_i hc
      rw [applySuper_sum]
      simp only [applySuper_conjugation, sandwich_mul]
      simp only [Q0_sandwich, ← hB]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Tv_sandwich]
      rw [← Finset.smul_sum, ← Finset.sum_smul, smul_smul, stt]
      have hcnt : (l ++ [true]).count true = l.count true + 1 := by simp
      have hcnt' : (l ++ [true]).count false = l.count false := by simp
      rw [hcnt, hcnt']
      have h1 : min (l.count true) C = C := min_eq_right (by omega)
      have h2 : min (l.count true + 1) C = C := min_eq_right (by omega)
      have h3 : l.count true + 1 - C = (l.count true - C) + 1 := by omega
      rw [h1, h2, h3]
      congr 1
      have : ∑ v, B v v = q1 := rfl
      rw [this, pow_succ]
      ring

lemma fold_eq (G : Super (Qubits n) (Qubits n)) (B : Op (SR n))
    (hB : B = orthogonalProjector * choi G * orthogonalProjector) (l : List Bool) :
    l.foldl (fun (st : List Bool × Op (Xs n C)) (c : Bool) =>
        (st.1 ++ [c], applySuper (Fm C st.1 c) (tensorId G st.2))) ([], initSt) =
      (l, stt (C := C) (phiProjector * choi G).trace B.trace B l) := by
  induction l using List.reverseRecOn with
  | nil => simp [stt_nil]
  | append_singleton l b ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [step_eq G B hB]

lemma prod_fin_ite (a : ℂ) (m : ℕ) (hm : m ≤ C) :
    ∏ c : Fin C, (if (c : ℕ) < m then a else 1) = a ^ m := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < m then a else 1) C]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.prod_range_add]
  rw [Finset.prod_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi)),
    Finset.prod_congr rfl (fun i _ => if_neg (by omega)), Finset.prod_const, Finset.card_range,
    Finset.prod_const_one, mul_one]

lemma trace_stt (q0 q1 : ℂ) (B : Op (SR n)) (hB : B.trace = q1) (l : List Bool) :
    (stt (C := C) q0 q1 B l).trace = q0 ^ (l.count false) * q1 ^ (l.count true) := by
  rw [stt, Matrix.trace_smul, trace_pair, phiP_trace, trace_prodOp, one_mul, smul_eq_mul]
  have : ∀ c : Fin C, (Zs (C := C) B (min (l.count true) C) c).trace =
      if (c : ℕ) < min (l.count true) C then q1 else 1 := by
    intro c; simp only [Zs]; split_ifs <;> simp [hB, E0_trace]
  simp only [this]
  rw [prod_fin_ite _ _ (min_le_right _ _), mul_assoc, ← pow_add]
  congr 2
  omega

end state

section counts

lemma count_eq_sum (l : List Bool) :
    l.count true = (l.map (fun b => if b then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [List.count_cons, ih] <;> ring

lemma flags_prod (p : ℝ) (l : List Bool) :
    (l.map (fun b => if b then p else 1 - p)).prod = p ^ (l.count true) * (1 - p) ^ (l.count false) := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [List.count_cons, ih, pow_succ] <;> ring

lemma successCount_eq {M : ℕ} (f : Fin M → Bool) : successCount f = (List.ofFn f).count true := by
  rw [count_eq_sum, List.map_ofFn, List.sum_ofFn, successCount, Finset.card_filter]
  rfl

lemma flagsWeight_eq {M : ℕ} (p : ℝ) (f : Fin M → Bool) :
    flagsWeight p f = p ^ ((List.ofFn f).count true) * (1 - p) ^ ((List.ofFn f).count false) := by
  rw [← flags_prod, List.map_ofFn, List.prod_ofFn, flagsWeight]
  rfl

end counts

end LindbladTolerant.Testing.FPR

namespace LindbladTolerant.Testing.FPR
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false

section final
variable {n C : ℕ}

lemma initSt_density : IsDensity (initSt : Op (Xs n C)) := by
  constructor
  · let w : Xs n C → ℂ := fun i => phi (i.1, i.2.1) * (if i.2.2 = (fun _ => default) then 1 else 0)
    have h : (initSt : Op (Xs n C)) = vecMulVec w (star w) := by
      ext ⟨a, b, y⟩ ⟨a', b', y'⟩
      simp only [initSt, pair, prodOp, Matrix.of_apply, vecMulVec_apply, phiProjector, outer, E0,
        Pi.star_apply, star_mul', w, Fintype.prod_boole]
      by_cases hy : y = (fun _ => default) <;> by_cases hy' : y' = (fun _ => default)
      · subst hy; subst hy'; simp
      · have : ¬ ∀ c, y c = default ∧ y' c = default := fun hc => hy' (funext fun c => (hc c).2)
        simp [hy', this]
      · have : ¬ ∀ c, y c = default ∧ y' c = default := fun hc => hy (funext fun c => (hc c).1)
        simp [hy, this]
      · have : ¬ ∀ c, y c = default ∧ y' c = default := fun hc => hy (funext fun c => (hc c).1)
        simp [hy, this]
    rw [h]; exact Matrix.posSemidef_vecMulVec_self_star w
  · rw [initSt, trace_pair, phiP_trace, trace_prodOp]
    simp [E0_trace]

lemma lift_eq (E : Op (Sl n C)) :
    (Matrix.of (fun (i j : Xs n C) => if i.1 = j.1 ∧ i.2.1 = j.2.1 then E i.2.2 j.2.2 else 0)) =
      pair (1 : Op (SR n)) E := by
  ext ⟨a, b, y⟩ ⟨a', b', y'⟩
  simp only [Matrix.of_apply, pair, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp

lemma prodOp_smul_const (a : ℂ) (σ : Op (SR n)) :
    prodOp (fun _ : Fin C => a • σ) = a ^ C • Matrix.of (fun (i j : Sl n C) => ∏ c, σ (i c) (j c)) := by
  ext i j
  simp [prodOp, Finset.prod_mul_distrib, Finset.prod_const]

theorem flag_preparation_main (C : ℕ) :
    ∃ (init : Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))))
      (F : List Bool → Bool → Super (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n)))
        (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n)))),
      IsDensity init ∧ (∀ h b, IsCP (F h b)) ∧
      (∀ (h : List Bool) (x : Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n)))),
        (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace) ∧
      ∀ (g : Super (Qubits n) (Qubits n)) (t : ℝ), IsCP (evolution g t) →
        (∀ x : Op (Qubits n), (applySuper (evolution g t) x).trace = x.trace) →
        (preparedConditional g t).IsHermitian ∧
        ∀ (M : ℕ) (f : Fin M → Bool),
          (((List.ofFn f).foldl
              (fun (st : List Bool × Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))))
                  (c : Bool) =>
                (st.1 ++ [c], applySuper (F st.1 c) (tensorId (evolution g t) st.2)))
              ([], init)).2).trace.re = flagsWeight (preparedBlock g t).trace.re f ∧
          (C ≤ successCount f → ∀ E : Op (Fin C → Qubits n × Qubits n),
            ((Matrix.of (fun (i j : Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))) =>
                if i.1 = j.1 ∧ i.2.1 = j.2.1 then E i.2.2 j.2.2 else 0)) *
              ((List.ofFn f).foldl
                (fun (st : List Bool × Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))))
                    (c : Bool) =>
                  (st.1 ++ [c], applySuper (F st.1 c) (tensorId (evolution g t) st.2)))
                ([], init)).2).trace.re =
              flagsWeight (preparedBlock g t).trace.re f *
                (E * Matrix.of (fun (i j : Fin C → Qubits n × Qubits n) =>
                  ∏ c, preparedConditional g t (i c) (j c))).trace.re) := by
  refine ⟨initSt, Fm C, initSt_density, Fm_cp, Fm_tp, ?_⟩
  intro g t hcp htp
  have hCpsd : (choi (evolution g t)).PosSemidef := by
    rw [choi_eq_tensorId]; exact tensorId_psd_of_isCP _ hcp _ phiP_psd
  have hBdef : preparedBlock g t =
      orthogonalProjector * choi (evolution g t) * orthogonalProjector := rfl
  have hBpsd : (preparedBlock g t).PosSemidef := by
    have := hCpsd.mul_mul_conjTranspose_same (orthogonalProjector : Op (SR n))
    rwa [orth_herm, ← hBdef] at this
  set B := preparedBlock g t with hBB
  set p := B.trace.re with hp
  have hnn := Complex.nonneg_iff.mp hBpsd.trace_nonneg
  have hq1 : B.trace = (p : ℂ) := Complex.ext (by simp [hp]) (by simp [← hnn.2])
  have hp0 : 0 ≤ p := hnn.1
  have htrC : (choi (evolution g t)).trace = 1 := by
    have h1 := htp 1
    have hN : (Fintype.card (Qubits n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have e1 : (applySuper (evolution g t) 1).trace =
        ∑ a, ∑ r, evolution g t (a, a) (r, r) := by
      simp only [Matrix.trace, Matrix.diag, applySuper, Matrix.one_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [e1, Matrix.trace_one] at h1
    simp only [Matrix.trace, Matrix.diag, choi, Fintype.sum_prod_type, ← Finset.sum_div]
    rw [h1, div_self hN]
  have hq0 : (phiProjector * choi (evolution g t)).trace = ((1 - p : ℝ) : ℂ) := by
    have h1 : (phiProjector * choi (evolution g t)).trace +
        (orthogonalProjector * choi (evolution g t)).trace = 1 := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, phiP_add_orth, Matrix.one_mul, htrC]
    have h2 : B.trace = (orthogonalProjector * choi (evolution g t)).trace := by
      show (orthogonalProjector * choi (evolution g t) * orthogonalProjector).trace = _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, orth_idem]
    rw [← h2, hq1] at h1
    push_cast
    linear_combination h1
  have hσ : B = (p : ℂ) • preparedConditional g t := by
    unfold preparedConditional
    simp only [← hBB, ← hp]
    split_ifs with h
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h.ne'), one_smul]
    · have : p = 0 := le_antisymm (not_lt.mp h) hp0
      have h0 : B.trace = 0 := by rw [hq1, this]; simp
      rw [smul_zero]; exact hBpsd.trace_eq_zero_iff.mp h0
  refine ⟨?_, fun M f => ⟨?_, ?_⟩⟩
  · unfold preparedConditional
    simp only [← hBB, ← hp]
    split_ifs
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hBpsd.isHermitian.eq]
      congr 1
      simp [Complex.conj_ofReal]
    · exact Matrix.isHermitian_zero
  · rw [fold_eq (evolution g t) B hBdef]
    simp only
    rw [trace_stt _ _ _ rfl, hq0, hq1, flagsWeight_eq, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · intro hC E
    have hcnt : C ≤ (List.ofFn f).count true := successCount_eq f ▸ hC
    rw [fold_eq (evolution g t) B hBdef]
    simp only
    rw [lift_eq, stt, Matrix.mul_smul, pair_mul, Matrix.one_mul, Matrix.trace_smul, trace_pair,
      phiP_trace, one_mul]
    have hZ : Zs (C := C) B (min ((List.ofFn f).count true) C) = fun _ => (p : ℂ) • preparedConditional g t := by
      funext c
      simp [Zs, min_eq_right hcnt, ← hσ]
    rw [hZ, prodOp_smul_const, Matrix.mul_smul, Matrix.trace_smul, hq0, hq1, smul_eq_mul, smul_eq_mul,
      flagsWeight_eq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    congr 1
    rw [show (List.ofFn f).count true = ((List.ofFn f).count true - C) + C by omega, pow_add]
    rw [show (List.ofFn f).count true - C + C - C = (List.ofFn f).count true - C by omega]
    ring

end final

end LindbladTolerant.Testing.FPR


end

open LindbladTolerant.Testing

theorem solution {n : ℕ} (C : ℕ) :
    ∃ (init : Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))))
      (F : List Bool → Bool → Super (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n)))
        (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n)))),
      IsDensity init ∧ (∀ h b, IsCP (F h b)) ∧
      (∀ (h : List Bool) (x : Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n)))),
        (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace) ∧
      ∀ (g : Super (Qubits n) (Qubits n)) (t : ℝ), IsCP (evolution g t) →
        (∀ x : Op (Qubits n), (applySuper (evolution g t) x).trace = x.trace) →
        (preparedConditional g t).IsHermitian ∧
        ∀ (M : ℕ) (f : Fin M → Bool),
          (((List.ofFn f).foldl
              (fun (st : List Bool × Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))))
                  (c : Bool) =>
                (st.1 ++ [c], applySuper (F st.1 c) (tensorId (evolution g t) st.2)))
              ([], init)).2).trace.re = flagsWeight (preparedBlock g t).trace.re f ∧
          (C ≤ successCount f → ∀ E : Op (Fin C → Qubits n × Qubits n),
            ((Matrix.of (fun (i j : Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))) =>
                if i.1 = j.1 ∧ i.2.1 = j.2.1 then E i.2.2 j.2.2 else 0)) *
              ((List.ofFn f).foldl
                (fun (st : List Bool × Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))))
                    (c : Bool) =>
                  (st.1 ++ [c], applySuper (F st.1 c) (tensorId (evolution g t) st.2)))
                ([], init)).2).trace.re =
              flagsWeight (preparedBlock g t).trace.re f *
                (E * Matrix.of (fun (i j : Fin C → Qubits n × Qubits n) =>
                  ∏ c, preparedConditional g t (i c) (j c))).trace.re) :=
  LindbladTolerant.Testing.FPR.flag_preparation_main C
