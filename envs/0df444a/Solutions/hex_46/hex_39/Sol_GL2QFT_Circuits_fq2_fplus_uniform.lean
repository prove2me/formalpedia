-- Prove2me | solution 1 for GL2QFT.Circuits.fq2_fplus_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T17:56:31.473532+00:00
-- url     : https://prove2.me/submissions/92ccb41f-a900-4fb1-870c-e72e0d2f41ac
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_37.hex_1b.Def_GL2QFT_Circuits_Combinators
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_6e.Thm_GL2QFT_Circuits_lemma_6_8_Fplus
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_4a.hex_58.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame_right
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq

set_option autoImplicit false

noncomputable section

open Classical
open scoped BigOperators Matrix ComplexConjugate
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT_Fq2Fplus_Aux

/-! ### Part 1: Finite-field `Fq2 / Fq` Trace Gram Matrix `M2(D)`, `G2(D)`, and Factorization -/

section AlgebraPart

lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  have hc := Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq)
  rw [hdim, ZMod.card] at hc
  exact hc

def fqBasis (D : FieldData) : Module.Basis (Fin D.r) (ZMod D.p) D.Fq :=
  (AdjoinRoot.powerBasis' D.f_monic).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, D.f_deg]))

lemma fqBasis_apply (D : FieldData) (i : Fin D.r) :
    fqBasis D i = (AdjoinRoot.root D.f) ^ i.val := by
  unfold fqBasis
  rw [Module.Basis.coe_reindex, Function.comp_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen]
  rfl

lemma modByMonic_natDegree_lt (D : FieldData) (x : D.Fq) :
    (AdjoinRoot.modByMonicHom D.f_monic x).natDegree < D.r := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk D.f_monic q]
  by_cases h0 : q %ₘ D.f = 0
  · simp [h0, D.hr]
  · have hd := Polynomial.degree_modByMonic_lt q D.f_monic
    rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree D.f_monic.ne_zero,
      D.f_deg] at hd
    exact WithBot.coe_lt_coe.mp hd

lemma mk_monomial_eq_smul (D : FieldData) (c : ZMod D.p) (k : ℕ) :
    AdjoinRoot.mk D.f (Polynomial.monomial k c) = c • (AdjoinRoot.root D.f) ^ k := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  change (algebraMap (ZMod D.p) D.Fq c) * (AdjoinRoot.root D.f) ^ k = _
  rw [Algebra.smul_def]

lemma fqBasis_repr_eq (D : FieldData) (x : D.Fq) (i : Fin D.r) :
    (fqBasis D).repr x i = (AdjoinRoot.modByMonicHom D.f_monic x).coeff i.val := by
  let p := AdjoinRoot.modByMonicHom D.f_monic x
  have hp_eq : p = ∑ j ∈ Finset.range D.r, Polynomial.monomial j (p.coeff j) :=
    Polynomial.as_sum_range' p D.r (modByMonic_natDegree_lt D x)
  have hx : x = ∑ j : Fin D.r, (p.coeff j.val) • fqBasis D j := by
    have h1 : x = AdjoinRoot.mk D.f p := (AdjoinRoot.mk_leftInverse D.f_monic x).symm
    conv_lhs => rw [h1, hp_eq]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mk_monomial_eq_smul, fqBasis_apply]
  have hrepr := congrArg (fun z => (fqBasis D).repr z i) hx
  rw [map_sum] at hrepr
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hrepr
  rw [Finset.sum_eq_single i] at hrepr
  · simpa using hrepr
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma val_fqBasis_repr (D : FieldData) (x : D.Fq) (i : Fin D.r) :
    ((fqBasis D).repr x i).val = D.digit x i.val := by
  rw [fqBasis_repr_eq]; rfl

def companionMat (D : FieldData) : Matrix (Fin D.r) (Fin D.r) (ZMod D.p) :=
  Matrix.of fun i j =>
    (if i.val = j.val + 1 then 1 else 0) +
    (if j.val + 1 = D.r then -(D.f.coeff i.val) else 0)

lemma root_pow_r_eq (D : FieldData) :
    (AdjoinRoot.root D.f) ^ D.r = ∑ k : Fin D.r, (-(D.f.coeff k.val)) • fqBasis D k := by
  have hf_sum : D.f = ∑ k ∈ Finset.range (D.r + 1), Polynomial.monomial k (D.f.coeff k) :=
    Polynomial.as_sum_range' D.f (D.r + 1) (by rw [D.f_deg]; omega)
  rw [Finset.sum_range_succ] at hf_sum
  have hlead : D.f.coeff D.r = 1 := by
    have hl := D.f_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, D.f_deg] at hl
  have h0 : AdjoinRoot.mk D.f D.f = 0 := AdjoinRoot.mk_self
  conv_lhs at h0 => arg 2; rw [hf_sum]
  rw [map_add, map_sum, hlead, mk_monomial_eq_smul, one_smul] at h0
  have hsum : (∑ k ∈ Finset.range D.r, AdjoinRoot.mk D.f (Polynomial.monomial k (D.f.coeff k))) =
      ∑ k : Fin D.r, (D.f.coeff k.val) • fqBasis D k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mk_monomial_eq_smul, fqBasis_apply]
  rw [hsum] at h0
  have hneg : (AdjoinRoot.root D.f) ^ D.r = -(∑ k : Fin D.r, (D.f.coeff k.val) • fqBasis D k) :=
    eq_neg_of_add_eq_zero_right h0
  rw [hneg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [neg_smul]

lemma leftMul_root_eq (D : FieldData) :
    Algebra.leftMulMatrix (fqBasis D) (AdjoinRoot.root D.f) = companionMat D := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  change (fqBasis D).repr (AdjoinRoot.root D.f * fqBasis D j) i = companionMat D i j
  rw [fqBasis_apply, ← pow_succ']
  by_cases hj : j.val + 1 < D.r
  · have hpow : (AdjoinRoot.root D.f) ^ (j.val + 1) = fqBasis D ⟨j.val + 1, hj⟩ :=
      (fqBasis_apply D ⟨j.val + 1, hj⟩).symm
    rw [hpow, Module.Basis.repr_self]
    simp only [Finsupp.single_apply, companionMat, Matrix.of_apply]
    have hj_ne : j.val + 1 ≠ D.r := hj.ne
    rw [if_neg hj_ne, add_zero]
    by_cases hi : i.val = j.val + 1
    · have hieq : (⟨j.val + 1, hj⟩ : Fin D.r) = i := Fin.ext hi.symm
      simp [hi, hieq]
    · have hine : (⟨j.val + 1, hj⟩ : Fin D.r) ≠ i := fun h => hi (congrArg Fin.val h).symm
      simp [hi, hine]
  · have hj_eq : j.val + 1 = D.r := by omega
    rw [hj_eq, root_pow_r_eq, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, companionMat, Matrix.of_apply, hj_eq]
      have hine : i.val ≠ D.r := i.isLt.ne
      simp [hine]
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm

lemma leftMul_root_pow_eq (D : FieldData) (k : ℕ) (x : D.Fq) :
    ((companionMat D) ^ k).mulVec (fun j => (fqBasis D).repr x j) =
      fun i => (fqBasis D).repr ((AdjoinRoot.root D.f) ^ k * x) i := by
  induction k generalizing x with
  | zero =>
    simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih x]
    rw [← leftMul_root_eq]
    ext i
    change ((Algebra.leftMulMatrix (fqBasis D) (AdjoinRoot.root D.f)).mulVec
      (⇑((fqBasis D).repr ((AdjoinRoot.root D.f) ^ k * x)))) i = _
    rw [Algebra.leftMulMatrix_mulVec_repr, pow_succ', mul_assoc]

def mulMatFq (D : FieldData) (a : D.Fq) : Matrix (Fin D.r) (Fin D.r) (ZMod D.p) :=
  ∑ k : Fin D.r, ((fqBasis D).repr a k) • (companionMat D) ^ k.val

lemma mulMatFq_mulVec (D : FieldData) (a b : D.Fq) :
    (mulMatFq D a).mulVec (fun j => (fqBasis D).repr b j) =
      fun i => (fqBasis D).repr (a * b) i := by
  have ha : a = ∑ k : Fin D.r, ((fqBasis D).repr a k) • (AdjoinRoot.root D.f) ^ k.val := by
    have h := ((fqBasis D).sum_repr a).symm
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [fqBasis_apply]
  conv_rhs => rw [ha, Finset.sum_mul]
  ext i
  simp only [mulMatFq, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, leftMul_root_pow_eq, map_sum, Finsupp.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

def fq2Basis (D : FieldData) : Module.Basis (Fin 2) D.Fq D.Fq2 :=
  (AdjoinRoot.powerBasis' D.F_monic).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, D.F_deg]))

lemma fq2Basis_apply (D : FieldData) (i : Fin 2) :
    fq2Basis D i = (AdjoinRoot.root D.F) ^ i.val := by
  unfold fq2Basis
  rw [Module.Basis.coe_reindex, Function.comp_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen]
  rfl

lemma fq2Basis_repr_eq (D : FieldData) (z : D.Fq2) (i : Fin 2) :
    (fq2Basis D).repr z i = (AdjoinRoot.modByMonicHom D.F_monic z).coeff i.val := by
  let p := AdjoinRoot.modByMonicHom D.F_monic z
  have hdeg : p.natDegree < 2 := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    dsimp only [p]
    rw [AdjoinRoot.modByMonicHom_mk D.F_monic q]
    by_cases h0 : q %ₘ D.F = 0
    · simp [h0]
    · have hd := Polynomial.degree_modByMonic_lt q D.F_monic
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree D.F_monic.ne_zero,
        D.F_deg] at hd
      exact WithBot.coe_lt_coe.mp hd
  have hp_eq : p = ∑ j ∈ Finset.range 2, Polynomial.monomial j (p.coeff j) :=
    Polynomial.as_sum_range' p 2 hdeg
  have hz : z = ∑ j : Fin 2, (p.coeff j.val) • fq2Basis D j := by
    have h1 : z = AdjoinRoot.mk D.F p := (AdjoinRoot.mk_leftInverse D.F_monic z).symm
    conv_lhs => rw [h1, hp_eq]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    change (algebraMap D.Fq D.Fq2 (p.coeff j.val)) * (AdjoinRoot.root D.F) ^ j.val = _
    rw [Algebra.smul_def, fq2Basis_apply]
  have hrepr := congrArg (fun w => (fq2Basis D).repr w i) hz
  rw [map_sum] at hrepr
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hrepr
  rw [Finset.sum_eq_single i] at hrepr
  · simpa using hrepr
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

def fq2EquivPair (D : FieldData) : D.Fq2 ≃ D.Fq × D.Fq where
  toFun z := ((fq2Basis D).repr z 0, (fq2Basis D).repr z 1)
  invFun p := p.1 • fq2Basis D 0 + p.2 • fq2Basis D 1
  left_inv z := by
    have h := (fq2Basis D).sum_repr z
    rw [Fin.sum_univ_two] at h
    exact h
  right_inv p := by
    ext <;> simp

def fq2EquivVec (D : FieldData) : D.Fq2 ≃ (Fin (2 * D.r) → ZMod D.p) where
  toFun z k :=
    if hk : k.val < D.r then (fqBasis D).repr (fq2EquivPair D z).1 ⟨k.val, hk⟩
    else (fqBasis D).repr (fq2EquivPair D z).2 ⟨k.val - D.r, by omega⟩
  invFun v :=
    (fq2EquivPair D).symm
      (∑ j : Fin D.r, v ⟨j.val, by omega⟩ • fqBasis D j,
       ∑ j : Fin D.r, v ⟨D.r + j.val, by omega⟩ • fqBasis D j)
  left_inv z := by
    have h1 : (∑ j : Fin D.r,
        (if h : j.val < D.r then (fqBasis D).repr (fq2EquivPair D z).1 ⟨j.val, h⟩
         else (fqBasis D).repr (fq2EquivPair D z).2 ⟨j.val - D.r, by omega⟩) • fqBasis D j) =
        (fq2EquivPair D z).1 := by
      conv_rhs => rw [← (fqBasis D).sum_repr (fq2EquivPair D z).1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos j.isLt]
    have h2 : (∑ j : Fin D.r,
        (if h : D.r + j.val < D.r then (fqBasis D).repr (fq2EquivPair D z).1 ⟨D.r + j.val, h⟩
         else (fqBasis D).repr (fq2EquivPair D z).2 ⟨D.r + j.val - D.r, by omega⟩) • fqBasis D j) =
        (fq2EquivPair D z).2 := by
      conv_rhs => rw [← (fqBasis D).sum_repr (fq2EquivPair D z).2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_neg (by omega)]
      simp
    dsimp only
    rw [h1, h2, Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv v := by
    ext k
    simp only [Equiv.apply_symm_apply, map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    by_cases hk : k.val < D.r
    · rw [dif_pos hk, Finset.sum_eq_single ⟨k.val, hk⟩]
      · simp
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dif_neg hk, Finset.sum_eq_single ⟨k.val - D.r, by omega⟩]
      · simp [show D.r + (k.val - D.r) = k.val by omega]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm

def M2 (D : FieldData) : Matrix (Fin 2) (Fin 2) D.Fq :=
  Matrix.of fun i j => D.tr (fq2Basis D i * fq2Basis D j)

lemma tr_one_eq (D : FieldData) : D.tr 1 = 2 := by
  unfold FieldData.tr
  rw [Algebra.trace_eq_matrix_trace (fq2Basis D), map_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

lemma root_F_sq_eq (D : FieldData) :
    (AdjoinRoot.root D.F) ^ 2 = (-(D.F.coeff 0)) • fq2Basis D 0 + (-(D.F.coeff 1)) • fq2Basis D 1 := by
  have hf_sum : D.F = ∑ k ∈ Finset.range 3, Polynomial.monomial k (D.F.coeff k) :=
    Polynomial.as_sum_range' D.F 3 (by rw [D.F_deg]; omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hf_sum
  have hlead : D.F.coeff 2 = 1 := by
    have hl := D.F_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, D.F_deg] at hl
  have h0 : AdjoinRoot.mk D.F D.F = 0 := AdjoinRoot.mk_self
  conv_lhs at h0 => arg 2; rw [hf_sum]
  rw [map_add, map_add, hlead] at h0
  have hm0 : AdjoinRoot.mk D.F (Polynomial.monomial 0 (D.F.coeff 0)) = (D.F.coeff 0) • fq2Basis D 0 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one, AdjoinRoot.mk_C, fq2Basis_apply]
    change algebraMap D.Fq D.Fq2 (D.F.coeff 0) = (D.F.coeff 0) • (AdjoinRoot.root D.F) ^ (0 : ℕ)
    rw [pow_zero, Algebra.smul_def, mul_one]
  have hm1 : AdjoinRoot.mk D.F (Polynomial.monomial 1 (D.F.coeff 1)) = (D.F.coeff 1) • fq2Basis D 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      fq2Basis_apply]
    change algebraMap D.Fq D.Fq2 (D.F.coeff 1) * AdjoinRoot.root D.F =
      (D.F.coeff 1) • (AdjoinRoot.root D.F) ^ (1 : ℕ)
    rw [pow_one, Algebra.smul_def]
  have hm2 : AdjoinRoot.mk D.F (Polynomial.monomial 2 1) = (AdjoinRoot.root D.F) ^ 2 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_one, one_mul,
      map_pow, AdjoinRoot.mk_X]
  rw [hm0, hm1, hm2] at h0
  have hneg := eq_neg_of_add_eq_zero_right h0
  rw [hneg, neg_add, neg_smul, neg_smul]

lemma tr_root_F_eq (D : FieldData) : D.tr (AdjoinRoot.root D.F) = -(D.F.coeff 1) := by
  unfold FieldData.tr
  rw [Algebra.trace_eq_matrix_trace (fq2Basis D)]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have h00 : Algebra.leftMulMatrix (fq2Basis D) (AdjoinRoot.root D.F) 0 0 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, fq2Basis_apply, show ((0 : Fin 2) : ℕ) = 0 from rfl,
      pow_zero, mul_one,
      show AdjoinRoot.root D.F = fq2Basis D 1 by simp [fq2Basis_apply],
      Module.Basis.repr_self]
    simp
  have h11 : Algebra.leftMulMatrix (fq2Basis D) (AdjoinRoot.root D.F) 1 1 = -(D.F.coeff 1) := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, fq2Basis_apply, show ((1 : Fin 2) : ℕ) = 1 from rfl,
      pow_one, ← sq, root_F_sq_eq, map_add, map_smul, map_smul]
    simp
  rw [h00, h11, zero_add]

lemma M2_entries (D : FieldData) :
    M2 D 0 0 = 2 ∧ M2 D 0 1 = -(D.F.coeff 1) ∧
    M2 D 1 0 = -(D.F.coeff 1) ∧ M2 D 1 1 = (D.F.coeff 1) ^ 2 - 2 * (D.F.coeff 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [M2, fq2Basis_apply, tr_one_eq]
  · simp [M2, fq2Basis_apply, tr_root_F_eq]
  · simp [M2, fq2Basis_apply, tr_root_F_eq]
  · simp only [M2, Matrix.of_apply, fq2Basis_apply]
    change D.tr ((AdjoinRoot.root D.F) ^ 1 * (AdjoinRoot.root D.F) ^ 1) = _
    rw [pow_one, ← sq, root_F_sq_eq]
    unfold FieldData.tr
    rw [map_add, map_smul, map_smul]
    change (-(D.F.coeff 0)) • D.tr (fq2Basis D 0) + (-(D.F.coeff 1)) • D.tr (fq2Basis D 1) = _
    rw [fq2Basis_apply, show ((0 : Fin 2) : ℕ) = 0 from rfl, pow_zero, tr_one_eq,
      fq2Basis_apply, show ((1 : Fin 2) : ℕ) = 1 from rfl, pow_one, tr_root_F_eq]
    simp only [smul_eq_mul]
    ring

lemma M2_det_ne_zero (D : FieldData) : (M2 D).det ≠ 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := M2_entries D
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  have hf_sum : D.F = ∑ k ∈ Finset.range 3, Polynomial.monomial k (D.F.coeff k) :=
    Polynomial.as_sum_range' D.F 3 (by rw [D.F_deg]; omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hf_sum
  have hlead : D.F.coeff 2 = 1 := by
    have hl := D.F_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, D.F_deg] at hl
  rw [hlead] at hf_sum
  have hF_eq : D.F = Polynomial.X ^ 2 + Polynomial.C (D.F.coeff 1) * Polynomial.X + Polynomial.C (D.F.coeff 0) := by
    rw [hf_sum]; simp [← Polynomial.C_mul_X_pow_eq_monomial]; ring
  set c0 : D.Fq := D.F.coeff 0
  set c1 : D.Fq := D.F.coeff 1
  change D.F = Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 at hF_eq
  intro hdet
  have hdisc : c1 ^ 2 = 4 * c0 := by
    have : 2 * (c1 ^ 2 - 2 * c0) - -c1 * -c1 = c1 ^ 2 - 4 * c0 := by ring
    rw [this] at hdet
    exact sub_eq_zero.mp hdet
  by_cases h2 : (2 : D.Fq) = 0
  · have h4 : (4 : D.Fq) = 0 := by
      rw [show (4 : D.Fq) = 2 * 2 by norm_num, h2, mul_zero]
    rw [h4, zero_mul] at hdisc
    have hc1 : c1 = 0 := sq_eq_zero_iff.mp hdisc
    have hF2 : D.F = Polynomial.X ^ 2 + Polynomial.C c0 := by
      rw [hF_eq, hc1, map_zero, zero_mul, add_zero]
    have hsurj : Function.Surjective (fun x : D.Fq => x ^ 2) := by
      have hfin : Finite D.Fq := FieldData.instFiniteFq D
      refine Finite.surjective_of_injective fun x y (hxy : x ^ 2 = y ^ 2) => ?_
      have hsq0 : (x - y) ^ 2 = 0 := by
        have hchar : (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
        rw [hchar, h2, zero_mul, zero_mul, sub_zero, hxy]
        have : y ^ 2 + y ^ 2 = (2 : D.Fq) * y ^ 2 := by ring
        rw [this, h2, zero_mul]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    obtain ⟨b, hb⟩ := hsurj c0
    have hfac : D.F = (Polynomial.X + Polynomial.C b) * (Polynomial.X + Polynomial.C b) := by
      rw [hF2, ← hb]
      have : (Polynomial.X + Polynomial.C b) * (Polynomial.X + Polynomial.C b) =
          Polynomial.X ^ 2 + Polynomial.C (2 : D.Fq) * Polynomial.C b * Polynomial.X + Polynomial.C (b ^ 2) := by
        simp [map_ofNat]; ring
      rw [this, h2, map_zero, zero_mul, zero_mul, add_zero]
    have hnu : ¬ IsUnit (Polynomial.X + Polynomial.C b) := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_add_C] at this
      omega
    exact hnu (D.F_irr.isUnit_or_isUnit hfac |>.elim id id)
  · have hroot : D.F.eval (-c1 / 2) = 0 := by
      rw [hF_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      field_simp [h2]
      linear_combination -hdisc
    have hdvd : Polynomial.X - Polynomial.C (-c1 / 2) ∣ D.F :=
      Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hdvd with ⟨q, hq⟩
    have hdeg_f : D.F.natDegree = 2 := D.F_deg
    have hdeg_lin : (Polynomial.X - Polynomial.C (-c1 / 2)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    have hq_ne : q ≠ 0 := by
      intro hq0; rw [hq0, mul_zero] at hq; exact D.F_monic.ne_zero hq
    have hdeg_q : q.natDegree = 1 := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (-c1 / 2)) hq_ne
      rw [← hq, hdeg_f, hdeg_lin] at this
      omega
    have hnu1 : ¬ IsUnit (Polynomial.X - Polynomial.C (-c1 / 2)) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    have hnu2 : ¬ IsUnit q := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    exact hnu1 (D.F_irr.isUnit_or_isUnit hq |>.elim id (fun hu => absurd hu hnu2))

lemma M2_mulVec_eq_zero (D : FieldData) (v : Fin 2 → D.Fq) (hv : (M2 D).mulVec v = 0) : v = 0 := by
  have hunit : IsUnit (M2 D).det := Ne.isUnit (M2_det_ne_zero D)
  calc v = ((M2 D)⁻¹ * M2 D).mulVec v := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    _ = (M2 D)⁻¹.mulVec ((M2 D).mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

lemma tr_mul_eq (D : FieldData) (x y : D.Fq2) :
    D.tr (x * y) =
      (fq2EquivPair D x).1 *
        ((M2 D).mulVec (fun j => if j = 0 then (fq2EquivPair D y).1 else (fq2EquivPair D y).2) 0) +
      (fq2EquivPair D x).2 *
        ((M2 D).mulVec (fun j => if j = 0 then (fq2EquivPair D y).1 else (fq2EquivPair D y).2) 1) := by
  have hx := ((fq2Basis D).sum_repr x).symm
  have hy := ((fq2Basis D).sum_repr y).symm
  have htr : D.tr (x * y) =
      ∑ i : Fin 2, (fq2Basis D).repr x i * ((M2 D).mulVec (fun j => (fq2Basis D).repr y j) i) := by
    conv_lhs => rw [hx, hy, Finset.sum_mul]
    unfold FieldData.tr
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
    simp only [M2, Matrix.of_apply, FieldData.tr]
    ring
  rw [htr, Fin.sum_univ_two]
  have hv : (fun j : Fin 2 => (fq2Basis D).repr y j) =
      fun j => if j = 0 then (fq2EquivPair D y).1 else (fq2EquivPair D y).2 := by
    ext j; fin_cases j <;> rfl
  rw [hv]
  rfl

def G2 (D : FieldData) : Matrix (Fin (2 * D.r)) (Fin (2 * D.r)) (ZMod D.p) :=
  Matrix.of fun i j =>
    let bi : Fin 2 := ⟨i.val / D.r, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩
    let bj : Fin 2 := ⟨j.val / D.r, Nat.div_lt_of_lt_mul (by linarith [j.isLt])⟩
    let li : Fin D.r := ⟨i.val % D.r, Nat.mod_lt _ D.hr⟩
    let lj : Fin D.r := ⟨j.val % D.r, Nat.mod_lt _ D.hr⟩
    mulMatFq D (M2 D bi bj) li lj

lemma G2_mulVec (D : FieldData) (v : Fin (2 * D.r) → ZMod D.p) :
    let y0 : D.Fq := ∑ j : Fin D.r, v ⟨j.val, by omega⟩ • fqBasis D j
    let y1 : D.Fq := ∑ j : Fin D.r, v ⟨D.r + j.val, by omega⟩ • fqBasis D j
    let wv : Fin 2 → D.Fq := (M2 D).mulVec (fun j => if j = 0 then y0 else y1)
    (G2 D).mulVec v = fun i =>
      if hi : i.val < D.r then (fqBasis D).repr (wv 0) ⟨i.val, hi⟩
      else (fqBasis D).repr (wv 1) ⟨i.val - D.r, by omega⟩ := by
  intro y0 y1 wv
  have hy0_repr : (fun j : Fin D.r => (fqBasis D).repr y0 j) = fun j => v ⟨j.val, by omega⟩ := by
    ext j
    simp only [y0, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hy1_repr : (fun j : Fin D.r => (fqBasis D).repr y1 j) = fun j => v ⟨D.r + j.val, by omega⟩ := by
    ext j
    simp only [y1, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  ext i
  simp only [Matrix.mulVec, dotProduct]
  let eSplit : Fin (2 * D.r) ≃ Fin D.r ⊕ Fin D.r :=
    { toFun := fun j => if hj : j.val < D.r then .inl ⟨j.val, hj⟩ else .inr ⟨j.val - D.r, by omega⟩
      invFun := Sum.elim (fun j => ⟨j.val, by omega⟩) (fun j => ⟨D.r + j.val, by omega⟩)
      left_inv := fun j => by
        dsimp only; split_ifs with hj
        · rfl
        · ext; dsimp; omega
      right_inv := fun s => by
        cases s with
        | inl j => simp [j.isLt]
        | inr j => simp [show ¬ D.r + j.val < D.r by omega] }
  rw [Fintype.sum_equiv eSplit (fun x => G2 D i x * v x)
      (fun s => G2 D i (eSplit.symm s) * v (eSplit.symm s))
      (fun j => by simp), Fintype.sum_sum_type]
  have hleft : (∑ j : Fin D.r, G2 D i (eSplit.symm (.inl j)) * v (eSplit.symm (.inl j))) =
      (mulMatFq D (M2 D ⟨i.val / D.r, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩ 0)).mulVec
        (fun j => (fqBasis D).repr y0 j) ⟨i.val % D.r, Nat.mod_lt _ D.hr⟩ := by
    simp only [Matrix.mulVec, dotProduct, hy0_repr]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : (⟨j.val, by omega⟩ : Fin (2 * D.r)).val < D.r := j.isLt
    have hj_div : (⟨j.val, by omega⟩ : Fin (2 * D.r)).val / D.r = 0 := Nat.div_eq_of_lt hj_lt
    have hj_mod : (⟨j.val, by omega⟩ : Fin (2 * D.r)).val % D.r = j.val := Nat.mod_eq_of_lt hj_lt
    change G2 D i ⟨j.val, by omega⟩ * v ⟨j.val, by omega⟩ = _
    simp only [G2, Matrix.of_apply, hj_div, hj_mod]
    rfl
  have hright : (∑ j : Fin D.r, G2 D i (eSplit.symm (.inr j)) * v (eSplit.symm (.inr j))) =
      (mulMatFq D (M2 D ⟨i.val / D.r, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩ 1)).mulVec
        (fun j => (fqBasis D).repr y1 j) ⟨i.val % D.r, Nat.mod_lt _ D.hr⟩ := by
    simp only [Matrix.mulVec, dotProduct, hy1_repr]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_div : (⟨D.r + j.val, by omega⟩ : Fin (2 * D.r)).val / D.r = 1 := by
      change (D.r + j.val) / D.r = 1
      rw [Nat.add_comm D.r, Nat.add_div_right _ D.hr, Nat.div_eq_of_lt j.isLt]
    have hj_mod : (⟨D.r + j.val, by omega⟩ : Fin (2 * D.r)).val % D.r = j.val := by
      change (D.r + j.val) % D.r = j.val
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
    change G2 D i ⟨D.r + j.val, by omega⟩ * v ⟨D.r + j.val, by omega⟩ = _
    simp only [G2, Matrix.of_apply, hj_div, hj_mod]
    rfl
  rw [hleft, hright, mulMatFq_mulVec, mulMatFq_mulVec]
  by_cases hi : i.val < D.r
  · rw [dif_pos hi]
    have hidiv : i.val / D.r = 0 := Nat.div_eq_of_lt hi
    have himod : i.val % D.r = i.val := Nat.mod_eq_of_lt hi
    have hw0 : wv 0 = M2 D 0 0 * y0 + M2 D 0 1 * y1 := by
      simp only [wv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      norm_num
    simp only [hidiv, himod, hw0, map_add, Finsupp.coe_add, Pi.add_apply]
    rfl
  · rw [dif_neg hi]
    have hidiv : i.val / D.r = 1 := by
      have hi2 := i.isLt
      have h1 : i.val = D.r + (i.val - D.r) := by omega
      rw [h1, Nat.add_comm D.r, Nat.add_div_right _ D.hr, Nat.div_eq_of_lt (by omega)]
    have himod : i.val % D.r = i.val - D.r := by
      have hi2 := i.isLt
      have h1 : i.val = D.r + (i.val - D.r) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
    have hw1 : wv 1 = M2 D 1 0 * y0 + M2 D 1 1 * y1 := by
      simp only [wv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      norm_num
    simp only [hidiv, himod, hw1, map_add, Finsupp.coe_add, Pi.add_apply]
    rfl

lemma G2_mulVec_eq_zero (D : FieldData) (v : Fin (2 * D.r) → ZMod D.p)
    (hv : (G2 D).mulVec v = 0) : v = 0 := by
  let y0 : D.Fq := ∑ j : Fin D.r, v ⟨j.val, by omega⟩ • fqBasis D j
  let y1 : D.Fq := ∑ j : Fin D.r, v ⟨D.r + j.val, by omega⟩ • fqBasis D j
  let wv : Fin 2 → D.Fq := (M2 D).mulVec (fun j => if j = 0 then y0 else y1)
  have hG := G2_mulVec D v
  rw [hv] at hG
  have hwv0 : wv 0 = 0 := by
    apply (fqBasis D).repr.injective
    rw [map_zero]
    ext j
    have h := congrFun hG ⟨j.val, by omega⟩
    dsimp only at h
    rw [dif_pos j.isLt] at h
    exact h.symm
  have hwv1 : wv 1 = 0 := by
    apply (fqBasis D).repr.injective
    rw [map_zero]
    ext j
    have h := congrFun hG ⟨D.r + j.val, by omega⟩
    dsimp only at h
    rw [dif_neg (by omega)] at h
    have hj' : (⟨D.r + j.val - D.r, by omega⟩ : Fin D.r) = j := Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [← hj']
    exact h.symm
  have hwv : (M2 D).mulVec (fun j => if j = 0 then y0 else y1) = 0 := by
    ext j; fin_cases j
    · exact hwv0
    · exact hwv1
  have hy_zero := M2_mulVec_eq_zero D _ hwv
  have hy0 : y0 = 0 := by simpa using congrFun hy_zero 0
  have hy1 : y1 = 0 := by simpa using congrFun hy_zero 1
  ext k
  by_cases hk : k.val < D.r
  · have hr := congrArg (fun z => (fqBasis D).repr z ⟨k.val, hk⟩) hy0
    rw [map_zero] at hr
    simp only [y0, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hr
    rw [Finset.sum_eq_single ⟨k.val, hk⟩] at hr
    · simpa using hr
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hr := congrArg (fun z => (fqBasis D).repr z ⟨k.val - D.r, by omega⟩) hy1
    rw [map_zero] at hr
    simp only [y1, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hr
    rw [Finset.sum_eq_single ⟨k.val - D.r, by omega⟩] at hr
    · simpa [show D.r + (k.val - D.r) = k.val by omega] using hr
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm

lemma G2_isUnit (D : FieldData) : IsUnit (G2 D).det := by
  have hinj : Function.Injective (G2 D).mulVec := by
    intro v₁ v₂ h
    rw [← sub_eq_zero]
    apply G2_mulVec_eq_zero D (v₁ - v₂)
    rw [Matrix.mulVec_sub, h, sub_self]
  have hbij : Function.Bijective (G2 D).mulVec :=
    (Fintype.bijective_iff_injective_and_card (G2 D).mulVec).mpr ⟨hinj, rfl⟩
  let g := Function.surjInv hbij.2
  let B : Matrix (Fin (2 * D.r)) (Fin (2 * D.r)) (ZMod D.p) := Matrix.of fun i j => g (Pi.single j 1) i
  have hmul : G2 D * B = 1 := by
    ext i j
    have hg := Function.surjInv_eq hbij.2 (Pi.single j 1)
    have hgi := congrFun hg i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hgi
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩

def invG2 (D : FieldData) : Matrix (Fin (2 * D.r)) (Fin (2 * D.r)) (ZMod D.p) :=
  (G2 D)⁻¹

lemma G2_mul_inv (D : FieldData) : G2 D * invG2 D = 1 :=
  Matrix.mul_nonsing_inv (G2 D) (G2_isUnit D)

lemma inv_mul_G2 (D : FieldData) : invG2 D * G2 D = 1 :=
  Matrix.nonsing_inv_mul (G2 D) (G2_isUnit D)

def L2 (D : FieldData) : (Fin (2 * D.r) → ZMod D.p) → (Fin (2 * D.r) → ZMod D.p) :=
  fun w => (invG2 D).mulVec w

def L2_fq2 (D : FieldData) (y : D.Fq2) : D.Fq2 :=
  (fq2EquivVec D).symm (L2 D (fq2EquivVec D y))

lemma fq2EquivVec_G2_mulVec (D : FieldData) (y : D.Fq2) :
    (G2 D).mulVec (fq2EquivVec D y) =
      fun i =>
        let wv := (M2 D).mulVec (fun j => if j = 0 then (fq2EquivPair D y).1 else (fq2EquivPair D y).2)
        if hi : i.val < D.r then (fqBasis D).repr (wv 0) ⟨i.val, hi⟩
        else (fqBasis D).repr (wv 1) ⟨i.val - D.r, by omega⟩ := by
  have hy0 : (∑ j : Fin D.r, fq2EquivVec D y ⟨j.val, by omega⟩ • fqBasis D j) = (fq2EquivPair D y).1 := by
    conv_rhs => rw [← (fqBasis D).sum_repr (fq2EquivPair D y).1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [fq2EquivVec, j.isLt]
  have hy1 : (∑ j : Fin D.r, fq2EquivVec D y ⟨D.r + j.val, by omega⟩ • fqBasis D j) = (fq2EquivPair D y).2 := by
    conv_rhs => rw [← (fqBasis D).sum_repr (fq2EquivPair D y).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [fq2EquivVec, show ¬ D.r + j.val < D.r by omega]
  have h := G2_mulVec D (fq2EquivVec D y)
  dsimp only at h
  rw [hy0, hy1] at h
  exact h

lemma isqrt_mul_self_q (D : FieldData) :
    FieldData.isqrt D.q * FieldData.isqrt D.q = FieldData.isqrt (D.q ^ 2) := by
  unfold FieldData.isqrt
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg D.q)]
  rw [show √((D.q : ℝ) ^ 2) = (D.q : ℝ) from Real.sqrt_sq (Nat.cast_nonneg D.q)]

lemma psi_add (D : FieldData) (a b : D.Fq) :
    D.psi (a + b) = D.psi a * D.psi b := by
  unfold FieldData.psi
  rw [map_add, ZMod.val_add]
  have hmod : (((Algebra.trace (ZMod D.p) D.Fq a).val + (Algebra.trace (ZMod D.p) D.Fq b).val) % D.p : ℤ) ≡
      ((Algebra.trace (ZMod D.p) D.Fq a).val + (Algebra.trace (ZMod D.p) D.Fq b).val : ℤ) [ZMOD D.p] := by
    exact Int.mod_modEq _ _
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hmod
  have hp0 : (D.p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.hp.ne_zero
  have hz : (((((Algebra.trace (ZMod D.p) D.Fq a).val + (Algebra.trace (ZMod D.p) D.Fq b).val) % D.p : ℕ) : ℤ)) =
      ((Algebra.trace (ZMod D.p) D.Fq a).val : ℤ) + (Algebra.trace (ZMod D.p) D.Fq b).val - k * (D.p : ℤ) := by
    have : (((((Algebra.trace (ZMod D.p) D.Fq a).val + (Algebra.trace (ZMod D.p) D.Fq b).val) % D.p : ℕ) : ℤ)) +
        (D.p : ℤ) * k = ((Algebra.trace (ZMod D.p) D.Fq a).val : ℤ) + (Algebra.trace (ZMod D.p) D.Fq b).val := by
      simpa using hk.symm
    linarith
  have hk' : ((((Algebra.trace (ZMod D.p) D.Fq a).val + (Algebra.trace (ZMod D.p) D.Fq b).val) % D.p : ℕ) : ℂ) =
      (((Algebra.trace (ZMod D.p) D.Fq a).val : ℕ) : ℂ) +
      (((Algebra.trace (ZMod D.p) D.Fq b).val : ℕ) : ℂ) - (k : ℂ) * (D.p : ℂ) := by
    have hc := congrArg (Int.cast : ℤ → ℂ) hz
    push_cast at hc
    exact hc
  rw [hk']
  have harg : 2 * Real.pi * Complex.I *
      ((((Algebra.trace (ZMod D.p) D.Fq a).val : ℕ) : ℂ) +
        (((Algebra.trace (ZMod D.p) D.Fq b).val : ℕ) : ℂ) - (k : ℂ) * (D.p : ℂ)) / (D.p : ℂ) =
      (2 * Real.pi * Complex.I * (((Algebra.trace (ZMod D.p) D.Fq a).val : ℕ) : ℂ) / (D.p : ℂ) +
       2 * Real.pi * Complex.I * (((Algebra.trace (ZMod D.p) D.Fq b).val : ℕ) : ℂ) / (D.p : ℂ)) +
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hp0]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

def phiFplusPair (D : FieldData) : Matrix (D.Fq × D.Fq) (D.Fq × D.Fq) ℂ :=
  frameMat (phiFplus D) * frameMatRight (phiFplus D)

lemma phiFplusPair_apply (D : FieldData) (y x : D.Fq × D.Fq) :
    phiFplusPair D y x = FieldData.isqrt (D.q ^ 2) * D.psi (x.1 * y.1 + x.2 * y.2) := by
  simp only [phiFplusPair, Matrix.mul_apply, frameMat, frameMatRight, Matrix.of_apply]
  rw [Finset.sum_eq_single (y.1, x.2)]
  · simp only [↓reduceIte, phiFplus, Matrix.of_apply]
    rw [show (FieldData.isqrt D.q * D.psi (x.2 * y.2)) * (FieldData.isqrt D.q * D.psi (x.1 * y.1)) =
        (FieldData.isqrt D.q * FieldData.isqrt D.q) * (D.psi (x.1 * y.1) * D.psi (x.2 * y.2)) by ring]
    rw [isqrt_mul_self_q, ← psi_add]
  · intro m _ hm
    by_cases h1 : y.1 = m.1
    · have h2 : m.2 ≠ x.2 := fun h => hm (Prod.ext h1.symm h)
      simp [if_neg h2]
    · simp [if_neg h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma phiFq2_eq_perm_mul (D : FieldData) :
    (Matrix.of fun (y x : D.Fq2) => FieldData.isqrt (D.q ^ 2) * D.psi (D.tr (x * y))) =
      permMat (L2_fq2 D) * (phiFplusPair D).submatrix (fq2EquivPair D) (fq2EquivPair D) := by
  ext y x
  simp only [Matrix.of_apply, Matrix.mul_apply, permMat, Matrix.submatrix_apply]
  let wv : Fin 2 → D.Fq :=
    (M2 D).mulVec (fun j => if j = 0 then (fq2EquivPair D y).1 else (fq2EquivPair D y).2)
  let y' : D.Fq2 := (fq2EquivPair D).symm (wv 0, wv 1)
  have hy'_vec : fq2EquivVec D y' = (G2 D).mulVec (fq2EquivVec D y) := by
    rw [fq2EquivVec_G2_mulVec]
    have hwv0 : wv 0 = M2 D 0 0 * (fq2EquivPair D y).1 + M2 D 0 1 * (fq2EquivPair D y).2 := by
      simp only [wv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      norm_num
    have hwv1 : wv 1 = M2 D 1 0 * (fq2EquivPair D y).1 + M2 D 1 1 * (fq2EquivPair D y).2 := by
      simp only [wv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      norm_num
    ext i
    by_cases hi : i.val < D.r
    · simp [fq2EquivVec, y', hi, hwv0]
    · simp [fq2EquivVec, y', hi, hwv1]
  have hL2 : L2_fq2 D y' = y := by
    unfold L2_fq2 L2
    rw [hy'_vec, Matrix.mulVec_mulVec, inv_mul_G2, Matrix.one_mulVec, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single y']
  · simp only [hL2, ↓reduceIte, one_mul, phiFplusPair_apply, y', Equiv.apply_symm_apply]
    rw [tr_mul_eq D x y]
  · intro z _ hz
    have hne : y ≠ L2_fq2 D z := by
      intro heq
      apply hz
      have h1 := congrArg (fq2EquivVec D) heq
      simp only [L2_fq2, Equiv.apply_symm_apply, L2] at h1
      have h2 := congrArg ((G2 D).mulVec) h1
      rw [Matrix.mulVec_mulVec, G2_mul_inv, Matrix.one_mulVec] at h2
      apply (fq2EquivVec D).injective
      rw [hy'_vec, h2]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h


lemma psi_zero (D : FieldData) : D.psi 0 = 1 := by
  unfold FieldData.psi
  simp

lemma psi_neg (D : FieldData) (a : D.Fq) : D.psi (-a) = star (D.psi a) := by
  have hstar : star (D.psi a) = Complex.exp
      (-(2 * Real.pi * Complex.I * (((Algebra.trace (ZMod D.p) D.Fq a).val : ℕ) : ℂ) / D.p)) := by
    unfold FieldData.psi
    rw [RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    ring
  have hmul : D.psi a * D.psi (-a) = 1 := by
    rw [← psi_add, add_neg_cancel, psi_zero]
  have hmul' : D.psi a * star (D.psi a) = 1 := by
    rw [hstar]
    unfold FieldData.psi
    rw [← Complex.exp_add]
    have hsum : 2 * ↑Real.pi * Complex.I * ↑(Algebra.trace (ZMod D.p) D.Fq a).val / ↑D.p +
        -(2 * ↑Real.pi * Complex.I * ↑(Algebra.trace (ZMod D.p) D.Fq a).val / ↑D.p) = 0 := by ring
    rw [hsum, Complex.exp_zero]
  exact mul_left_cancel₀ (by unfold FieldData.psi; exact Complex.exp_ne_zero _) (hmul.trans hmul'.symm)

lemma exists_trace_fq_ne_zero (D : FieldData) :
    ∃ c : D.Fq, Algebra.trace (ZMod D.p) D.Fq c ≠ 0 := by
  by_contra h
  exact Algebra.trace_ne_zero (ZMod D.p) D.Fq (LinearMap.ext fun c => not_not.mp (not_exists.mp h c))

lemma sum_psi_fq_eq_zero (D : FieldData) : (∑ u : D.Fq, D.psi u) = 0 := by
  obtain ⟨c, hc⟩ := exists_trace_fq_ne_zero D
  have : NeZero D.p := ⟨D.hp.ne_zero⟩
  have hval_pos : 0 < (Algebra.trace (ZMod D.p) D.Fq c).val := Nat.pos_of_ne_zero (by
    intro h0; exact hc (ZMod.val_injective D.p (by simpa using h0)))
  have hval_lt : (Algebra.trace (ZMod D.p) D.Fq c).val < D.p := ZMod.val_lt _
  have hne1 : D.psi c ≠ 1 := by
    intro h1
    unfold FieldData.psi at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hp0 : (D.p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.hp.ne_zero
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hc1 : (((Algebra.trace (ZMod D.p) D.Fq c).val : ℕ) : ℂ) = (k : ℂ) * (D.p : ℂ) := by
      have hk' : (2 * ↑Real.pi * Complex.I) * (((Algebra.trace (ZMod D.p) D.Fq c).val : ℕ) : ℂ) =
          (2 * ↑Real.pi * Complex.I) * ((k : ℂ) * (D.p : ℂ)) := by
        calc (2 * ↑Real.pi * Complex.I) * (((Algebra.trace (ZMod D.p) D.Fq c).val : ℕ) : ℂ)
            = (2 * ↑Real.pi * Complex.I * ↑(Algebra.trace (ZMod D.p) D.Fq c).val / ↑D.p) * ↑D.p := by
                field_simp [hp0]
          _ = (k * (2 * ↑Real.pi * Complex.I)) * ↑D.p := by rw [hk]
          _ = (2 * ↑Real.pi * Complex.I) * ((k : ℂ) * ↑D.p) := by ring
      exact mul_left_cancel₀ h2pi hk'
    have hZ : (((Algebra.trace (ZMod D.p) D.Fq c).val : ℕ) : ℤ) = k * (D.p : ℤ) := by
      exact Int.cast_injective (α := ℂ) (by simpa using hc1)
    have hle : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases hle with hk0 | hk1
    · nlinarith [D.hp.pos]
    · nlinarith [D.hp.pos]
  have hshift : D.psi c * (∑ u : D.Fq, D.psi u) = ∑ u : D.Fq, D.psi u := by
    rw [Finset.mul_sum]
    have h1 : (∑ u : D.Fq, D.psi c * D.psi u) = ∑ u : D.Fq, D.psi (c + u) :=
      Finset.sum_congr rfl fun u _ => (psi_add D c u).symm
    rw [h1]
    exact Equiv.sum_comp (Equiv.addLeft c) (fun u => D.psi u)
  have h0 : (D.psi c - 1) * (∑ u : D.Fq, D.psi u) = 0 := by
    linear_combination hshift
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hne1) h0

lemma phiFplus_unitary (D : FieldData) : (phiFplus D).conjTranspose * phiFplus D = 1 := by
  have hisqrt : FieldData.isqrt D.q * FieldData.isqrt D.q = (D.q : ℂ)⁻¹ := by
    unfold FieldData.isqrt
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg D.q)]
    simp
  have hconj_isqrt : star (FieldData.isqrt D.q) = FieldData.isqrt D.q := by
    unfold FieldData.isqrt
    exact RCLike.conj_ofReal _
  ext x1 x2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phiFplus, Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ y : D.Fq,
      star (FieldData.isqrt D.q * D.psi (x1 * y)) * (FieldData.isqrt D.q * D.psi (x2 * y)) =
        (D.q : ℂ)⁻¹ * D.psi ((x2 - x1) * y) := by
    intro y
    rw [star_mul, hconj_isqrt, ← psi_neg]
    calc D.psi (-(x1 * y)) * FieldData.isqrt D.q * (FieldData.isqrt D.q * D.psi (x2 * y))
        = (FieldData.isqrt D.q * FieldData.isqrt D.q) * (D.psi (-(x1 * y)) * D.psi (x2 * y)) := by ring
      _ = (D.q : ℂ)⁻¹ * D.psi (-(x1 * y) + x2 * y) := by rw [hisqrt, ← psi_add]
      _ = (D.q : ℂ)⁻¹ * D.psi ((x2 - x1) * y) := by rw [show -(x1 * y) + x2 * y = (x2 - x1) * y by ring]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hx : x1 = x2
  · subst hx
    simp only [sub_self, zero_mul, psi_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_Fq, ↓reduceIte]
    have hq0 : (D.q : ℂ) ≠ 0 := by
      have := D.one_lt_q
      exact Nat.cast_ne_zero.mpr (by omega)
    exact inv_mul_cancel₀ hq0
  · rw [if_neg hx]
    have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hsum : (∑ y : D.Fq, D.psi ((x2 - x1) * y)) = ∑ u : D.Fq, D.psi u :=
      Equiv.sum_comp (Equiv.mulLeft₀ (x2 - x1) hd) (fun u => D.psi u)
    rw [hsum, sum_psi_fq_eq_zero D, mul_zero]

lemma frameMat_conjTranspose_mul_self {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] [DecidableEq Y]
    {U : Matrix Y X ℂ} (hU : U.conjTranspose * U = 1) :
    (frameMat (A := A) U).conjTranspose * frameMat (A := A) U = 1 := by
  ext ⟨a1, x1⟩ ⟨a2, x2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frameMat, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have ha : (∑ b : A, ∑ y : Y, star (if b = a1 then U y x1 else 0) * (if b = a2 then U y x2 else 0)) =
      ∑ y : Y, star (if a1 = a1 then U y x1 else 0) * (if a1 = a2 then U y x2 else 0) := by
    rw [Finset.sum_eq_single a1]
    · intro b _ hb
      simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [ha]
  by_cases ha12 : a1 = a2
  · subst ha12
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    have hxy := congrFun (congrFun hU x1) x2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hxy
  · simp [ha12, Prod.mk.injEq]

lemma frameMatRight_conjTranspose_mul_self {X Y B : Type} [Fintype X] [Fintype Y] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    {U : Matrix Y X ℂ} (hU : U.conjTranspose * U = 1) :
    (frameMatRight (B := B) U).conjTranspose * frameMatRight (B := B) U = 1 := by
  ext ⟨x1, b1⟩ ⟨x2, b2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frameMatRight, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hcomm : (∑ y : Y, ∑ b : B, star (if b = b1 then U y x1 else 0) * (if b = b2 then U y x2 else 0)) =
      ∑ b : B, ∑ y : Y, star (if b = b1 then U y x1 else 0) * (if b = b2 then U y x2 else 0) :=
    Finset.sum_comm
  rw [hcomm, Finset.sum_eq_single b1]
  · by_cases hb12 : b1 = b2
    · subst hb12
      simp only [↓reduceIte, Prod.mk.injEq, and_true]
      have hxy := congrFun (congrFun hU x1) x2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hxy
    · simp [hb12, Prod.mk.injEq]
  · intro b _ hb; simp [hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma phiFplusPair_unitary (D : FieldData) :
    (phiFplusPair D).conjTranspose * phiFplusPair D = 1 := by
  have h1 : (frameMat (A := D.Fq) (phiFplus D)).conjTranspose * frameMat (phiFplus D) = 1 :=
    frameMat_conjTranspose_mul_self (phiFplus_unitary D)
  have h2 : (frameMatRight (B := D.Fq) (phiFplus D)).conjTranspose * frameMatRight (phiFplus D) = 1 :=
    frameMatRight_conjTranspose_mul_self (phiFplus_unitary D)
  unfold phiFplusPair
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (frameMat (phiFplus D)).conjTranspose,
    h1, Matrix.one_mul, h2]

lemma phiFplusPair_submatrix_unitary (D : FieldData) :
    ((phiFplusPair D).submatrix (fq2EquivPair D) (fq2EquivPair D)).conjTranspose *
      ((phiFplusPair D).submatrix (fq2EquivPair D) (fq2EquivPair D)) = 1 := by
  ext x1 x2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [(fq2EquivPair D).sum_comp (fun ab => star (phiFplusPair D ab (fq2EquivPair D x1)) *
    phiFplusPair D ab (fq2EquivPair D x2))]
  have h := congrFun (congrFun (phiFplusPair_unitary D) (fq2EquivPair D x1)) (fq2EquivPair D x2)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    (fq2EquivPair D).injective.eq_iff] using h

end AlgebraPart

section QuantumHelpers

lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_cons {n : ℕ} (g : Instr n) (c : List (Instr n)) :
    circUnitary (g :: c) = circUnitary c * embedOp (instrApp g).gate.mat (instrApp g).wires := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]


lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (M : Matrix Y X ℂ) (hM : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hnorm_sq : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ),
      ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) = ∑ i : ι, star (v i) * v i := by
    intro ι _ v
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      RCLike.star_def, mul_comm]
  have hlhs : ((‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ ^ 2 : ℝ) : ℂ) =
      ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, hnorm_sq, hnorm_sq]
    simp_rw [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    have hx : ∀ x₂ : X, (∑ y : Y, star (ψ x₁) * star (M y x₁) * (M y x₂ * ψ x₂)) =
        star (ψ x₁) * ((∑ y : Y, star (M y x₁) * M y x₂) * ψ x₂) := by
      intro x₂; rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hx]
    have hinner : ∀ x₂ : X, (∑ y : Y, star (M y x₁) * M y x₂) = (1 : Matrix X X ℂ) x₁ x₂ := by
      intro x₂
      have := congrFun (congrFun hM x₁) x₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    simp_rw [hinner, Matrix.one_apply]
    simp
  have hsq := Complex.ofReal_injective hlhs
  nlinarith [norm_nonneg (WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))), norm_nonneg ψ]

lemma embedOp_one' {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  by_cases hyz : y = z
  · subst hyz; simp [embedOp]
  · by_cases ha : ∀ a ∉ Set.range w, y a = z a
    · have hne : y ∘ w ≠ z ∘ w := by
        intro h; apply hyz; funext a
        by_cases hm : a ∈ Set.range w
        · rcases hm with ⟨i, rfl⟩; exact congrFun h i
        · exact ha a hm
      simp [embedOp, hyz, hne]
    · simp only [embedOp, Matrix.of_apply, Matrix.one_apply, if_neg hyz, if_neg ha]

lemma embedOp_conjTranspose' {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  ext y z
  simp only [Matrix.star_apply, embedOp, Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔
      (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

lemma embedOp_mul' {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  let Rest := {a : Fin n // a ∉ Set.range w} → Bool
  let split : Qubits n ≃ Qubits k × Rest :=
    { toFun := fun q => (q ∘ w, fun a => q a.1)
      invFun := fun p a =>
        if h : ∃ i, w i = a then p.1 (Classical.choose h) else p.2 ⟨a, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩
      left_inv := fun q => by
        funext a; by_cases h : ∃ i, w i = a
        · simp [dif_pos h, Classical.choose_spec h]
        · simp [dif_neg h]
      right_inv := fun p => by
        apply Prod.ext
        · funext i
          have h : ∃ j, w j = w i := ⟨i, rfl⟩
          change (if h : ∃ j, w j = w i then p.1 (Classical.choose h) else _) = p.1 i
          rw [dif_pos h, w.injective (Classical.choose_spec h)]
        · funext a
          have h : ¬ ∃ i, w i = a.1 := fun ⟨i, hi⟩ => a.2 ⟨i, hi⟩
          change (if h : ∃ i, w i = a.1 then _ else p.2 ⟨a.1, _⟩) = p.2 a
          rw [dif_neg h] }
  have hem : ∀ (M : Matrix (Qubits k) (Qubits k) ℂ) (y z : Qubits n),
      embedOp M w y z = if (split y).2 = (split z).2 then M (split y).1 (split z).1 else 0 := by
    intro M y z
    have hiff : (∀ a : Fin n, a ∉ Set.range w → y a = z a) ↔ (split y).2 = (split z).2 := by
      constructor
      · intro h; funext a; exact h a.1 a.2
      · intro h a ha; exact congrFun h ⟨a, ha⟩
    by_cases hc : ∀ a : Fin n, a ∉ Set.range w → y a = z a
    · rw [embedOp, Matrix.of_apply, if_pos hc, if_pos (hiff.mp hc)]; rfl
    · rw [embedOp, Matrix.of_apply, if_neg hc, if_neg (mt hiff.mpr hc)]
  ext y z
  rw [Matrix.mul_apply, ← split.symm.sum_comp, Fintype.sum_prod_type, hem (A * B)]
  have hterm : ∀ x₁ x₂,
      embedOp A w y (split.symm (x₁, x₂)) * embedOp B w (split.symm (x₁, x₂)) z =
      (if (split y).2 = x₂ then A (split y).1 x₁ else 0) *
      (if x₂ = (split z).2 then B x₁ (split z).1 else 0) := by
    intro x₁ x₂
    rw [hem, hem]
    simp only [Equiv.apply_symm_apply]
  simp_rw [hterm]
  by_cases h2 : (split y).2 = (split z).2
  · rw [if_pos h2, h2]
    rw [Finset.sum_comm, Finset.sum_eq_single (split z).2]
    · simp only [ite_true]
      rfl
    · intro x₂ _ hx₂; simp [Ne.symm hx₂]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg h2]
    symm
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
    by_cases h1 : (split y).2 = x₂
    · have h3 : x₂ ≠ (split z).2 := fun h => h2 (h1.trans h)
      simp [h3]
    · simp [h1]


lemma embedOp_embedOp' {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  by_cases h1 : ∀ a ∉ Set.range (w.trans e), y a = z a
  · have he : ∀ a ∉ Set.range e, y a = z a := fun a ha => h1 a fun ⟨i, hi⟩ => ha ⟨w i, hi⟩
    have hw : ∀ b ∉ Set.range w, (y ∘ e) b = (z ∘ e) b := fun b hb =>
      h1 (e b) fun ⟨i, hi⟩ => hb ⟨i, e.injective hi⟩
    simp only [embedOp, Matrix.of_apply, if_pos h1, if_pos he, if_pos hw]; rfl
  · by_cases he : ∀ a ∉ Set.range e, y a = z a
    · have hw : ¬ (∀ b ∉ Set.range w, (y ∘ e) b = (z ∘ e) b) := by
        intro hw; apply h1; intro a ha
        by_cases hae : a ∈ Set.range e
        · rcases hae with ⟨b, rfl⟩; exact hw b fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
        · exact he a hae
      simp only [embedOp, Matrix.of_apply, if_neg h1, if_pos he, if_neg hw]
    · simp only [embedOp, Matrix.of_apply, if_neg h1, if_neg he]

lemma instrApp_mapInstr' {m n : ℕ} (e : Fin m ↪ Fin n) (g : Instr m) :
    embedOp (instrApp (mapInstr e g)).gate.mat (instrApp (mapInstr e g)).wires =
      embedOp (embedOp (instrApp g).gate.mat (instrApp g).wires) e := by
  cases g with
  | h i | s i | t i | x i => rw [embedOp_embedOp']; rfl
  | cnot i j hij =>
      rw [embedOp_embedOp']
      have hw : wire2 (e i) (e j) (fun h => hij (e.injective h)) = (wire2 i j hij).trans e := by
        ext a; fin_cases a <;> rfl
      dsimp only [mapInstr, instrApp]
      congr 1

lemma circUnitary_mapCirc' {m n : ℕ} (e : Fin m ↪ Fin n) (c : List (Instr m)) :
    circUnitary (mapCirc e c) = embedOp (circUnitary c) e := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one']
  | cons g gs ih =>
      simp only [mapCirc, List.map_cons]
      rw [circUnitary_cons]
      change circUnitary (mapCirc e gs) * _ = _
      rw [ih, instrApp_mapInstr', circUnitary_cons, ← embedOp_mul']


lemma p_lt_two_pow_labW (D : FieldData) : D.p < 2 ^ D.labW := by
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := Nat.le_pow_clog (by norm_num) _
  have hpq : D.p ≤ D.q := Nat.le_self_pow D.hr.ne' D.p
  have hq : 1 < D.q := D.one_lt_q
  have : D.q < D.q ^ 2 := by nlinarith
  omega

lemma labW_pos (D : FieldData) : 0 < D.labW := by
  have h1 : 1 < D.q ^ 2 := by have := D.one_lt_q; nlinarith
  exact Nat.clog_pos (by norm_num) h1



lemma tagCode_inl_injective (D : FieldData) :
    Function.Injective (fun a : D.Fq => D.tagCode (.inl a)) := by
  have : NeZero D.p := ⟨D.hp.ne_zero⟩
  have hlabW := labW_pos D
  have hlt := p_lt_two_pow_labW D
  intro a1 a2 h
  apply (fqBasis D).repr.injective
  ext j
  apply ZMod.val_injective D.p
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < D.labW
  · have hidx : (j.val + 1) * D.labW + b < (D.r + 1) * D.labW := by nlinarith [j.isLt]
    have hc := congr_fun h ⟨(j.val + 1) * D.labW + b, hidx⟩
    have hdiv : ((j.val + 1) * D.labW + b) / D.labW = j.val + 1 := by
      rw [Nat.mul_comm (j.val + 1) D.labW, Nat.mul_add_div hlabW, Nat.div_eq_of_lt hb, add_zero]
    have hmod : ((j.val + 1) * D.labW + b) % D.labW = b := by
      rw [Nat.mul_comm (j.val + 1) D.labW, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    simp only [FieldData.tagCode, packNat, hdiv, hmod, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel] at hc
    rw [val_fqBasis_repr, val_fqBasis_repr]
    exact hc
  · have hb1 : ((fqBasis D).repr a1 j).val < 2 ^ b := lt_of_lt_of_le (lt_trans (ZMod.val_lt _) hlt)
      (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hb))
    have hb2 : ((fqBasis D).repr a2 j).val < 2 ^ b := lt_of_lt_of_le (lt_trans (ZMod.val_lt _) hlt)
      (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hb))
    rw [Nat.testBit_lt_two_pow hb1, Nat.testBit_lt_two_pow hb2]

end QuantumHelpers

section ClassicalParsers

open OAI.MetricKMedian.Binary
open LocalHamiltonian (encBin)

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  induction n using Nat.binaryRec generalizing k with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit]
    · have hne : n = 0 → b = true := fun hn => by cases hb : b <;> simp_all
      rw [Nat.bits_append_bit n b hne, List.length_cons]
      cases k with
      | zero =>
        simp only [Nat.le_zero_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff,
          not_lt, pow_zero]
        cases b
        · simp only [Nat.bit, cond_false]
          exact Nat.pos_of_ne_zero fun hn => h0 ⟨by omega, rfl⟩
        · simp [Nat.bit]
      | succ k =>
        rw [Nat.add_le_add_iff_right, ih, Nat.pow_succ']
        cases b <;> simp [Nat.bit] <;> omega

lemma bits_length_sub_one_eq_clog2 {m : ℕ} (hm : 1 ≤ m) :
    (m - 1).bits.length = Nat.clog 2 m := by
  apply Nat.le_antisymm
  · rw [natBits_length_le_iff]
    have h := (Nat.clog_le_iff_le_pow (by decide) (x := m) (y := Nat.clog 2 m)).mp le_rfl
    omega
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    have h := natBits_length_le_iff.mp (le_refl (m - 1).bits.length)
    omega

@[fun_prop]
lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

@[fun_prop]
lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩
  rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_natBodd : Automatic.Poly Nat.bodd :=
  ⟨PolyProgram.natOdd⟩

@[fun_prop]
lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩
  exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

@[fun_prop]
lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

def decodeBits (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

@[fun_prop]
lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) := by fun_prop
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by
      change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1)
      omega)
  have hrev : Automatic.Poly (fun bs : List Bool => bs.reverse) := by fun_prop
  have h0 : Automatic.Poly (fun _ : List Bool => (0 : ℕ)) := by fun_prop
  rcases hrev with ⟨Prev⟩
  rcases h0 with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool} (hbs : Automatic.Poly bs) :
    Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit, decodeBits]
    · have hne : n = 0 → b = true := fun hn => by
        cases hb : b
        · exact absurd ⟨hn, hb⟩ h0
        · rfl
      simp only [decodeBits, Nat.bits_append_bit n b hne, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change 2 * decodeBits n.bits + (if b then 1 else 0) = Nat.bit b n
      rw [ih]
      cases b <;> simp [Nat.bit]

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  have hx := natBits_length_le_iff.mp (le_refl x.bits.length)
  have hy := natBits_length_le_iff.mp (le_refl y.bits.length)
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

@[fun_prop]
lemma poly_prodList : Automatic.Poly prodList := by
  have hop : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2) := by fun_prop
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases hop with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    have hmul := natBits_mul_length_le b a
    exact hmul.trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  have hid : Automatic.Poly (fun as : List ℕ => as) := by fun_prop
  have h1 : Automatic.Poly (fun _ : List ℕ => (1 : ℕ)) := by fun_prop
  rcases hid with ⟨Pid⟩
  rcases h1 with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

@[fun_prop]
lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ} (has : Automatic.Poly as) :
    Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ (acc : ℕ), (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := by
    intro acc
    induction n generalizing acc with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
  induction m.bits with
  | nil => simp
  | cons b tl ih => simp; omega

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons hd tl ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons hd tl ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]'(by rw [encBin_length]; omega) = true := by
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact flatMap_pair_getElem_even m.bits j hj

lemma encBin_getElem_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]'(by rw [encBin_length]; omega) = m.bits[j] := by
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact flatMap_pair_getElem_odd m.bits j hj

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega), encBin_getElem_even hj]

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega), encBin_getElem_odd hj]

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

@[fun_prop]
lemma poly_binEndAfter_pair : Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter; fun_prop

@[fun_prop]
lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

@[fun_prop]
lemma poly_parseBinFrom_pair : Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom; fun_prop

@[fun_prop]
lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by
      rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]
  rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩
  unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have him : i - pre.length < 2 * m.bits.length := by omega
      have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *
          have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe] at hadd
          simp only [Bool.false_xor] at hadd
          rw [← hadd]
          simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by
      rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    exact List.filter_eq_nil_iff.mpr fun i _ => by simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) := by
        apply List.filter_congr; intro i hi; rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hb_odd : Nat.bodd (2 * s + 2 * k + 1) = true := by rw [Nat.bodd_add, hb_even]; decide
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, hb_odd, show 2 * s ≤ 2 * s + 2 * k + 1 by omega,
          show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hlt_sub : 2 * j + 1 < (encBin m).length := by rw [encBin_length]; omega
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left hlt_sub]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun i hi => by rw [List.mem_range] at hi; simp [hi]
  have h2 : ((List.range d).map (n + ·)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp
  rw [h1, h2, List.append_nil]

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0
def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0
def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)
def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))
def labWRaw (xs : List Bool) : ℕ :=
  (qRaw xs * qRaw xs - 1).bits.length

@[fun_prop] lemma poly_pRaw : Automatic.Poly pRaw := by unfold pRaw; fun_prop
@[fun_prop] lemma poly_pEndRaw : Automatic.Poly pEndRaw := by unfold pEndRaw; fun_prop
@[fun_prop] lemma poly_rRaw : Automatic.Poly rRaw := by unfold rRaw; fun_prop
@[fun_prop] lemma poly_qRaw : Automatic.Poly qRaw := by unfold qRaw; fun_prop
@[fun_prop] lemma poly_labWRaw : Automatic.Poly labWRaw := by unfold labWRaw; fun_prop

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]
    omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *
  omega

lemma pRaw_encData (D : FieldData) (tail : List Bool) : pRaw (D.encData ++ tail) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ tail = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ tail) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]
  exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ tail) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (tail : List Bool) :
    pEndRaw (D.encData ++ tail) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ tail = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ tail) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]
  simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ tail) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (tail : List Bool) : rRaw (D.encData ++ tail) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw
  rw [pEndRaw_encData D tail]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ tail = encBin D.p ++ encBin D.r ++ (suf ++ tail) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ tail) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (tail : List Bool) : qRaw (D.encData ++ tail) = D.q := by
  unfold qRaw
  rw [rRaw_encData, pRaw_encData]
  have hr : D.r ≤ (D.encData ++ tail).length := (encData_length_ge_r D).trans (by simp)
  rw [filter_range_lt_eq hr]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]
  rfl

lemma labWRaw_encData (D : FieldData) (tail : List Bool) : labWRaw (D.encData ++ tail) = D.labW := by
  unfold labWRaw FieldData.labW
  rw [qRaw_encData, ← sq]
  have hq : 1 ≤ D.q ^ 2 := by have := D.one_lt_q; nlinarith
  exact bits_length_sub_one_eq_clog2 hq

def toRawInstr {m : ℕ} : Instr m → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

def fuelVec (xs : List Bool) : List ℕ :=
  (true :: true :: xs).flatMap (fun _ =>
    (true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ => List.range 2048)))

def fuelIdx (xs : List Bool) : List ℕ :=
  List.range (fuelVec xs).length

def rangeFuel (fuel : List ℕ) (n : ℕ) : List ℕ :=
  fuel.filter (fun i => decide (i < n))

def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool :=
  ((rangeFuel fuel n).map (fun _ => true)) ++ [false]

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then
    encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else
    encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

@[fun_prop] lemma poly_fuelVec : Automatic.Poly fuelVec := by unfold fuelVec; fun_prop
@[fun_prop] lemma poly_fuelIdx : Automatic.Poly fuelIdx := by unfold fuelIdx; fun_prop
@[fun_prop] lemma poly_rangeFuel : Automatic.Poly (fun p : List ℕ × ℕ => rangeFuel p.1 p.2) := by
  unfold rangeFuel; fun_prop
@[fun_prop] lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel; fun_prop
@[fun_prop] lemma poly_encRawInstrFuel :
    Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel; fun_prop
@[fun_prop] lemma poly_encRawLayerFuel :
    Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel; fun_prop

@[fun_prop] lemma poly_rangeFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => rangeFuel (fuel x) (n x)) :=
  poly_rangeFuel.comp (hf.pair hn)

@[fun_prop] lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  unfold encNatFuel; fun_prop

@[fun_prop] lemma poly_encRawInstrFuel_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {g : α → ℕ × ℕ × ℕ}
    (hf : Automatic.Poly fuel) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => encRawInstrFuel (fuel x) (g x)) := by
  unfold encRawInstrFuel; fun_prop

@[fun_prop] lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {gs : α → List (ℕ × ℕ × ℕ)}
    (hf : Automatic.Poly fuel) (hgs : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) :=
  poly_encRawLayerFuel.comp (hf.pair hgs)

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) :
    encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel rangeFuel encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by
    apply List.ext_getElem <;> simp
  rw [hrep]

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | s i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | t i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | x i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ =>
    simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 4 ≤ F),
      encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]
  rw [encNatFuel_eq hc, List.flatMap_map]
  congr 1
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g,
      ih (by simp at hc; omega)]

lemma fuelVec_length_eq (xs : List Bool) :
    (fuelVec xs).length = (xs.length + 2) ^ 3 * 2048 := by
  have h1 : ∀ {α β} (l : List α) (f : α → List β) (k : ℕ),
      (∀ a, (f a).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk
    induction l with
    | nil => simp
    | cons a tl ih => simp [hk a, ih]; ring
  unfold fuelVec
  rw [h1 _ _ ((xs.length + 2) ^ 2 * 2048)]
  · simp; ring
  · intro _
    rw [h1 _ _ ((xs.length + 2) * 2048)]
    · simp; ring
    · intro _
      rw [h1 _ _ 2048 (fun _ => by simp)]
      simp

lemma labW_le_two_encData_sq (D : FieldData) :
    D.labW ≤ 2 * D.encData.length ^ 2 := by
  have hp : D.p < 2 ^ D.p.bits.length := natBits_length_le_iff.mp le_rfl
  have hq : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < 2 ^ (D.p.bits.length * D.r)
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left hp (by have := D.hr; omega)
  have hq2 : D.q ^ 2 < 2 ^ (2 * D.p.bits.length * D.r) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (D.p.bits.length * D.r) * 2 ^ (D.p.bits.length * D.r) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * D.p.bits.length * D.r) := by rw [← Nat.pow_add]; ring_nf
  have hclog : D.labW ≤ 2 * D.p.bits.length * D.r := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact le_of_lt hq2
  have hp_len : D.p.bits.length ≤ D.encData.length := by
    obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
    rw [hsuf, List.length_append, List.length_append, encBin_length]
    omega
  have hr_len : D.r ≤ D.encData.length := encData_length_ge_r D
  calc D.labW ≤ 2 * D.p.bits.length * D.r := hclog
    _ ≤ 2 * D.encData.length * D.encData.length := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp_len) hr_len
    _ = 2 * D.encData.length ^ 2 := by ring

lemma labW_le_two_log2_q_add_two (D : FieldData) : D.labW ≤ 2 * Nat.log 2 D.q + 2 := by
  unfold FieldData.labW
  rw [Nat.clog_le_iff_le_pow (by decide)]
  have hq : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
  have hq2 : D.q ^ 2 < 2 ^ (2 * Nat.log 2 D.q + 2) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (Nat.log 2 D.q + 1) * 2 ^ (Nat.log 2 D.q + 1) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * Nat.log 2 D.q + 2) := by rw [← Nat.pow_add]; ring_nf
  exact le_of_lt hq2

def falseIdx (ys : List Bool) : List ℕ :=
  (List.range ys.length).filter (fun i => !ys[i]?.getD true)

def splitUnary (ys : List Bool) : List ℕ :=
  let fs := falseIdx ys
  (List.zip fs (0 :: fs.map (· + 1))).map (fun p => p.1 - p.2)

@[fun_prop] lemma poly_falseIdx : Automatic.Poly falseIdx := by unfold falseIdx; fun_prop
@[fun_prop] lemma poly_splitUnary : Automatic.Poly splitUnary := by unfold splitUnary; fun_prop

lemma falseIdx_append (a b : List Bool) :
    falseIdx (a ++ b) = falseIdx a ++ (falseIdx b).map (a.length + ·) := by
  unfold falseIdx
  rw [List.length_append, List.range_add, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [List.getElem?_append_left hi]
  · induction (List.range b.length) with
    | nil => simp
    | cons j tl ih =>
        simp only [List.map_cons, List.filter_cons]
        have hget : (a ++ b)[a.length + j]? = b[j]? := by
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        rw [hget]
        cases h : (!b[j]?.getD true) <;> simp [h, ih]

lemma falseIdx_encNat (n : ℕ) : falseIdx (encNat n) = [n] := by
  unfold falseIdx encNat
  rw [List.length_append, List.length_replicate, List.length_singleton, List.range_succ,
    List.filter_append]
  have h1 : (List.range n).filter (fun i => !(List.replicate n true ++ [false])[i]?.getD true) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    rw [List.mem_range] at hi
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      List.getElem_replicate]
    simp
  have h2 : (List.replicate n true ++ [false])[n]? = some false := by
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
    rfl
  simp [h1, h2]

lemma splitUnary_encNat_append (n : ℕ) (rest : List Bool) :
    splitUnary (encNat n ++ rest) = n :: splitUnary rest := by
  unfold splitUnary
  rw [falseIdx_append, falseIdx_encNat]
  have hlen : (encNat n).length = n + 1 := by simp [encNat]
  rw [hlen]
  simp only [List.singleton_append, List.map_cons, List.zip_cons_cons, List.map_cons,
    Nat.sub_zero, List.cons.injEq, true_and]
  have hshift : ∀ (l : List ℕ) (k : ℕ),
      (List.zip (l.map (n + 1 + ·)) (k :: (l.map (n + 1 + ·)).map (· + 1))).map (fun p => p.1 - p.2) =
        (List.zip l ((k - (n + 1)) :: l.map (· + 1))).map (fun p => p.1 - p.2) →
      True := fun _ _ _ => trivial
  clear hshift
  suffices hgen : ∀ (l1 l2 : List ℕ),
      (List.zip (l1.map (n + 1 + ·)) (l2.map (n + 1 + ·))).map (fun p => p.1 - p.2) =
        (List.zip l1 l2).map (fun p => p.1 - p.2) by
    have h0 : (n + 1) :: (List.map (n + 1 + ·) (falseIdx rest)).map (· + 1) =
        (0 :: (falseIdx rest).map (· + 1)).map (n + 1 + ·) := by
      simp only [List.map_cons, Nat.add_zero, List.map_map, Function.comp_def]
      congr 1
    rw [h0]
    exact hgen (falseIdx rest) (0 :: (falseIdx rest).map (· + 1))
  intro l1 l2
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    cases l2 with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
      exact ⟨by omega, ih ys⟩

lemma splitUnary_flatMap_encNat (ns : List ℕ) (rest : List Bool) :
    splitUnary (ns.flatMap encNat ++ rest) = ns ++ splitUnary rest := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append]
    rw [splitUnary_encNat_append, ih]

def parseInstrStep (st : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)) (tok : ℕ) :
    (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) :=
  if st.1.1 = 0 then
    if tok = 4 then ((1, 4, 0), st.2) else ((2, tok, 0), st.2)
  else if st.1.1 = 1 then
    ((3, st.1.2.1, tok), st.2)
  else if st.1.1 = 2 then
    ((0, 0, 0), (st.1.2.1, tok, 0) :: st.2)
  else
    ((0, 0, 0), (st.1.2.1, st.1.2.2, tok) :: st.2)

@[fun_prop] lemma poly_parseInstrStep :
    Automatic.Poly (fun p : ((ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ => parseInstrStep p.1 p.2) := by
  unfold parseInstrStep; fun_prop

lemma parseInstrStep_foldl_inv (pre : List ℕ) (st0 : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ))
    (M : ℕ) (h4 : 4 ≤ M)
    (hph0 : st0.1.1.bits.length ≤ M)
    (hop0 : st0.1.2.1.bits.length ≤ M) (ha0 : st0.1.2.2.bits.length ≤ M)
    (hpre : ∀ x ∈ pre, x.bits.length ≤ M) :
    let res := pre.foldl parseInstrStep st0
    res.1.1.bits.length ≤ M ∧ res.1.2.1.bits.length ≤ M ∧ res.1.2.2.bits.length ≤ M ∧
      ∃ newPart : List (ℕ × ℕ × ℕ), res.2 = newPart ++ st0.2 ∧ newPart.length ≤ pre.length ∧
        ∀ t ∈ newPart, t.1.bits.length ≤ M ∧ t.2.1.bits.length ≤ M ∧ t.2.2.bits.length ≤ M := by
  induction pre generalizing st0 with
  | nil => exact ⟨hph0, hop0, ha0, [], rfl, by simp, fun _ h => by cases h⟩
  | cons tok rest ih =>
    have htok : tok.bits.length ≤ M := hpre tok (by simp)
    have hrest : ∀ x ∈ rest, x.bits.length ≤ M := fun x hx => hpre x (by simp [hx])
    have h4b : (4 : ℕ).bits.length ≤ M := by
      have : (4 : ℕ).bits.length = 3 := by decide
      omega
    have h1M : 1 ≤ M := by omega
    have h2M : 2 ≤ M := by omega
    have hb1 : (1 : ℕ).bits.length ≤ M := by
      have : (1 : ℕ).bits.length = 1 := by decide
      omega
    have hb2 : (2 : ℕ).bits.length ≤ M := by
      have : (2 : ℕ).bits.length = 2 := by decide
      omega
    have hb3 : (3 : ℕ).bits.length ≤ M := by
      have : (3 : ℕ).bits.length = 2 := by decide
      omega
    have h0b : (0 : ℕ).bits.length ≤ M := by simp
    let st1 := parseInstrStep st0 tok
    have hstep_b : st1.1.1.bits.length ≤ M ∧ st1.1.2.1.bits.length ≤ M ∧ st1.1.2.2.bits.length ≤ M := by
      dsimp only [st1, parseInstrStep]
      by_cases h0 : st0.1.1 = 0
      · rw [if_pos h0]
        by_cases ht : tok = 4 <;> simp [ht, h1M, hb2, h4b, h0b, htok]
      · rw [if_neg h0]
        by_cases h1 : st0.1.1 = 1
        · rw [if_pos h1]; simp [hb3, hop0, htok]
        · rw [if_neg h1]
          by_cases h2 : st0.1.1 = 2 <;> simp [h2, h0b]
    obtain ⟨h1, h2, h3, newPart, hacc, hlen, hmem⟩ :=
      ih st1 hstep_b.1 hstep_b.2.1 hstep_b.2.2 hrest
    refine ⟨h1, h2, h3, ?_⟩
    by_cases h0 : st0.1.1 = 0
    · by_cases ht : tok = 4
      · have hst1_2 : st1.2 = st0.2 := by simp [st1, parseInstrStep, h0, ht]
        rw [hst1_2] at hacc
        exact ⟨newPart, hacc, Nat.le_succ_of_le hlen, hmem⟩
      · have hst1_2 : st1.2 = st0.2 := by simp [st1, parseInstrStep, h0, ht]
        rw [hst1_2] at hacc
        exact ⟨newPart, hacc, Nat.le_succ_of_le hlen, hmem⟩
    · by_cases h1' : st0.1.1 = 1
      · have hst1_2 : st1.2 = st0.2 := by simp [st1, parseInstrStep, h0, h1']
        rw [hst1_2] at hacc
        exact ⟨newPart, hacc, Nat.le_succ_of_le hlen, hmem⟩
      · by_cases h2' : st0.1.1 = 2
        · have hst1_2 : st1.2 = (st0.1.2.1, tok, 0) :: st0.2 := by
            simp [st1, parseInstrStep, h0, h1', h2']
          rw [hst1_2] at hacc
          refine ⟨newPart ++ [(st0.1.2.1, tok, 0)], by simpa [List.append_assoc] using hacc,
            by simpa using Nat.succ_le_succ hlen, fun t ht => ?_⟩
          rcases List.mem_append.mp ht with ht1 | ht2
          · exact hmem t ht1
          · simp only [List.mem_singleton] at ht2; subst ht2; exact ⟨hop0, htok, h0b⟩
        · have hst1_2 : st1.2 = (st0.1.2.1, st0.1.2.2, tok) :: st0.2 := by
            simp [st1, parseInstrStep, h0, h1', h2']
          rw [hst1_2] at hacc
          refine ⟨newPart ++ [(st0.1.2.1, st0.1.2.2, tok)], by simpa [List.append_assoc] using hacc,
            by simpa using Nat.succ_le_succ hlen, fun t ht => ?_⟩
          rcases List.mem_append.mp ht with ht1 | ht2
          · exact hmem t ht1
          · simp only [List.mem_singleton] at ht2; subst ht2; exact ⟨hop0, ha0, htok⟩

lemma enc_triple_le {M : ℕ} (t : ℕ × ℕ × ℕ) (h1 : t.1.bits.length ≤ M)
    (h2 : t.2.1.bits.length ≤ M) (h3 : t.2.2.bits.length ≤ M) :
    (Automatic.enc t).length ≤ 6 * M + 2 := by
  change (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (t.1, (t.2.1, t.2.2))).length ≤ _
  simp only [encodePair_length]
  omega

lemma le_encPair_left (a b : ℕ) : a ≤ 2 * a + 1 + b := by omega
lemma le_encPair_right (a b : ℕ) : b ≤ 2 * a + 1 + b := by omega

lemma foldl_enc_nat_alg (L M len1 len2 nlen : ℕ) (hM : M ≤ L + 4) (hn : nlen ≤ L)
    (h1 : len1 ≤ 6 * M + 2) (h2 : len2 ≤ nlen * (2 * (6 * M + 2) + 1) + L) :
    2 * len1 + 1 + len2 ≤ 20 * L ^ 2 + 100 * L + 100 := by
  have hm1 : 2 * (6 * M + 2) + 1 ≤ 12 * L + 53 := by omega
  have hm2 : nlen * (2 * (6 * M + 2) + 1) ≤ 12 * L ^ 2 + 53 * L := by
    have := Nat.mul_le_mul hn hm1
    have hm3 : L * (12 * L + 53) = 12 * L ^ 2 + 53 * L := by ring
    exact this.trans_eq hm3
  have h12M : 2 * (6 * M + 2) + 1 ≤ 12 * L + 53 := by omega
  omega

lemma parseInstrStep_foldl_enc_bound (as pre suf : List ℕ)
    (x : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)) (he : as = pre ++ suf) :
    (Automatic.enc (pre.foldl parseInstrStep x)).length ≤
      20 * (encodePair (encodeList Nat.bits) Automatic.enc (as, x)).length ^ 2 +
        100 * (encodePair (encodeList Nat.bits) Automatic.enc (as, x)).length + 100 := by
  let L := (encodePair (encodeList Nat.bits) Automatic.enc (as, x)).length
  let M := max 4 (max x.1.1.bits.length (max x.1.2.1.bits.length (max x.1.2.2.bits.length (encodeList Nat.bits as).length)))
  have ha : (encodeList Nat.bits as).length ≤ L := by simp only [L, encodePair_length]; exact le_encPair_left _ _
  have hx : (Automatic.enc x).length ≤ L := by simp only [L, encodePair_length]; exact le_encPair_right _ _
  have hx1 : (Automatic.enc x.1).length ≤ L := by
    have h0 : (Automatic.enc x.1).length ≤ (encodePair Automatic.enc Automatic.enc (x.1, x.2)).length := by
      simp only [encodePair_length]; exact le_encPair_left _ _
    exact h0.trans hx
  have hx2_le : (Automatic.enc x.2).length ≤ L := by
    have h0 : (Automatic.enc x.2).length ≤ (encodePair Automatic.enc Automatic.enc (x.1, x.2)).length := by
      simp only [encodePair_length]; exact le_encPair_right _ _
    exact h0.trans hx
  have hph : x.1.1.bits.length ≤ L := by
    have h0 : x.1.1.bits.length ≤ (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (x.1.1, (x.1.2.1, x.1.2.2))).length := by
      simp only [encodePair_length]; exact le_encPair_left _ _
    exact h0.trans hx1
  have hx12 : (encodePair Nat.bits Nat.bits (x.1.2.1, x.1.2.2)).length ≤ L := by
    have h0 : (encodePair Nat.bits Nat.bits (x.1.2.1, x.1.2.2)).length ≤
        (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (x.1.1, (x.1.2.1, x.1.2.2))).length := by
      simp only [encodePair_length]; exact le_encPair_right _ _
    exact h0.trans hx1
  have hop : x.1.2.1.bits.length ≤ L := by
    have h0 : x.1.2.1.bits.length ≤ (encodePair Nat.bits Nat.bits (x.1.2.1, x.1.2.2)).length := by
      simp only [encodePair_length]; exact le_encPair_left _ _
    exact h0.trans hx12
  have ha' : x.1.2.2.bits.length ≤ L := by
    have h0 : x.1.2.2.bits.length ≤ (encodePair Nat.bits Nat.bits (x.1.2.1, x.1.2.2)).length := by
      simp only [encodePair_length]; exact le_encPair_right _ _
    exact h0.trans hx12
  have hM_le : M ≤ L + 4 := max_le (Nat.le_add_left 4 L)
    (max_le (hph.trans (Nat.le_add_right L 4))
      (max_le (hop.trans (Nat.le_add_right L 4))
        (max_le (ha'.trans (Nat.le_add_right L 4)) (ha.trans (Nat.le_add_right L 4)))))
  have hpre_mem : ∀ z ∈ pre, z.bits.length ≤ M := fun z hz => by
    have haz : z ∈ as := by rw [he]; exact List.mem_append_left suf hz
    have hlen := EncodedList.member_length Nat.bits as z haz
    exact hlen.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨h1, h2, h3, newPart, hacc, hlen_new, hmem_new⟩ :=
    parseInstrStep_foldl_inv pre x M (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      hpre_mem
  have hres1_le : (Automatic.enc (pre.foldl parseInstrStep x).1).length ≤ 6 * M + 2 :=
    enc_triple_le (pre.foldl parseInstrStep x).1 h1 h2 h3
  have hnew_elem_le : ∀ t ∈ newPart, (Automatic.enc t).length ≤ 6 * M + 2 := fun t ht =>
    enc_triple_le t (hmem_new t ht).1 (hmem_new t ht).2.1 (hmem_new t ht).2.2
  have hnew_list_le : (encodeList Automatic.enc newPart).length ≤ newPart.length * (2 * (6 * M + 2) + 1) :=
    EncodedList.length_bound Automatic.enc newPart (6 * M + 2) hnew_elem_le
  have hpre_len_le : pre.length ≤ L := by
    have h1' := EncodedList.length_le Nat.bits pre
    have h2' : (encodeList Nat.bits pre).length ≤ (encodeList Nat.bits as).length := by
      rw [he, EncodedList.append, List.length_append]; exact Nat.le_add_right _ _
    exact h1'.trans (h2'.trans ha)
  have hres2_le : (Automatic.enc (pre.foldl parseInstrStep x).2).length ≤ newPart.length * (2 * (6 * M + 2) + 1) + L := by
    change (encodeList Automatic.enc (pre.foldl parseInstrStep x).2).length ≤ _
    rw [hacc, EncodedList.append, List.length_append]
    exact Nat.add_le_add hnew_list_le hx2_le
  have htot : (Automatic.enc (pre.foldl parseInstrStep x)).length =
      2 * (Automatic.enc (pre.foldl parseInstrStep x).1).length + 1 +
        (Automatic.enc (pre.foldl parseInstrStep x).2).length := by
    change (encodePair Automatic.enc Automatic.enc _).length = _
    simp only [encodePair_length]
  rw [htot]
  exact foldl_enc_nat_alg L M _ _ newPart.length hM_le (hlen_new.trans hpre_len_le) hres1_le hres2_le

lemma poly_foldl_parseInstrStep :
    Automatic.Poly (fun p : List ℕ × ((ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)) =>
      p.1.foldl parseInstrStep p.2) := by
  have hstep : Automatic.Poly (fun p : ((ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ =>
      parseInstrStep p.1 p.2) := poly_parseInstrStep
  rcases hstep with ⟨Ps⟩
  refine ⟨PolyProgram.listFold Ps 0 (Polynomial.C 20 * Polynomial.X ^ 2 + Polynomial.C 100 * Polynomial.X + Polynomial.C 100) ?_⟩
  intro as x pre suf he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  exact parseInstrStep_foldl_enc_bound as pre suf x he

def parseRawInstrs (toks : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (toks.foldl parseInstrStep ((0, 0, 0), [])).2.reverse

@[fun_prop] lemma poly_parseRawInstrs : Automatic.Poly parseRawInstrs := by
  have hfold : Automatic.Poly (fun toks : List ℕ => toks.foldl parseInstrStep ((0, 0, 0), [])) := by
    rcases poly_foldl_parseInstrStep with ⟨Pfold⟩
    have hid : Automatic.Poly (fun toks : List ℕ => toks) := by fun_prop
    have h0 : Automatic.Poly (fun _ : List ℕ => ((0, 0, 0), ([] : List (ℕ × ℕ × ℕ)))) := by fun_prop
    rcases hid with ⟨Pid⟩
    rcases h0 with ⟨P0⟩
    exact ⟨((Pid.fanout P0).comp Pfold).congr _ (fun _ => rfl)⟩
  unfold parseRawInstrs
  fun_prop

def instrTokens {m : ℕ} : Instr m → List ℕ
  | .h i => [0, i.val]
  | .s i => [1, i.val]
  | .t i => [2, i.val]
  | .x i => [3, i.val]
  | .cnot i j _ => [4, i.val, j.val]

lemma encInstr_eq_flatMap {m : ℕ} (g : Instr m) :
    encInstr g = (instrTokens g).flatMap encNat := by
  cases g <;> simp [encInstr, instrTokens, List.append_assoc]

lemma encLayer_eq_flatMap {m : ℕ} (c : List (Instr m)) :
    encLayer c = encNat c.length ++ (c.flatMap instrTokens).flatMap encNat := by
  unfold encLayer encStr
  rw [List.length_map]
  congr 1
  induction c with
  | nil => simp
  | cons g gs ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.flatMap_append,
        encInstr_eq_flatMap g]
      rw [ih]

lemma parseRawInstrs_spec {m : ℕ} (c : List (Instr m)) :
    parseRawInstrs (c.flatMap instrTokens) = c.map toRawInstr := by
  suffices h : ∀ (acc : List (ℕ × ℕ × ℕ)) (rest : List ℕ),
      (c.flatMap instrTokens ++ rest).foldl parseInstrStep ((0, 0, 0), acc) =
        rest.foldl parseInstrStep ((0, 0, 0), (c.map toRawInstr).reverse ++ acc) by
    have h0 := h [] []
    simp only [List.append_nil] at h0
    unfold parseRawInstrs
    rw [h0]
    simp
  intro acc rest
  induction c generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.map_cons, List.reverse_cons]
    cases g with
    | h i => simpa [instrTokens, toRawInstr, parseInstrStep] using ih ((0, i.val, 0) :: acc)
    | s i => simpa [instrTokens, toRawInstr, parseInstrStep] using ih ((1, i.val, 0) :: acc)
    | t i => simpa [instrTokens, toRawInstr, parseInstrStep] using ih ((2, i.val, 0) :: acc)
    | x i => simpa [instrTokens, toRawInstr, parseInstrStep] using ih ((3, i.val, 0) :: acc)
    | cnot i j _ => simpa [instrTokens, toRawInstr, parseInstrStep] using ih ((4, i.val, j.val) :: acc)

end ClassicalParsers

/-! ### Part 2c: Self-Contained `TM2` Composition, Fanout, Pair Transducer, and `Fpr_uniform` -/

section TM2Utils

open OAI.MetricKMedian.Binary

def tmPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + tmPushes q
  | .peek _ _ q => tmPushes q
  | .pop _ _ q => tmPushes q
  | .load _ q => tmPushes q
  | .branch _ q r => max (tmPushes q) (tmPushes r)
  | .goto _ => 0
  | .halt => 0

def tmVolume {K : Type} [Fintype K] {Γ : K → Type} (s : ∀ k, List (Γ k)) : ℕ :=
  ∑ k : K, (s k).length

lemma tmVolume_update {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (k : K) (w : List (Γ k)) :
    tmVolume (Function.update s k w) + (s k).length = tmVolume s + w.length := by
  unfold tmVolume
  have hs := Finset.add_sum_erase Finset.univ (fun j => (Function.update s k w j).length) (Finset.mem_univ k)
  have hs' := Finset.add_sum_erase Finset.univ (fun j => (s j).length) (Finset.mem_univ k)
  have heq : (∑ j ∈ Finset.univ.erase k, (Function.update s k w j).length) =
      ∑ j ∈ Finset.univ.erase k, (s j).length := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← hs, ← hs', heq, Function.update_self]
  omega

lemma stepAux_tmVolume {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) :
    tmVolume (Turing.TM2.stepAux q v s).stk ≤ tmVolume s + tmPushes q := by
  induction q generalizing v s with
  | push k f q ih =>
      have h1 := ih v (Function.update s k (f v :: s k))
      have h2 := tmVolume_update s k (f v :: s k)
      simp only [List.length_cons] at h2
      simp only [Turing.TM2.stepAux, tmPushes]
      omega
  | peek _ _ q ih => exact ih _ _
  | pop k f q ih =>
      have h1 := ih (f v (s k).head?) (Function.update s k (s k).tail)
      have h2 := tmVolume_update s k (s k).tail
      simp only [List.length_tail] at h2
      simp only [Turing.TM2.stepAux, tmPushes]
      omega
  | load _ q ih => exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f v
      · simp only [Turing.TM2.stepAux, h, Bool.cond_false, tmPushes]
        exact (ihr v s).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · simp only [Turing.TM2.stepAux, h, Bool.cond_true, tmPushes]
        exact (ihq v s).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => simp [Turing.TM2.stepAux, tmPushes]
  | halt => simp [Turing.TM2.stepAux, tmPushes]

def tmGrowth (tm : Turing.FinTM2) : ℕ :=
  let _ := tm.ΛFin
  ∑ l : tm.Λ, tmPushes (tm.m l)

lemma finTM2_step_volume (tm : Turing.FinTM2) (a b : tm.Cfg) (h : tm.step a = some b) :
    @tmVolume tm.K tm.kFin tm.Γ b.stk ≤ @tmVolume tm.K tm.kFin tm.Γ a.stk + tmGrowth tm := by
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  rcases a with ⟨la, va, sa⟩
  cases la with
  | none => cases h
  | some l =>
      have hb : b = Turing.TM2.stepAux (tm.m l) va sa := (Option.some.inj h).symm
      rw [hb]
      have h1 := stepAux_tmVolume (tm.m l) va sa
      have h2 : tmPushes (tm.m l) ≤ tmGrowth tm :=
        Finset.single_le_sum (f := fun l' => tmPushes (tm.m l'))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      exact h1.trans (Nat.add_le_add_left h2 _)

lemma finTM2_trace_volume (tm : Turing.FinTM2) {n : ℕ} {a b : tm.Cfg}
    (h : Trace tm.step n a b) :
    @tmVolume tm.K tm.kFin tm.Γ b.stk ≤ @tmVolume tm.K tm.kFin tm.Γ a.stk + n * tmGrowth tm := by
  letI := tm.kFin
  induction h with
  | refl => simp
  | @cons n a b c hab hbc ih =>
      have hs := finTM2_step_volume tm a b hab
      have hlen : tmVolume c.stk ≤ tmVolume b.stk + n * tmGrowth tm := ih
      rw [Nat.add_mul, one_mul]
      omega

lemma tmVolume_initList (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) :
    @tmVolume tm.K tm.kFin tm.Γ (Turing.initList tm s).stk = s.length := by
  letI := tm.kDecidableEq
  letI := tm.kFin
  unfold tmVolume
  have hlen : ∀ k : tm.K, ((Turing.initList tm s).stk k).length = if k = tm.k₀ then s.length else 0 := by
    intro k
    by_cases h : k = tm.k₀
    · subst h; simp [Turing.initList]
    · simp [Turing.initList, h]
  simp_rw [hlen, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma finTM2_output_length (tm : Turing.FinTM2) {s : List (tm.Γ tm.k₀)} {t : List (tm.Γ tm.k₁)}
    {n : ℕ} (h : Trace tm.step n (Turing.initList tm s) (Turing.haltList tm t)) :
    t.length ≤ s.length + n * tmGrowth tm := by
  letI := tm.kFin
  letI := tm.kDecidableEq
  have hv := finTM2_trace_volume tm h
  rw [tmVolume_initList] at hv
  have hle : t.length ≤ @tmVolume tm.K tm.kFin tm.Γ (Turing.haltList tm t).stk := by
    unfold tmVolume
    have ht : ((Turing.haltList tm t).stk tm.k₁).length = t.length := by
      simp [Turing.haltList]
    have hsingle := Finset.single_le_sum (f := fun k : tm.K => ((Turing.haltList tm t).stk k).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ tm.k₁)
    omega
  exact hle.trans hv

lemma poly_le_pow_bound (P : Polynomial ℕ) :
    ∃ c d : ℕ, ∀ m : ℕ, P.eval m ≤ (m + c) ^ d := by
  let S : ℕ := 1 + P.sum (fun _ a => a)
  refine ⟨S, P.natDegree + 1, fun m => ?_⟩
  have hsum : P.eval m ≤ P.sum (fun _ a => a) * (m + 1) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum]
    calc P.sum (fun i a => a * m ^ i)
        ≤ P.sum (fun _ a => a * (m + 1) ^ P.natDegree) := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          have hdeg : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
          exact (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos m) hdeg)
      _ = P.sum (fun _ a => a) * (m + 1) ^ P.natDegree := by
          simp only [Polynomial.sum, ← Finset.sum_mul]
  have h1 : P.sum (fun _ a => a) ≤ m + S := by omega
  have h2 : m + 1 ≤ m + S := by omega
  calc P.eval m ≤ P.sum (fun _ a => a) * (m + 1) ^ P.natDegree := hsum
    _ ≤ (m + S) * (m + S) ^ P.natDegree := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 P.natDegree)
    _ = (m + S) ^ (P.natDegree + 1) := by rw [pow_succ']

namespace TM2CompDef

section
variable {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
variable {f : α → β} {g : β → γ}
variable (M : Turing.TM2ComputableInPolyTime ea eb f)
variable (N : Turing.TM2ComputableInPolyTime eb ec g)

abbrev Key := Bool ⊕ (M.tm.K ⊕ N.tm.K)
abbrev Label := Fin 6 ⊕ (M.tm.Λ ⊕ N.tm.Λ)
abbrev State := M.tm.σ × N.tm.σ × Option Bool

@[reducible] def Γ : Key M N → Type
  | .inl _ => Bool
  | .inr (.inl k) => M.tm.Γ k
  | .inr (.inr k) => N.tm.Γ k

def cStk (io buf : List Bool) (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k)) :
    ∀ k : Key M N, List (Γ M N k)
  | .inl false => io
  | .inl true => buf
  | .inr (.inl k) => ms k
  | .inr (.inr k) => ns k

local instance (priority := high) instDecM : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance (priority := high) instDecN : DecidableEq N.tm.K := N.tm.kDecidableEq

lemma update_cStk_io (io buf w : List Bool) (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k)) :
    Function.update (cStk M N io buf ms ns) (.inl false) w = cStk M N w buf ms ns := by
  funext j; rcases j with (_ | _) | (k | k) <;> simp [Function.update, cStk]

lemma update_cStk_buf (io buf w : List Bool) (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k)) :
    Function.update (cStk M N io buf ms ns) (.inl true) w = cStk M N io w ms ns := by
  funext j; rcases j with (_ | _) | (k | k) <;> simp [Function.update, cStk]

lemma update_cStk_left (io buf : List Bool) (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k))
    (k : M.tm.K) (w : List (M.tm.Γ k)) :
    Function.update (cStk M N io buf ms ns) (.inr (.inl k)) w =
      cStk M N io buf (Function.update ms k w) ns := by
  funext j; rcases j with (_ | _) | (j | j)
  · simp [Function.update, cStk]
  · simp [Function.update, cStk]
  · by_cases h : j = k
    · subst h; simp [Function.update, cStk]
    · simp [Function.update, cStk, h]
  · simp [Function.update, cStk]

lemma update_cStk_right (io buf : List Bool) (ms : ∀ k, List (M.tm.Γ k)) (ns : ∀ k, List (N.tm.Γ k))
    (k : N.tm.K) (w : List (N.tm.Γ k)) :
    Function.update (cStk M N io buf ms ns) (.inr (.inr k)) w =
      cStk M N io buf ms (Function.update ns k w) := by
  funext j; rcases j with (_ | _) | (j | j)
  · simp [Function.update, cStk]
  · simp [Function.update, cStk]
  · simp [Function.update, cStk]
  · by_cases h : j = k
    · subst h; simp [Function.update, cStk]
    · simp [Function.update, cStk, h]

def embedLeft : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ →
    Turing.TM2.Stmt (Γ M N) (Label M N) (State M N)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.1) (embedLeft q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v x => (f v.1 x, v.2)) (embedLeft q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v x => (f v.1 x, v.2)) (embedLeft q)
  | .load f q => .load (fun v => (f v.1, v.2)) (embedLeft q)
  | .branch f q r => .branch (fun v => f v.1) (embedLeft q) (embedLeft r)
  | .goto f => .goto (fun v => .inr (.inl (f v.1)))
  | .halt => .goto (fun _ => .inl 2)

def embedRight : Turing.TM2.Stmt N.tm.Γ N.tm.Λ N.tm.σ →
    Turing.TM2.Stmt (Γ M N) (Label M N) (State M N)
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.1) (embedRight q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v x => (v.1, f v.2.1 x, v.2.2)) (embedRight q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v x => (v.1, f v.2.1 x, v.2.2)) (embedRight q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (embedRight q)
  | .branch f q r => .branch (fun v => f v.2.1) (embedRight q) (embedRight r)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.1)))
  | .halt => .goto (fun _ => .inl 4)

def code : Label M N → Turing.TM2.Stmt (Γ M N) (Label M N) (State M N)
  | .inl 0 => .pop (.inl false) (fun v b => (v.1, v.2.1, b))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inl true) (fun v => v.2.2.getD false)
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => .inl 0))))
        (.goto (fun _ => .inl 1)))
  | .inl 1 => .pop (.inl true) (fun v b => (v.1, v.2.1, b))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr (.inl M.tm.k₀)) (fun v => M.inputAlphabet.invFun (v.2.2.getD false))
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => .inl 1))))
        (.goto (fun _ => .inr (.inl M.tm.main))))
  | .inl 2 => .pop (.inr (.inl M.tm.k₁)) (fun v x => (v.1, v.2.1, x.map M.outputAlphabet.toFun))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inl true) (fun v => v.2.2.getD false)
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => .inl 2))))
        (.goto (fun _ => .inl 3)))
  | .inl 3 => .pop (.inl true) (fun v b => (v.1, v.2.1, b))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr (.inr N.tm.k₀)) (fun v => N.inputAlphabet.invFun (v.2.2.getD false))
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => .inl 3))))
        (.goto (fun _ => .inr (.inr N.tm.main))))
  | .inl 4 => .pop (.inr (.inr N.tm.k₁)) (fun v x => (v.1, v.2.1, x.map N.outputAlphabet.toFun))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inl true) (fun v => v.2.2.getD false)
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => .inl 4))))
        (.goto (fun _ => .inl 5)))
  | .inl 5 => .pop (.inl true) (fun v b => (v.1, v.2.1, b))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inl false) (fun v => v.2.2.getD false)
          (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => .inl 5))))
        .halt)
  | .inr (.inl l) => embedLeft M N (M.tm.m l)
  | .inr (.inr l) => embedRight M N (N.tm.m l)

def tm : Turing.FinTM2 where
  K := Key M N
  kDecidableEq := inferInstance
  kFin := let _ := M.tm.kFin; let _ := N.tm.kFin; inferInstance
  k₀ := .inl false
  k₁ := .inl false
  Γ := Γ M N
  Λ := Label M N
  main := .inl 0
  ΛFin := let _ := M.tm.ΛFin; let _ := N.tm.ΛFin; inferInstance
  σ := State M N
  initialState := (M.tm.initialState, N.tm.initialState, none)
  σFin := let _ := M.tm.σFin; let _ := N.tm.σFin; inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := code M N

def cfgL (a : M.tm.Cfg) : (tm M N).Cfg :=
  ⟨a.l.elim (some (.inl 2)) (fun l => some (.inr (.inl l))), (a.var, N.tm.initialState, none),
    cStk M N [] [] a.stk (fun _ => [])⟩

def cfgR (a : N.tm.Cfg) : (tm M N).Cfg :=
  ⟨a.l.elim (some (.inl 4)) (fun l => some (.inr (.inr l))), (M.tm.initialState, a.var, none),
    cStk M N [] [] (fun _ => []) a.stk⟩

lemma stepAux_embedLeft (q : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (s : ∀ k, List (M.tm.Γ k)) :
    Turing.TM2.stepAux (embedLeft M N q) (v, N.tm.initialState, none) (cStk M N [] [] s (fun _ => [])) =
      cfgL M N (Turing.TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simp only [embedLeft, Turing.TM2.stepAux]
      rw [update_cStk_left]
      exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
      simp only [embedLeft, Turing.TM2.stepAux]
      change Turing.TM2.stepAux (embedLeft M N q) (f v (s k).head?, N.tm.initialState, none)
          (Function.update (cStk M N [] [] s (fun _ => [])) (.inr (.inl k)) (s k).tail) = _
      rw [update_cStk_left]
      exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f v <;> simp only [embedLeft, Turing.TM2.stepAux, h, Bool.cond_false, Bool.cond_true]
      · exact ihr _ _
      · exact ihq _ _
  | goto f => rfl
  | halt => rfl

lemma stepAux_embedRight (q : Turing.TM2.Stmt N.tm.Γ N.tm.Λ N.tm.σ)
    (v : N.tm.σ) (s : ∀ k, List (N.tm.Γ k)) :
    Turing.TM2.stepAux (embedRight M N q) (M.tm.initialState, v, none) (cStk M N [] [] (fun _ => []) s) =
      cfgR M N (Turing.TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simp only [embedRight, Turing.TM2.stepAux]
      rw [update_cStk_right]
      exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
      simp only [embedRight, Turing.TM2.stepAux]
      change Turing.TM2.stepAux (embedRight M N q) (M.tm.initialState, f v (s k).head?, none)
          (Function.update (cStk M N [] [] (fun _ => []) s) (.inr (.inr k)) (s k).tail) = _
      rw [update_cStk_right]
      exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f v <;> simp only [embedRight, Turing.TM2.stepAux, h, Bool.cond_false, Bool.cond_true]
      · exact ihr _ _
      · exact ihq _ _
  | goto f => rfl
  | halt => rfl

lemma traceL {n : ℕ} {a b : M.tm.Cfg} (h : Trace M.tm.step n a b) :
    Trace (tm M N).step n (cfgL M N a) (cfgL M N b) := by
  refine h.map (cfgL M N) fun x y hxy => ?_
  rcases x with ⟨lx, vx, sx⟩
  cases lx with
  | none => cases hxy
  | some l =>
      have hy : y = Turing.TM2.stepAux (M.tm.m l) vx sx := (Option.some.inj hxy).symm
      subst hy
      change (tm M N).step ⟨some (.inr (.inl l)), (vx, N.tm.initialState, none),
          cStk M N [] [] sx (fun _ => [])⟩ = some (cfgL M N _)
      exact congrArg some (stepAux_embedLeft M N (M.tm.m l) vx sx)

lemma traceR {n : ℕ} {a b : N.tm.Cfg} (h : Trace N.tm.step n a b) :
    Trace (tm M N).step n (cfgR M N a) (cfgR M N b) := by
  refine h.map (cfgR M N) fun x y hxy => ?_
  rcases x with ⟨lx, vx, sx⟩
  cases lx with
  | none => cases hxy
  | some l =>
      have hy : y = Turing.TM2.stepAux (N.tm.m l) vx sx := (Option.some.inj hxy).symm
      subst hy
      change (tm M N).step ⟨some (.inr (.inr l)), (M.tm.initialState, vx, none),
          cStk M N [] [] (fun _ => []) sx⟩ = some (cfgR M N _)
      exact congrArg some (stepAux_embedRight M N (N.tm.m l) vx sx)

lemma ph0_run (xs buf : List Bool) :
    Trace (tm M N).step (xs.length + 1)
      ⟨some (.inl 0), (M.tm.initialState, N.tm.initialState, none), cStk M N xs buf (fun _ => []) (fun _ => [])⟩
      ⟨some (.inl 1), (M.tm.initialState, N.tm.initialState, none), cStk M N [] (xs.reverse ++ buf) (fun _ => []) (fun _ => [])⟩ := by
  induction xs generalizing buf with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M N) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_io]; rfl
  | cons b xs ih =>
      have hstep : (tm M N).step
          ⟨some (.inl 0), (M.tm.initialState, N.tm.initialState, none),
            cStk M N (b :: xs) buf (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (.inl 0), (M.tm.initialState, N.tm.initialState, none),
            cStk M N xs (b :: buf) (fun _ => []) (fun _ => [])⟩ := by
        change Turing.TM2.step (code M N) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_io, update_cStk_buf]; rfl
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih (b :: buf))

lemma ph1_run (buf : List Bool) (ys : List (M.tm.Γ M.tm.k₀)) :
    Trace (tm M N).step (buf.length + 1)
      ⟨some (.inl 1), (M.tm.initialState, N.tm.initialState, none),
        cStk M N [] buf (Function.update (fun _ => []) M.tm.k₀ ys) (fun _ => [])⟩
      ⟨some (.inr (.inl M.tm.main)), (M.tm.initialState, N.tm.initialState, none),
        cStk M N [] [] (Function.update (fun _ => []) M.tm.k₀ (buf.reverse.map M.inputAlphabet.invFun ++ ys)) (fun _ => [])⟩ := by
  induction buf generalizing ys with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M N) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_buf]; rfl
  | cons b buf ih =>
      have hstep : (tm M N).step
          ⟨some (.inl 1), (M.tm.initialState, N.tm.initialState, none),
            cStk M N [] (b :: buf) (Function.update (fun _ => []) M.tm.k₀ ys) (fun _ => [])⟩ =
          some ⟨some (.inl 1), (M.tm.initialState, N.tm.initialState, none),
            cStk M N [] buf (Function.update (fun _ => []) M.tm.k₀ (M.inputAlphabet.invFun b :: ys)) (fun _ => [])⟩ := by
        change Turing.TM2.step (code M N) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_buf, update_cStk_left,
          Function.update_idem]; rfl
      rw [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih (M.inputAlphabet.invFun b :: ys))

lemma ph2_run (ms : ∀ k, List (M.tm.Γ k)) (zs buf : List Bool)
    (hms : ms M.tm.k₁ = zs.map M.outputAlphabet.invFun)
    (hempty : ∀ k ≠ M.tm.k₁, ms k = []) :
    Trace (tm M N).step (zs.length + 1)
      ⟨some (.inl 2), (M.tm.initialState, N.tm.initialState, none), cStk M N [] buf ms (fun _ => [])⟩
      ⟨some (.inl 3), (M.tm.initialState, N.tm.initialState, none),
        cStk M N [] (zs.reverse ++ buf) (fun _ => []) (fun _ => [])⟩ := by
  induction zs generalizing ms buf with
  | nil =>
      have hms0 : ms = fun _ => [] := by
        funext k; by_cases hk : k = M.tm.k₁
        · subst hk; simpa using hms
        · exact hempty k hk
      subst hms0
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M N) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_left]; rfl
  | cons b zs ih =>
      simp only [List.map_cons] at hms
      let ms1 := Function.update ms M.tm.k₁ (zs.map M.outputAlphabet.invFun)
      have hms1 : ms1 M.tm.k₁ = zs.map M.outputAlphabet.invFun := by simp [ms1]
      have hempty1 : ∀ k ≠ M.tm.k₁, ms1 k = [] := fun k hk => by
        simp [ms1, Function.update_of_ne hk, hempty k hk]
      have hstep : (tm M N).step
          ⟨some (.inl 2), (M.tm.initialState, N.tm.initialState, none), cStk M N [] buf ms (fun _ => [])⟩ =
          some ⟨some (.inl 2), (M.tm.initialState, N.tm.initialState, none),
            cStk M N [] (b :: buf) ms1 (fun _ => [])⟩ := by
        change Turing.TM2.step (code M N) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, hms, ms1,
          update_cStk_left, update_cStk_buf]; rfl
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih ms1 (b :: buf) hms1 hempty1)

lemma ph3_run (buf : List Bool) (ys : List (N.tm.Γ N.tm.k₀)) :
    Trace (tm M N).step (buf.length + 1)
      ⟨some (.inl 3), (M.tm.initialState, N.tm.initialState, none),
        cStk M N [] buf (fun _ => []) (Function.update (fun _ => []) N.tm.k₀ ys)⟩
      ⟨some (.inr (.inr N.tm.main)), (M.tm.initialState, N.tm.initialState, none),
        cStk M N [] [] (fun _ => []) (Function.update (fun _ => []) N.tm.k₀ (buf.reverse.map N.inputAlphabet.invFun ++ ys))⟩ := by
  induction buf generalizing ys with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M N) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_buf]; rfl
  | cons b buf ih =>
      have hstep : (tm M N).step
          ⟨some (.inl 3), (M.tm.initialState, N.tm.initialState, none),
            cStk M N [] (b :: buf) (fun _ => []) (Function.update (fun _ => []) N.tm.k₀ ys)⟩ =
          some ⟨some (.inl 3), (M.tm.initialState, N.tm.initialState, none),
            cStk M N [] buf (fun _ => []) (Function.update (fun _ => []) N.tm.k₀ (N.inputAlphabet.invFun b :: ys))⟩ := by
        change Turing.TM2.step (code M N) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_buf, update_cStk_right,
          Function.update_idem]; rfl
      rw [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih (N.inputAlphabet.invFun b :: ys))

lemma ph4_run (ns : ∀ k, List (N.tm.Γ k)) (zs buf : List Bool)
    (hns : ns N.tm.k₁ = zs.map N.outputAlphabet.invFun)
    (hempty : ∀ k ≠ N.tm.k₁, ns k = []) :
    Trace (tm M N).step (zs.length + 1)
      ⟨some (.inl 4), (M.tm.initialState, N.tm.initialState, none), cStk M N [] buf (fun _ => []) ns⟩
      ⟨some (.inl 5), (M.tm.initialState, N.tm.initialState, none),
        cStk M N [] (zs.reverse ++ buf) (fun _ => []) (fun _ => [])⟩ := by
  induction zs generalizing ns buf with
  | nil =>
      have hns0 : ns = fun _ => [] := by
        funext k; by_cases hk : k = N.tm.k₁
        · subst hk; simpa using hns
        · exact hempty k hk
      subst hns0
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M N) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_right]; rfl
  | cons b zs ih =>
      simp only [List.map_cons] at hns
      let ns1 := Function.update ns N.tm.k₁ (zs.map N.outputAlphabet.invFun)
      have hns1 : ns1 N.tm.k₁ = zs.map N.outputAlphabet.invFun := by simp [ns1]
      have hempty1 : ∀ k ≠ N.tm.k₁, ns1 k = [] := fun k hk => by
        simp [ns1, Function.update_of_ne hk, hempty k hk]
      have hstep : (tm M N).step
          ⟨some (.inl 4), (M.tm.initialState, N.tm.initialState, none), cStk M N [] buf (fun _ => []) ns⟩ =
          some ⟨some (.inl 4), (M.tm.initialState, N.tm.initialState, none),
            cStk M N [] (b :: buf) (fun _ => []) ns1⟩ := by
        change Turing.TM2.step (code M N) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, hns, ns1,
          update_cStk_right, update_cStk_buf]; rfl
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih ns1 (b :: buf) hns1 hempty1)

lemma ph5_run (buf io : List Bool) :
    Trace (tm M N).step (buf.length + 1)
      ⟨some (.inl 5), (M.tm.initialState, N.tm.initialState, none), cStk M N io buf (fun _ => []) (fun _ => [])⟩
      ⟨none, (M.tm.initialState, N.tm.initialState, none), cStk M N (buf.reverse ++ io) [] (fun _ => []) (fun _ => [])⟩ := by
  induction buf generalizing io with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M N) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_buf]; rfl
  | cons b buf ih =>
      have hstep : (tm M N).step
          ⟨some (.inl 5), (M.tm.initialState, N.tm.initialState, none), cStk M N io (b :: buf) (fun _ => []) (fun _ => [])⟩ =
          some ⟨some (.inl 5), (M.tm.initialState, N.tm.initialState, none), cStk M N (b :: io) buf (fun _ => []) (fun _ => [])⟩ := by
        change Turing.TM2.step (code M N) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, cStk, update_cStk_buf, update_cStk_io]; rfl
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih (b :: io))

end

end TM2CompDef

lemma tm2_comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (M : Turing.TM2ComputableInPolyTime ea eb f)
    (N : Turing.TM2ComputableInPolyTime eb ec g) :
    Nonempty (Turing.TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  letI : DecidableEq N.tm.K := N.tm.kDecidableEq
  let midBound : Polynomial ℕ := Polynomial.X + M.time * Polynomial.C (tmGrowth M.tm)
  let outBound : Polynomial ℕ := midBound + N.time.comp midBound * Polynomial.C (tmGrowth N.tm)
  let totalTime : Polynomial ℕ :=
    2 * Polynomial.X + 2 + M.time + (2 * midBound + 2) + N.time.comp midBound + (2 * outBound + 2)
  refine ⟨{
    tm := TM2CompDef.tm M N
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun a => by
      let xs := ea a
      let mid := eb (f a)
      let out := ec (g (f a))
      have hm := M.outputsFun a
      have hn := N.outputsFun (f a)
      have htrM : Trace M.tm.step hm.steps
          (Turing.initList M.tm (xs.map M.inputAlphabet.invFun))
          (Turing.haltList M.tm (mid.map M.outputAlphabet.invFun)) :=
        Trace.of_iterate hm.evals_in_steps
      have htrN : Trace N.tm.step hn.steps
          (Turing.initList N.tm (mid.map N.inputAlphabet.invFun))
          (Turing.haltList N.tm (out.map N.outputAlphabet.invFun)) :=
        Trace.of_iterate hn.evals_in_steps
      have hmid_len : mid.length ≤ xs.length + hm.steps * tmGrowth M.tm := by
        simpa [xs, mid] using finTM2_output_length M.tm htrM
      have hout_len : out.length ≤ mid.length + hn.steps * tmGrowth N.tm := by
        simpa [mid, out] using finTM2_output_length N.tm htrN
      have hmid_le : mid.length ≤ midBound.eval xs.length := by
        simp only [midBound, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        exact hmid_len.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm.steps_le_m) _)
      have hn_le : N.time.eval mid.length ≤ N.time.eval (midBound.eval xs.length) :=
        polynomial_eval_mono N.time hmid_le
      have hout_le : out.length ≤ outBound.eval xs.length := by
        simp only [outBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C]
        exact hout_len.trans (Nat.add_le_add hmid_le (Nat.mul_le_mul (hn.steps_le_m.trans hn_le) le_rfl))
      have h0 := TM2CompDef.ph0_run M N xs []
      simp only [List.append_nil] at h0
      have h1 := TM2CompDef.ph1_run M N xs.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h1
      have hupdM0 : Function.update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀ [] =
          fun _ => [] := by
        funext k; by_cases hk : k = M.tm.k₀
        · subst hk; simp [Function.update]
        · simp [Function.update, hk]
      rw [hupdM0] at h1
      have hinitM :
          (⟨some (.inr (.inl M.tm.main)), (M.tm.initialState, N.tm.initialState, none),
            TM2CompDef.cStk M N [] [] (Function.update (fun _ => []) M.tm.k₀ (xs.map M.inputAlphabet.invFun))
              (fun _ => [])⟩ : (TM2CompDef.tm M N).Cfg) =
          TM2CompDef.cfgL M N (Turing.initList M.tm (xs.map M.inputAlphabet.invFun)) := by
        simp only [TM2CompDef.cfgL, Turing.initList, Option.elim_some]
        congr 1; funext j; rcases j with (_ | _) | (k | k)
        · simp [TM2CompDef.cStk]
        · simp [TM2CompDef.cStk]
        · by_cases hk : k = M.tm.k₀
          · subst hk; simp [TM2CompDef.cStk, Function.update]
          · simp [TM2CompDef.cStk, Function.update, hk]
        · simp [TM2CompDef.cStk]
      rw [hinitM] at h1
      have hM := TM2CompDef.traceL M N htrM
      have hhaltM :
          TM2CompDef.cfgL M N (Turing.haltList M.tm (mid.map M.outputAlphabet.invFun)) =
          ⟨some (.inl 2), (M.tm.initialState, N.tm.initialState, none),
            TM2CompDef.cStk M N [] [] (Turing.haltList M.tm (mid.map M.outputAlphabet.invFun)).stk
              (fun _ => [])⟩ := rfl
      rw [hhaltM] at hM
      have h2 := TM2CompDef.ph2_run M N (Turing.haltList M.tm (mid.map M.outputAlphabet.invFun)).stk mid []
        (by simp [Turing.haltList])
        (fun k hk => by simp [Turing.haltList, hk])
      simp only [List.append_nil] at h2
      have h3 := TM2CompDef.ph3_run M N mid.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
      have hupdN0 : Function.update (fun k : N.tm.K => ([] : List (N.tm.Γ k))) N.tm.k₀ [] =
          fun _ => [] := by
        funext k; by_cases hk : k = N.tm.k₀
        · subst hk; simp [Function.update]
        · simp [Function.update, hk]
      rw [hupdN0] at h3
      have hinitN :
          (⟨some (.inr (.inr N.tm.main)), (M.tm.initialState, N.tm.initialState, none),
            TM2CompDef.cStk M N [] [] (fun _ => [])
              (Function.update (fun _ => []) N.tm.k₀ (mid.map N.inputAlphabet.invFun))⟩ :
            (TM2CompDef.tm M N).Cfg) =
          TM2CompDef.cfgR M N (Turing.initList N.tm (mid.map N.inputAlphabet.invFun)) := by
        simp only [TM2CompDef.cfgR, Turing.initList, Option.elim_some]
        congr 1; funext j; rcases j with (_ | _) | (k | k)
        · simp [TM2CompDef.cStk]
        · simp [TM2CompDef.cStk]
        · simp [TM2CompDef.cStk]
        · by_cases hk : k = N.tm.k₀
          · subst hk; simp [TM2CompDef.cStk, Function.update]
          · simp [TM2CompDef.cStk, Function.update, hk]
      rw [hinitN] at h3
      have hN := TM2CompDef.traceR M N htrN
      have hhaltN :
          TM2CompDef.cfgR M N (Turing.haltList N.tm (out.map N.outputAlphabet.invFun)) =
          ⟨some (.inl 4), (M.tm.initialState, N.tm.initialState, none),
            TM2CompDef.cStk M N [] [] (fun _ => [])
              (Turing.haltList N.tm (out.map N.outputAlphabet.invFun)).stk⟩ := rfl
      rw [hhaltN] at hN
      have h4 := TM2CompDef.ph4_run M N (Turing.haltList N.tm (out.map N.outputAlphabet.invFun)).stk out []
        (by simp [Turing.haltList])
        (fun k hk => by simp [Turing.haltList, hk])
      simp only [List.append_nil] at h4
      have h5 := TM2CompDef.ph5_run M N out.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h5
      have hfull := ((((((h0.trans h1).trans hM).trans h2).trans h3).trans hN).trans h4).trans h5
      have hinit_eq :
          (⟨some (.inl 0), (M.tm.initialState, N.tm.initialState, none),
            TM2CompDef.cStk M N xs [] (fun _ => []) (fun _ => [])⟩ : (TM2CompDef.tm M N).Cfg) =
          Turing.initList (TM2CompDef.tm M N) (xs.map (Equiv.refl Bool).invFun) := by
        simp only [Turing.initList]
        congr 1; funext j; rcases j with (_ | _) | (k | k)
        · simp [TM2CompDef.cStk, TM2CompDef.tm]; rfl
        · simp [TM2CompDef.cStk, TM2CompDef.tm]
        · simp [TM2CompDef.cStk, TM2CompDef.tm]
        · simp [TM2CompDef.cStk, TM2CompDef.tm]
      have hhalt_eq :
          (⟨none, (M.tm.initialState, N.tm.initialState, none),
            TM2CompDef.cStk M N out [] (fun _ => []) (fun _ => [])⟩ : (TM2CompDef.tm M N).Cfg) =
          Turing.haltList (TM2CompDef.tm M N) (out.map (Equiv.refl Bool).invFun) := by
        simp only [Turing.haltList]
        congr 1; funext j; rcases j with (_ | _) | (k | k)
        · simp [TM2CompDef.cStk, TM2CompDef.tm]; rfl
        · simp [TM2CompDef.cStk, TM2CompDef.tm]
        · simp [TM2CompDef.cStk, TM2CompDef.tm]
        · simp [TM2CompDef.cStk, TM2CompDef.tm]
      rw [hinit_eq, hhalt_eq] at hfull
      refine ⟨⟨_, hfull.iterate_eq⟩, ?_⟩
      simp only [totalTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_comp]
      have hm_le := hm.steps_le_m
      have hn_le' := hn.steps_le_m.trans hn_le
      dsimp only [xs, mid, out] at *
      omega
  }⟩

namespace TM2FanoutDef

section
variable {f : Str → Str} (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) f)

abbrev Key := Fin 3 ⊕ M.tm.K
abbrev Label := Fin 5 ⊕ M.tm.Λ
abbrev State := M.tm.σ × Option Bool

@[reducible] def Γ : Key M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k

def fStk (io copy buf : List Bool) (ms : ∀ k, List (M.tm.Γ k)) : ∀ k : Key M, List (Γ M k)
  | .inl 0 => io
  | .inl 1 => copy
  | .inl 2 => buf
  | .inr k => ms k

local instance (priority := high) instDecM : DecidableEq M.tm.K := M.tm.kDecidableEq

lemma update_fStk0 (io copy buf w : List Bool) (ms : ∀ k, List (M.tm.Γ k)) :
    Function.update (fStk M io copy buf ms) (.inl 0) w = fStk M w copy buf ms := by
  funext j; rcases j with i | k
  · fin_cases i <;> simp [Function.update, fStk]
  · simp [Function.update, fStk]

lemma update_fStk1 (io copy buf w : List Bool) (ms : ∀ k, List (M.tm.Γ k)) :
    Function.update (fStk M io copy buf ms) (.inl 1) w = fStk M io w buf ms := by
  funext j; rcases j with i | k
  · fin_cases i <;> simp [Function.update, fStk]
  · simp [Function.update, fStk]

lemma update_fStk2 (io copy buf w : List Bool) (ms : ∀ k, List (M.tm.Γ k)) :
    Function.update (fStk M io copy buf ms) (.inl 2) w = fStk M io copy w ms := by
  funext j; rcases j with i | k
  · fin_cases i <;> simp [Function.update, fStk]
  · simp [Function.update, fStk]

lemma update_fStkM (io copy buf : List Bool) (ms : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (w : List (M.tm.Γ k)) :
    Function.update (fStk M io copy buf ms) (.inr k) w = fStk M io copy buf (Function.update ms k w) := by
  funext j; rcases j with i | j
  · fin_cases i <;> simp [Function.update, fStk]
  · by_cases h : j = k
    · subst h; simp [Function.update, fStk]
    · simp [Function.update, fStk, h]

def embedM : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ →
    Turing.TM2.Stmt (Γ M) (Label M) (State M)
  | .push k f q => .push (.inr k) (fun v => f v.1) (embedM q)
  | .peek k f q => .peek (.inr k) (fun v x => (f v.1 x, v.2)) (embedM q)
  | .pop k f q => .pop (.inr k) (fun v x => (f v.1 x, v.2)) (embedM q)
  | .load f q => .load (fun v => (f v.1, v.2)) (embedM q)
  | .branch f q r => .branch (fun v => f v.1) (embedM q) (embedM r)
  | .goto f => .goto (fun v => .inr (f v.1))
  | .halt => .goto (fun _ => .inl 2)

def code : Label M → Turing.TM2.Stmt (Γ M) (Label M) (State M)
  | .inl 0 => .pop (.inl 0) (fun v b => (v.1, b))
      (.branch (fun v => v.2.isSome)
        (.push (.inl 2) (fun v => v.2.getD false)
          (.push (.inl 1) (fun v => v.2.getD false)
            (.load (fun v => (v.1, none)) (.goto (fun _ => .inl 0)))))
        (.goto (fun _ => .inl 1)))
  | .inl 1 => .pop (.inl 2) (fun v b => (v.1, b))
      (.branch (fun v => v.2.isSome)
        (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun (v.2.getD false))
          (.load (fun v => (v.1, none)) (.goto (fun _ => .inl 1))))
        (.goto (fun _ => .inr M.tm.main)))
  | .inl 2 => .pop (.inr M.tm.k₁) (fun v x => (v.1, x.map M.outputAlphabet.toFun))
      (.branch (fun v => v.2.isSome)
        (.push (.inl 2) (fun v => v.2.getD false)
          (.load (fun v => (v.1, none)) (.goto (fun _ => .inl 2))))
        (.goto (fun _ => .inl 3)))
  | .inl 3 => .pop (.inl 2) (fun v b => (v.1, b))
      (.branch (fun v => v.2.isSome)
        (.push (.inl 0) (fun v => v.2.getD false)
          (.load (fun v => (v.1, none)) (.goto (fun _ => .inl 3))))
        (.push (.inl 0) (fun _ => false) (.goto (fun _ => .inl 4))))
  | .inl 4 => .pop (.inl 1) (fun v b => (v.1, b))
      (.branch (fun v => v.2.isSome)
        (.push (.inl 0) (fun v => v.2.getD false)
          (.push (.inl 0) (fun _ => true)
            (.load (fun v => (v.1, none)) (.goto (fun _ => .inl 4)))))
        .halt)
  | .inr l => embedM M (M.tm.m l)

def tm : Turing.FinTM2 where
  K := Key M
  kDecidableEq := inferInstance
  kFin := let _ := M.tm.kFin; inferInstance
  k₀ := .inl 0
  k₁ := .inl 0
  Γ := Γ M
  Λ := Label M
  main := .inl 0
  ΛFin := let _ := M.tm.ΛFin; inferInstance
  σ := State M
  initialState := (M.tm.initialState, none)
  σFin := let _ := M.tm.σFin; inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := code M

def cfgM (copy : List Bool) (a : M.tm.Cfg) : (tm M).Cfg :=
  ⟨a.l.elim (some (.inl 2)) (fun l => some (.inr l)), (a.var, none), fStk M [] copy [] a.stk⟩

lemma stepAux_embedM (copy : List Bool) (q : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (s : ∀ k, List (M.tm.Γ k)) :
    Turing.TM2.stepAux (embedM M q) (v, none) (fStk M [] copy [] s) =
      cfgM M copy (Turing.TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simp only [embedM, Turing.TM2.stepAux]
      rw [update_fStkM]
      exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
      simp only [embedM, Turing.TM2.stepAux]
      change Turing.TM2.stepAux (embedM M q) (f v (s k).head?, none)
          (Function.update (fStk M [] copy [] s) (.inr k) (s k).tail) = _
      rw [update_fStkM]
      exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f v <;> simp only [embedM, Turing.TM2.stepAux, h, Bool.cond_false, Bool.cond_true]
      · exact ihr _ _
      · exact ihq _ _
  | goto f => rfl
  | halt => rfl

lemma traceM (copy : List Bool) {n : ℕ} {a b : M.tm.Cfg} (h : Trace M.tm.step n a b) :
    Trace (tm M).step n (cfgM M copy a) (cfgM M copy b) := by
  refine h.map (cfgM M copy) fun x y hxy => ?_
  rcases x with ⟨lx, vx, sx⟩
  cases lx with
  | none => cases hxy
  | some l =>
      have hy : y = Turing.TM2.stepAux (M.tm.m l) vx sx := (Option.some.inj hxy).symm
      subst hy
      change (tm M).step ⟨some (.inr l), (vx, none), fStk M [] copy [] sx⟩ = some (cfgM M copy _)
      exact congrArg some (stepAux_embedM M copy (M.tm.m l) vx sx)

lemma ph0_run (xs copy buf : List Bool) :
    Trace (tm M).step (xs.length + 1)
      ⟨some (.inl 0), (M.tm.initialState, none), fStk M xs copy buf (fun _ => [])⟩
      ⟨some (.inl 1), (M.tm.initialState, none), fStk M [] (xs.reverse ++ copy) (xs.reverse ++ buf) (fun _ => [])⟩ := by
  induction xs generalizing copy buf with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, update_fStk0]; rfl
  | cons b xs ih =>
      have hstep : (tm M).step
          ⟨some (.inl 0), (M.tm.initialState, none), fStk M (b :: xs) copy buf (fun _ => [])⟩ =
          some ⟨some (.inl 0), (M.tm.initialState, none), fStk M xs (b :: copy) (b :: buf) (fun _ => [])⟩ := by
        change Turing.TM2.step (code M) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, update_fStk0, update_fStk1, update_fStk2]; rfl
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih (b :: copy) (b :: buf))

lemma ph1_run (copy buf : List Bool) (ys : List (M.tm.Γ M.tm.k₀)) :
    Trace (tm M).step (buf.length + 1)
      ⟨some (.inl 1), (M.tm.initialState, none), fStk M [] copy buf (Function.update (fun _ => []) M.tm.k₀ ys)⟩
      ⟨some (.inr M.tm.main), (M.tm.initialState, none),
        fStk M [] copy [] (Function.update (fun _ => []) M.tm.k₀ (buf.reverse.map M.inputAlphabet.invFun ++ ys))⟩ := by
  induction buf generalizing ys with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, update_fStk2]; rfl
  | cons b buf ih =>
      have hstep : (tm M).step
          ⟨some (.inl 1), (M.tm.initialState, none), fStk M [] copy (b :: buf) (Function.update (fun _ => []) M.tm.k₀ ys)⟩ =
          some ⟨some (.inl 1), (M.tm.initialState, none),
            fStk M [] copy buf (Function.update (fun _ => []) M.tm.k₀ (M.inputAlphabet.invFun b :: ys))⟩ := by
        change Turing.TM2.step (code M) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, update_fStk2, update_fStkM, Function.update_idem]; rfl
      rw [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih (M.inputAlphabet.invFun b :: ys))

lemma ph2_run (copy : List Bool) (ms : ∀ k, List (M.tm.Γ k)) (zs buf : List Bool)
    (hms : ms M.tm.k₁ = zs.map M.outputAlphabet.invFun) (hempty : ∀ k ≠ M.tm.k₁, ms k = []) :
    Trace (tm M).step (zs.length + 1)
      ⟨some (.inl 2), (M.tm.initialState, none), fStk M [] copy buf ms⟩
      ⟨some (.inl 3), (M.tm.initialState, none), fStk M [] copy (zs.reverse ++ buf) (fun _ => [])⟩ := by
  induction zs generalizing ms buf with
  | nil =>
      have hms0 : ms = fun _ => [] := by
        funext k; by_cases hk : k = M.tm.k₁
        · subst hk; simpa using hms
        · exact hempty k hk
      subst hms0
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, update_fStkM]; rfl
  | cons b zs ih =>
      simp only [List.map_cons] at hms
      let ms1 := Function.update ms M.tm.k₁ (zs.map M.outputAlphabet.invFun)
      have hms1 : ms1 M.tm.k₁ = zs.map M.outputAlphabet.invFun := by simp [ms1]
      have hempty1 : ∀ k ≠ M.tm.k₁, ms1 k = [] := fun k hk => by
        simp [ms1, Function.update_of_ne hk, hempty k hk]
      have hstep : (tm M).step
          ⟨some (.inl 2), (M.tm.initialState, none), fStk M [] copy buf ms⟩ =
          some ⟨some (.inl 2), (M.tm.initialState, none), fStk M [] copy (b :: buf) ms1⟩ := by
        change Turing.TM2.step (code M) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, hms, ms1, update_fStkM, update_fStk2]; rfl
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih ms1 (b :: buf) hms1 hempty1)

lemma ph3_run (copy buf io : List Bool) :
    Trace (tm M).step (buf.length + 1)
      ⟨some (.inl 3), (M.tm.initialState, none), fStk M io copy buf (fun _ => [])⟩
      ⟨some (.inl 4), (M.tm.initialState, none), fStk M (false :: (buf.reverse ++ io)) copy [] (fun _ => [])⟩ := by
  induction buf generalizing io with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, update_fStk2, update_fStk0]; rfl
  | cons b buf ih =>
      have hstep : (tm M).step
          ⟨some (.inl 3), (M.tm.initialState, none), fStk M io copy (b :: buf) (fun _ => [])⟩ =
          some ⟨some (.inl 3), (M.tm.initialState, none), fStk M (b :: io) copy buf (fun _ => [])⟩ := by
        change Turing.TM2.step (code M) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, update_fStk2, update_fStk0]; rfl
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih (b :: io))

lemma qInner_eq_quote (xs : List Bool) :
    xs.flatMap (fun b => [true, b]) ++ [false] = quote xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, quote, ih]

lemma ph4_run (xs io : List Bool) :
    Trace (tm M).step (xs.length + 1)
      ⟨some (.inl 4), (M.tm.initialState, none), fStk M (false :: io) xs.reverse [] (fun _ => [])⟩
      ⟨none, (M.tm.initialState, none), fStk M (quote xs ++ io) [] [] (fun _ => [])⟩ := by
  suffices h : ∀ (rev suf : List Bool),
      Trace (tm M).step (rev.length + 1)
        ⟨some (.inl 4), (M.tm.initialState, none),
          fStk M (suf.flatMap (fun b => [true, b]) ++ false :: io) rev [] (fun _ => [])⟩
        ⟨none, (M.tm.initialState, none),
          fStk M ((rev.reverse ++ suf).flatMap (fun b => [true, b]) ++ false :: io) [] [] (fun _ => [])⟩ by
    have h0 := h xs.reverse []
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.flatMap_nil,
      List.nil_append] at h0
    have hq : xs.flatMap (fun b => [true, b]) ++ false :: io = quote xs ++ io := by
      rw [← qInner_eq_quote xs, List.append_assoc]; rfl
    rwa [hq] at h0
  intro rev
  induction rev with
  | nil =>
      intro suf
      refine Trace.cons ?_ (Trace.refl _)
      change Turing.TM2.step (code M) _ = some _
      simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, update_fStk1]; rfl
  | cons b rev ih =>
      intro suf
      have hstep : (tm M).step
          ⟨some (.inl 4), (M.tm.initialState, none),
            fStk M (suf.flatMap (fun x => [true, x]) ++ false :: io) (b :: rev) [] (fun _ => [])⟩ =
          some ⟨some (.inl 4), (M.tm.initialState, none),
            fStk M ((b :: suf).flatMap (fun x => [true, x]) ++ false :: io) rev [] (fun _ => [])⟩ := by
        change Turing.TM2.step (code M) _ = some _
        simp [Turing.TM2.step, code, Turing.TM2.stepAux, fStk, update_fStk1, update_fStk0]; rfl
      rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Trace.cons hstep (ih (b :: suf))

end

end TM2FanoutDef

lemma tm2_fanout_id {f : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) f) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : Str → Str) (encodePair id id) (fun x => (x, f x))) := by
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  let outBound : Polynomial ℕ := Polynomial.X + M.time * Polynomial.C (tmGrowth M.tm)
  let totalTime : Polynomial ℕ := 3 * Polynomial.X + 5 + M.time + 2 * outBound
  refine ⟨{
    tm := TM2FanoutDef.tm M
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun xs => by
      have hm := M.outputsFun xs
      have htrM : Trace M.tm.step hm.steps
          (Turing.initList M.tm (xs.map M.inputAlphabet.invFun))
          (Turing.haltList M.tm ((f xs).map M.outputAlphabet.invFun)) :=
        Trace.of_iterate hm.evals_in_steps
      have hflen_steps : (f xs).length ≤ xs.length + hm.steps * tmGrowth M.tm := by
        simpa using finTM2_output_length M.tm htrM
      have hflen : (f xs).length ≤ xs.length + M.time.eval xs.length * tmGrowth M.tm :=
        hflen_steps.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm.steps_le_m) _)
      have h0 := TM2FanoutDef.ph0_run M xs [] []
      simp only [List.append_nil] at h0
      have h1 := TM2FanoutDef.ph1_run M xs.reverse xs.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h1
      have hupd0 : Function.update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀ [] =
          fun _ => [] := by
        funext k; by_cases hk : k = M.tm.k₀
        · subst hk; simp [Function.update]
        · simp [Function.update, hk]
      rw [hupd0] at h1
      have hinitM :
          (⟨some (.inr M.tm.main), (M.tm.initialState, none),
            TM2FanoutDef.fStk M [] xs.reverse [] (Function.update (fun _ => []) M.tm.k₀ (xs.map M.inputAlphabet.invFun))⟩ :
            (TM2FanoutDef.tm M).Cfg) =
          TM2FanoutDef.cfgM M xs.reverse (Turing.initList M.tm (xs.map M.inputAlphabet.invFun)) := by
        simp only [TM2FanoutDef.cfgM, Turing.initList, Option.elim_some]
        congr 1; funext j; rcases j with i | k
        · fin_cases i
          · simp [TM2FanoutDef.fStk]
          · simp [TM2FanoutDef.fStk]
          · simp [TM2FanoutDef.fStk]
        · by_cases hk : k = M.tm.k₀
          · subst hk; simp [TM2FanoutDef.fStk, Function.update]
          · simp [TM2FanoutDef.fStk, Function.update, hk]
      rw [hinitM] at h1
      have hM := TM2FanoutDef.traceM M xs.reverse htrM
      have hhaltM :
          TM2FanoutDef.cfgM M xs.reverse (Turing.haltList M.tm ((f xs).map M.outputAlphabet.invFun)) =
          ⟨some (.inl 2), (M.tm.initialState, none),
            TM2FanoutDef.fStk M [] xs.reverse [] (Turing.haltList M.tm ((f xs).map M.outputAlphabet.invFun)).stk⟩ := rfl
      rw [hhaltM] at hM
      have h2 := TM2FanoutDef.ph2_run M xs.reverse
        (Turing.haltList M.tm ((f xs).map M.outputAlphabet.invFun)).stk (f xs) []
        (by simp [Turing.haltList]) (fun k hk => by simp [Turing.haltList, hk])
      simp only [List.append_nil] at h2
      have h3 := TM2FanoutDef.ph3_run M xs.reverse (f xs).reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
      have h4 := TM2FanoutDef.ph4_run M xs (f xs)
      have hfull := (((h0.trans h1).trans hM).trans h2).trans (h3.trans h4)
      have hinit_eq :
          (⟨some (.inl 0), (M.tm.initialState, none),
            TM2FanoutDef.fStk M xs [] [] (fun _ => [])⟩ : (TM2FanoutDef.tm M).Cfg) =
          Turing.initList (TM2FanoutDef.tm M) (xs.map (Equiv.refl Bool).invFun) := by
        simp only [Turing.initList]
        congr 1; funext j; rcases j with i | k
        · fin_cases i
          · simp [TM2FanoutDef.fStk, TM2FanoutDef.tm]; rfl
          · simp [TM2FanoutDef.fStk, TM2FanoutDef.tm]
          · simp [TM2FanoutDef.fStk, TM2FanoutDef.tm]
        · simp [TM2FanoutDef.fStk, TM2FanoutDef.tm]
      have hhalt_eq :
          (⟨none, (M.tm.initialState, none),
            TM2FanoutDef.fStk M (quote xs ++ f xs) [] [] (fun _ => [])⟩ : (TM2FanoutDef.tm M).Cfg) =
          Turing.haltList (TM2FanoutDef.tm M) ((encodePair id id (xs, f xs)).map (Equiv.refl Bool).invFun) := by
        simp only [Turing.haltList, encodePair, id_eq]
        congr 1; funext j; rcases j with i | k
        · fin_cases i
          · simp [TM2FanoutDef.fStk, TM2FanoutDef.tm]; rfl
          · simp [TM2FanoutDef.fStk, TM2FanoutDef.tm]
          · simp [TM2FanoutDef.fStk, TM2FanoutDef.tm]
        · simp [TM2FanoutDef.fStk, TM2FanoutDef.tm]
      rw [hinit_eq, hhalt_eq] at hfull
      refine ⟨⟨_, hfull.iterate_eq⟩, ?_⟩
      simp only [totalTime, outBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_C]
      have hm_le := hm.steps_le_m
      dsimp only [id_eq] at *
      omega
  }⟩

inductive PackPairQ | expectTag | expectBit | tail deriving DecidableEq
instance : Fintype PackPairQ := ⟨{.expectTag, .expectBit, .tail}, fun q => by cases q <;> simp⟩

def packPairT : Transducer where
  Q := PackPairQ
  initial := .expectTag
  next q b := match q with
    | .expectTag => if b then (.expectBit, []) else (.tail, [false])
    | .expectBit => (.expectTag, [true, true, true, b, true, false])
    | .tail => (.tail, [true, b, false])
  finish _ := []

lemma packPairT_tail (ys : List Bool) :
    packPairT.run .tail ys = encodeList encodeBool ys := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
      simpa only [Transducer.run, packPairT, encodeList, encodeBool, quote,
        List.append_assoc, List.nil_append] using congrArg (fun l => [true, b, false] ++ l) ih

lemma packPairT_run (xs ys : List Bool) :
    packPairT.run .expectTag (encodePair id id (xs, ys)) =
      encodePair (encodeList encodeBool) (encodeList encodeBool) (xs, ys) := by
  induction xs with
  | nil =>
      simp only [encodePair, id_eq, quote, List.cons_append, List.nil_append, Transducer.run, packPairT,
        Bool.false_eq_true, ↓reduceIte, encodeList]
      exact congrArg (false :: ·) (packPairT_tail ys)
  | cons b xs ih =>
      simp only [encodePair, id_eq, quote, List.cons_append, List.nil_append, Transducer.run, packPairT,
        ↓reduceIte, encodeList, encodeBool] at ih ⊢
      simpa only [quote, List.cons_append, List.append_assoc, List.nil_append] using
        congrArg (fun l => true :: true :: true :: b :: true :: false :: l) ih

noncomputable def packPairProgram :
    PolyProgram (encodePair id id) Automatic.enc (id : Str × Str → Str × Str) :=
  packPairT.program.recode (encodePair id id) (fun _ => rfl) (fun p => packPairT_run p.1 p.2)

lemma polyTime_comp {f g : Str → Str} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (g ∘ f) := by
  rcases hf with ⟨M⟩
  rcases hg with ⟨N⟩
  exact tm2_comp M N

lemma polyTime_pair_with_input {f : Str → Str} {g : Str × Str → Str}
    (hf : PolyTimeComputable f) (hg : Automatic.Poly g) :
    PolyTimeComputable (fun x => g (x, f x)) := by
  rcases hf with ⟨M⟩
  rcases tm2_fanout_id M with ⟨Mf⟩
  rcases hg with ⟨Pg⟩
  let Ppost : PolyProgram (encodePair id id) id g :=
    (packPairProgram.comp Pg).comp BooleanLists.unpackProgram
  rcases tm2_comp Mf Ppost.stock with ⟨Mc⟩
  exact ⟨{
    tm := Mc.tm
    inputAlphabet := Mc.inputAlphabet
    outputAlphabet := Mc.outputAlphabet
    time := Mc.time
    outputsFun := fun x => Mc.outputsFun x
  }⟩

end TM2Utils


section Fq2PairPart

open OAI.MetricKMedian.Binary
open LocalHamiltonian (encBin)

def tagPairCode (D : FieldData) (ab : D.Fq × D.Fq) :
    Qubits ((D.r + 1) * D.labW + (D.r + 1) * D.labW) :=
  appendCode (fun a => D.tagCode (.inl a)) (fun b => D.tagCode (.inl b)) ab

lemma H_tagPair :
    UniformlyImplementsOn (fun _ => True) tagPairCode tagPairCode (fun D => phiFplusPair D) := by
  have hwidth : ∃ fw, PolyTimeComputable fw ∧
      ∀ D : FieldData, True → fw D.encData = encNat ((D.r + 1) * D.labW) := by
    obtain ⟨fw, hfw_poly, hfw_spec⟩ := GL2QFT.Circuits.fieldWidths_poly.2.1
    exact ⟨fw, hfw_poly, fun D _ => hfw_spec D⟩
  have hframe := GL2QFT.Circuits.uniformlyImplementsOn_frame
    (ca := fun D a => D.tagCode (.inl a))
    GL2QFT.Circuits.lemma_6_8_Fplus
    (fun D _ => tagCode_inl_injective D)
    hwidth
  have hframeR := GL2QFT.Circuits.uniformlyImplementsOn_frame_right
    (cb := fun D b => D.tagCode (.inl b))
    GL2QFT.Circuits.lemma_6_8_Fplus
    (fun D _ => tagCode_inl_injective D)
    hwidth hwidth
  exact GL2QFT.Circuits.uniformlyImplementsOn_seq hframeR hframe fun D _ ψ =>
    norm_mulVec_le_of_iso (frameMatRight (phiFplus D))
      (frameMatRight_conjTranspose_mul_self (phiFplus_unitary D)) ψ

def fq2ToTagNat (r W i : ℕ) : ℕ :=
  if i < r * W then W + i
  else if i < 2 * r * W then 2 * W + i
  else if i < (2 * r + 1) * W then i - 2 * r * W
  else if i < 2 * (r + 1) * W then i - r * W
  else i

def tagToFq2Nat (r W i : ℕ) : ℕ :=
  if i < W then 2 * r * W + i
  else if i < (r + 1) * W then i - W
  else if i < (r + 2) * W then r * W + i
  else if i < 2 * (r + 1) * W then i - 2 * W
  else i

@[fun_prop] lemma poly_tagToFq2Nat_comp {α : Type} [Automatic.Coding α]
    {r W i : α → ℕ} (hr : Automatic.Poly r) (hW : Automatic.Poly W) (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => tagToFq2Nat (r x) (W x) (i x)) := by
  have hrW := Automatic.Poly.nat_mul.comp (hr.pair hW)
  have h2rW := Automatic.Poly.nat_mul.comp ((Automatic.Poly.const 2).pair hrW)
  have hr1W := Automatic.Poly.nat_mul.comp ((Automatic.Poly.nat_add.comp (hr.pair (Automatic.Poly.const 1))).pair hW)
  have hr2W := Automatic.Poly.nat_mul.comp ((Automatic.Poly.nat_add.comp (hr.pair (Automatic.Poly.const 2))).pair hW)
  have h2r1W := Automatic.Poly.nat_mul.comp ((Automatic.Poly.const 2).pair hr1W)
  have h2W := Automatic.Poly.nat_mul.comp ((Automatic.Poly.const 2).pair hW)
  have hb4 : Automatic.Poly (fun x => if i x < 2 * (r x + 1) * W x then i x - 2 * W x else i x) := by
    have ht := Automatic.Poly.ite (Automatic.Poly.nat_lt.comp (hi.pair h2r1W))
      (Automatic.Poly.nat_sub.comp (hi.pair h2W)) hi
    rcases ht with ⟨P⟩; exact ⟨P.congr _ fun x => by simp [mul_assoc]⟩
  have hb3 : Automatic.Poly (fun x => if i x < (r x + 2) * W x then r x * W x + i x
      else if i x < 2 * (r x + 1) * W x then i x - 2 * W x else i x) := by
    have ht := Automatic.Poly.ite (Automatic.Poly.nat_lt.comp (hi.pair hr2W))
      (Automatic.Poly.nat_add.comp (hrW.pair hi)) hb4
    rcases ht with ⟨P⟩; exact ⟨P.congr _ fun x => by simp [mul_assoc]⟩
  have hb2 : Automatic.Poly (fun x => if i x < (r x + 1) * W x then i x - W x
      else if i x < (r x + 2) * W x then r x * W x + i x
      else if i x < 2 * (r x + 1) * W x then i x - 2 * W x else i x) := by
    have ht := Automatic.Poly.ite (Automatic.Poly.nat_lt.comp (hi.pair hr1W))
      (Automatic.Poly.nat_sub.comp (hi.pair hW)) hb3
    rcases ht with ⟨P⟩; exact ⟨P.congr _ fun x => by simp [mul_assoc]⟩
  have ht := Automatic.Poly.ite (Automatic.Poly.nat_lt.comp (hi.pair hW))
    (Automatic.Poly.nat_add.comp (h2rW.pair hi)) hb2
  rcases ht with ⟨P⟩
  exact ⟨P.congr _ fun x => by simp [tagToFq2Nat, mul_assoc]⟩

lemma fq2ToTagNat_lt {r W N i : ℕ} (hN : 2 * (r + 1) * W ≤ N) (hi : i < N) :
    fq2ToTagNat r W i < N := by
  have hA : 2 * r * W = 2 * (r * W) := by ring
  have hB : (2 * r + 1) * W = 2 * (r * W) + W := by ring
  have hC : 2 * (r + 1) * W = 2 * (r * W) + 2 * W := by ring
  rw [hC] at hN
  unfold fq2ToTagNat
  rw [hA, hB, hC]
  generalize r * W = rW at *
  split_ifs <;> omega

lemma tagToFq2Nat_lt {r W N i : ℕ} (hN : 2 * (r + 1) * W ≤ N) (hi : i < N) :
    tagToFq2Nat r W i < N := by
  have hA : 2 * r * W = 2 * (r * W) := by ring
  have hB : (r + 1) * W = r * W + W := by ring
  have hC : (r + 2) * W = r * W + 2 * W := by ring
  have hD : 2 * (r + 1) * W = 2 * (r * W) + 2 * W := by ring
  rw [hD] at hN
  unfold tagToFq2Nat
  rw [hA, hB, hC, hD]
  generalize r * W = rW at *
  split_ifs <;> omega

lemma tagToFq2Nat_fq2ToTagNat (r W i : ℕ) :
    tagToFq2Nat r W (fq2ToTagNat r W i) = i := by
  set rW := r * W
  have h1 : 2 * r * W = 2 * rW := by ring
  have h2 : (2 * r + 1) * W = 2 * rW + W := by ring
  have h3 : (r + 1) * W = rW + W := by ring
  have h4 : (r + 2) * W = rW + 2 * W := by ring
  have h5 : 2 * (r + 1) * W = 2 * rW + 2 * W := by ring
  unfold tagToFq2Nat fq2ToTagNat
  rw [h1, h2, h3, h4, h5]
  split_ifs <;> omega

lemma fq2ToTagNat_tagToFq2Nat (r W i : ℕ) :
    fq2ToTagNat r W (tagToFq2Nat r W i) = i := by
  set rW := r * W
  have h1 : 2 * r * W = 2 * rW := by ring
  have h2 : (2 * r + 1) * W = 2 * rW + W := by ring
  have h3 : (r + 1) * W = rW + W := by ring
  have h4 : (r + 2) * W = rW + 2 * W := by ring
  have h5 : 2 * (r + 1) * W = 2 * rW + 2 * W := by ring
  unfold fq2ToTagNat tagToFq2Nat
  rw [h1, h2, h3, h4, h5]
  split_ifs <;> omega

def fq2ToTagEquiv (r W N : ℕ) (hN : 2 * (r + 1) * W ≤ N) : Fin N ≃ Fin N where
  toFun i := ⟨fq2ToTagNat r W i.val, fq2ToTagNat_lt hN i.isLt⟩
  invFun i := ⟨tagToFq2Nat r W i.val, tagToFq2Nat_lt hN i.isLt⟩
  left_inv i := Fin.ext (tagToFq2Nat_fq2ToTagNat r W i.val)
  right_inv i := Fin.ext (fq2ToTagNat_tagToFq2Nat r W i.val)

lemma padTo_fq2Code_eq_tagPairCode (D : FieldData) {N : ℕ} (hN : 2 * (D.r + 1) * D.labW ≤ N)
    (z : D.Fq2) (i : Fin N) :
    padTo N (fq2Code D z) i =
      padTo N (tagPairCode D (fq2EquivPair D z)) (fq2ToTagEquiv D.r D.labW N hN i) := by
  have hW := labW_pos D
  set rW := D.r * D.labW
  have hrW_def : D.r * D.labW = rW := rfl
  have hrW_eq : (D.r + 1) * D.labW = rW + D.labW := by ring
  have h2rW_eq : 2 * D.r * D.labW = 2 * rW := by ring
  have h2r1W_eq : (2 * D.r + 1) * D.labW = 2 * rW + D.labW := by ring
  have h2rp1W_eq : 2 * (D.r + 1) * D.labW = 2 * rW + 2 * D.labW := by ring
  have hsum_eq : (D.r + 1) * D.labW + (D.r + 1) * D.labW = 2 * rW + 2 * D.labW := by ring
  have hN_lin : 2 * rW + 2 * D.labW ≤ N := by omega
  change padTo N (fq2Code D z) i =
    padTo N (tagPairCode D (fq2EquivPair D z)) ⟨fq2ToTagNat D.r D.labW i.val, _⟩
  by_cases h1 : i.val < rW
  · have h1' : i.val < D.r * D.labW := h1
    have hfq_lt : i.val < 2 * D.r * D.labW := by rw [h2rW_eq]; omega
    have hj_eq : fq2ToTagNat D.r D.labW i.val = D.labW + i.val := by
      simp [fq2ToTagNat, h1']
    have hj_lt1 : D.labW + i.val < (D.r + 1) * D.labW := by rw [hrW_eq]; omega
    have hj_lt2 : D.labW + i.val < (D.r + 1) * D.labW + (D.r + 1) * D.labW := by rw [hsum_eq]; omega
    simp only [padTo, dif_pos hfq_lt, hj_eq, dif_pos hj_lt2, fq2Code, tagPairCode, appendCode, packNat,
      Fin.append, Fin.addCases, dif_pos hj_lt1]
    have hi_div : i.val / D.labW < D.r := Nat.div_lt_of_lt_mul (by rw [mul_comm, hrW_def]; omega)
    have hj_div : (D.labW + i.val) / D.labW = i.val / D.labW + 1 := by
      rw [Nat.add_comm D.labW, Nat.add_div_right _ hW]
    have hj_mod : (D.labW + i.val) % D.labW = i.val % D.labW := Nat.add_mod_left _ _
    simp [FieldData.tagCode, packNat, hi_div, fq2EquivPair, fq2Basis_repr_eq, hj_div, hj_mod]
  · by_cases h2 : i.val < 2 * rW
    · have h1' : ¬ (i.val < D.r * D.labW) := h1
      have h2' : i.val < 2 * D.r * D.labW := by rw [h2rW_eq]; exact h2
      have hj_eq : fq2ToTagNat D.r D.labW i.val = 2 * D.labW + i.val := by
        simp [fq2ToTagNat, h1', h2']
      have hj_ge1 : ¬ (2 * D.labW + i.val < (D.r + 1) * D.labW) := by rw [hrW_eq]; omega
      have hj_lt2 : 2 * D.labW + i.val < (D.r + 1) * D.labW + (D.r + 1) * D.labW := by rw [hsum_eq]; omega
      simp only [padTo, dif_pos h2', hj_eq, dif_pos hj_lt2, fq2Code, tagPairCode, appendCode, packNat,
        Fin.append, Fin.addCases, dif_neg hj_ge1]
      have hi_div : ¬ (i.val / D.labW < D.r) := by
        intro hlt
        have := Nat.div_lt_iff_lt_mul hW |>.mp hlt
        exact h1 this
      have hsub : 2 * D.labW + i.val - (D.r + 1) * D.labW = D.labW + (i.val - D.r * D.labW) := by
        rw [hrW_eq, hrW_def]; omega
      have hj_div : (2 * D.labW + i.val - (D.r + 1) * D.labW) / D.labW = i.val / D.labW - D.r + 1 := by
        rw [hsub, Nat.add_comm D.labW, Nat.add_div_right _ hW]
        have hdiv_sub : (i.val - D.r * D.labW) / D.labW = i.val / D.labW - D.r := by
          have heq : i.val = (i.val - D.r * D.labW) + D.r * D.labW := by rw [hrW_def]; omega
          conv_rhs => rw [heq, Nat.add_mul_div_right _ _ hW, Nat.add_sub_cancel]
        omega
      have hj_mod : (2 * D.labW + i.val - (D.r + 1) * D.labW) % D.labW = i.val % D.labW := by
        rw [hsub, Nat.add_mod_left]
        have heq : i.val = (i.val - D.r * D.labW) + D.r * D.labW := by rw [hrW_def]; omega
        conv_rhs => rw [heq, Nat.add_mul_mod_self_right]
      simp [FieldData.tagCode, packNat, hi_div, fq2EquivPair, fq2Basis_repr_eq, hj_div, hj_mod]
    · by_cases h3 : i.val < 2 * rW + D.labW
      · have h1' : ¬ (i.val < D.r * D.labW) := h1
        have h2' : ¬ (i.val < 2 * D.r * D.labW) := by rw [h2rW_eq]; exact h2
        have h3' : i.val < (2 * D.r + 1) * D.labW := by rw [h2r1W_eq]; exact h3
        have hj_eq : fq2ToTagNat D.r D.labW i.val = i.val - 2 * D.r * D.labW := by
          simp [fq2ToTagNat, h1', h2', h3']
        have hj_ltW : i.val - 2 * D.r * D.labW < D.labW := by rw [h2rW_eq]; omega
        have hj_lt1 : i.val - 2 * D.r * D.labW < (D.r + 1) * D.labW := by rw [h2rW_eq, hrW_eq]; omega
        have hj_lt2 : i.val - 2 * D.r * D.labW < (D.r + 1) * D.labW + (D.r + 1) * D.labW := by
          rw [h2rW_eq, hsum_eq]; omega
        simp only [padTo, dif_neg h2', hj_eq, dif_pos hj_lt2, tagPairCode, appendCode,
          Fin.append, Fin.addCases, dif_pos hj_lt1]
        have hj_div : (i.val - 2 * D.r * D.labW) / D.labW = 0 := Nat.div_eq_of_lt hj_ltW
        simp [FieldData.tagCode, packNat, hj_div]
      · by_cases h4 : i.val < 2 * rW + 2 * D.labW
        · have h1' : ¬ (i.val < D.r * D.labW) := h1
          have h2' : ¬ (i.val < 2 * D.r * D.labW) := by rw [h2rW_eq]; exact h2
          have h3' : ¬ (i.val < (2 * D.r + 1) * D.labW) := by rw [h2r1W_eq]; exact h3
          have h4' : i.val < 2 * (D.r + 1) * D.labW := by rw [h2rp1W_eq]; exact h4
          have hj_eq : fq2ToTagNat D.r D.labW i.val = i.val - D.r * D.labW := by
            simp [fq2ToTagNat, h1', h2', h3', h4']
          have hj_ge1 : ¬ (i.val - D.r * D.labW < (D.r + 1) * D.labW) := by rw [hrW_def, hrW_eq]; omega
          have hj_lt2 : i.val - D.r * D.labW < (D.r + 1) * D.labW + (D.r + 1) * D.labW := by
            rw [hrW_def, hsum_eq]; omega
          simp only [padTo, dif_neg h2', hj_eq, dif_pos hj_lt2, tagPairCode, appendCode,
            Fin.append, Fin.addCases, dif_neg hj_ge1]
          have hj_sub_lt : i.val - D.r * D.labW - (D.r + 1) * D.labW < D.labW := by
            rw [hrW_def, hrW_eq]; omega
          have hj_div : (i.val - D.r * D.labW - (D.r + 1) * D.labW) / D.labW = 0 :=
            Nat.div_eq_of_lt hj_sub_lt
          simp [FieldData.tagCode, packNat, hj_div]
        · have h1' : ¬ (i.val < D.r * D.labW) := h1
          have h2' : ¬ (i.val < 2 * D.r * D.labW) := by rw [h2rW_eq]; exact h2
          have h3' : ¬ (i.val < (2 * D.r + 1) * D.labW) := by rw [h2r1W_eq]; exact h3
          have h4' : ¬ (i.val < 2 * (D.r + 1) * D.labW) := by rw [h2rp1W_eq]; exact h4
          have hj_eq : fq2ToTagNat D.r D.labW i.val = i.val := by
            simp [fq2ToTagNat, h1', h2', h3', h4']
          have hj_ge2 : ¬ (i.val < (D.r + 1) * D.labW + (D.r + 1) * D.labW) := by rw [hsum_eq]; omega
          simp [padTo, dif_neg h2', hj_eq, dif_neg hj_ge2]

lemma implements_wireRemap {X Y : Type} [Fintype X] [Fintype Y]
    {N : ℕ} (e : Fin N ≃ Fin N) (eqv : Y ≃ X)
    (c : List (Instr N)) (cin_x : X → Qubits N) (cin_y : Y → Qubits N)
    (Φ : Matrix X X ℂ) (ε : ℝ)
    (hcode : ∀ y i, cin_y y i = cin_x (eqv y) (e i))
    (himp : Implements (circUnitary c) cin_x cin_x Φ ε) :
    Implements (circUnitary (mapCirc e.symm.toEmbedding c)) cin_y cin_y (Φ.submatrix eqv eqv) ε := by
  let τ : Qubits N ≃ Qubits N :=
    { toFun := fun q j => q (e.symm j)
      invFun := fun q i => q (e i)
      left_inv := fun q => by funext i; simp
      right_inv := fun q => by funext j; simp }
  have hτ_code : ∀ y, τ (cin_y y) = cin_x (eqv y) := fun y => by
    funext j; simp [τ, hcode]
  have hem : ∀ y z : Qubits N,
      circUnitary (mapCirc e.symm.toEmbedding c) y z = circUnitary c (τ y) (τ z) := by
    intro y z
    rw [circUnitary_mapCirc']
    have hall : ∀ a : Fin N, a ∉ Set.range e.symm.toEmbedding → y a = z a := by
      intro a ha
      exfalso
      exact ha ⟨e a, by simp⟩
    simp only [embedOp, Matrix.of_apply, if_pos hall]
    rfl
  intro ψ
  let ψ' : EuclideanSpace ℂ X := WithLp.toLp 2 (fun x => ψ (eqv.symm x))
  have hnorm : ‖ψ'‖ = ‖ψ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact eqv.symm.sum_comp (fun y => ‖ψ y‖ ^ 2)
  let diff_x := act (circUnitary c) (embedVec cin_x ψ') -
    embedVec cin_x (WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ')))
  let diff_y := act (circUnitary (mapCirc e.symm.toEmbedding c)) (embedVec cin_y ψ) -
    embedVec cin_y (WithLp.toLp 2 (((Φ.submatrix eqv eqv).mulVec (WithLp.ofLp ψ))))
  have hact_y : ∀ q : Qubits N,
      act (circUnitary (mapCirc e.symm.toEmbedding c)) (embedVec cin_y ψ) q =
        act (circUnitary c) (embedVec cin_x ψ') (τ q) := by
    intro q
    simp only [act, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, hem]
    rw [← τ.symm.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.apply_symm_apply]
    congr 1
    simp only [embedVec, WithLp.ofLp_toLp, ψ']
    rw [← eqv.symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : cin_y (eqv.symm x) = τ.symm z ↔ cin_x x = z := by
      constructor
      · intro h
        have h1 := congrArg τ h
        simpa [hτ_code] using h1
      · intro h
        apply τ.injective
        simpa [hτ_code] using h
    by_cases h : cin_x x = z
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have hout_y : ∀ q : Qubits N,
      embedVec cin_y (WithLp.toLp 2 ((Φ.submatrix eqv eqv).mulVec (WithLp.ofLp ψ))) q =
        embedVec cin_x (WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ'))) (τ q) := by
    intro q
    simp only [embedVec, WithLp.ofLp_toLp]
    rw [← eqv.symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : cin_y (eqv.symm x) = q ↔ cin_x x = τ q := by
      constructor
      · intro h; rw [← h, hτ_code]; simp
      · intro h; apply τ.injective; rw [hτ_code]; simp [h]
    have hmv : ((Φ.submatrix eqv eqv).mulVec (WithLp.ofLp ψ)) (eqv.symm x) =
        Φ.mulVec (WithLp.ofLp ψ') x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, ψ', WithLp.ofLp_toLp]
      rw [← eqv.symm.sum_comp]
      refine Finset.sum_congr rfl fun x' _ => by simp
    rw [hmv]
    by_cases h : cin_x x = τ q
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have hdiff_y : ∀ q : Qubits N, diff_y q = diff_x (τ q) := fun q => by
    change act (circUnitary (mapCirc e.symm.toEmbedding c)) (embedVec cin_y ψ) q -
      embedVec cin_y (WithLp.toLp 2 ((Φ.submatrix eqv eqv).mulVec (WithLp.ofLp ψ))) q =
      act (circUnitary c) (embedVec cin_x ψ') (τ q) -
        embedVec cin_x (WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ'))) (τ q)
    rw [hact_y, hout_y]
  have hnorm_diff : ‖diff_y‖ = ‖diff_x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have h1 : (∑ q : Qubits N, ‖diff_y q‖ ^ 2) = ∑ q : Qubits N, ‖diff_x (τ q)‖ ^ 2 :=
      Finset.sum_congr rfl fun q _ => by rw [hdiff_y q]
    rw [h1]
    exact τ.sum_comp (fun q => ‖diff_x q‖ ^ 2)
  change ‖diff_y‖ ≤ ε * ‖ψ‖
  rw [hnorm_diff, ← hnorm]
  exact himp ψ'

def remapRawInstr (r W : ℕ) (g : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (g.1, tagToFq2Nat r W g.2.1, if g.1 = 4 then tagToFq2Nat r W g.2.2 else 0)

@[fun_prop] lemma poly_remapRawInstr_comp {α : Type} [Automatic.Coding α]
    {r W : α → ℕ} {g : α → ℕ × ℕ × ℕ}
    (hr : Automatic.Poly r) (hW : Automatic.Poly W) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => remapRawInstr (r x) (W x) (g x)) := by
  have hg1 : Automatic.Poly (fun x => (g x).1) := Automatic.Poly.fst.comp hg
  have hg21 : Automatic.Poly (fun x => (g x).2.1) := Automatic.Poly.fst.comp (Automatic.Poly.snd.comp hg)
  have hg22 : Automatic.Poly (fun x => (g x).2.2) := Automatic.Poly.snd.comp (Automatic.Poly.snd.comp hg)
  have hw1 := poly_tagToFq2Nat_comp hr hW hg21
  have hw2 : Automatic.Poly (fun x => if (g x).1 = 4 then tagToFq2Nat (r x) (W x) (g x).2.2 else 0) := by
    have hite := Automatic.Poly.ite (Automatic.Poly.nat_eq.comp (hg1.pair (Automatic.Poly.const 4)))
      (poly_tagToFq2Nat_comp hr hW hg22) (Automatic.Poly.const 0)
    rcases hite with ⟨P⟩
    exact ⟨P.congr _ fun x => by simp⟩
  exact hg1.pair (hw1.pair hw2)

def postRemap (p : Str × Str) : Str :=
  let xs := p.1
  let out := p.2
  let fuelI := List.range (out.length + 4)
  let toks := splitUnary out
  let w := toks[0]?.getD 0
  let raw := parseRawInstrs toks.tail.tail
  let r := rRaw xs
  let lw := labWRaw xs
  encNatFuel fuelI w ++ encRawLayerFuel fuelI (raw.map (remapRawInstr r lw))

@[fun_prop] lemma poly_postRemap : Automatic.Poly postRemap := by
  have hfuelI : Automatic.Poly (fun p : Str × Str => List.range (p.2.length + 4)) := by
    have h4 : Automatic.Poly (fun p : Str × Str => true :: true :: true :: true :: p.2) := by
      have hsnd : Automatic.Poly (fun p : Str × Str => p.2) := Automatic.Poly.snd
      exact Automatic.Poly.list_cons.comp ((Automatic.Poly.const true).pair
        (Automatic.Poly.list_cons.comp ((Automatic.Poly.const true).pair
          (Automatic.Poly.list_cons.comp ((Automatic.Poly.const true).pair
            (Automatic.Poly.list_cons.comp ((Automatic.Poly.const true).pair hsnd)))))))
    rcases Automatic.Poly.list_indices.comp h4 with ⟨P⟩
    refine ⟨P.congr _ fun p => ?_⟩
    simp [List.length_cons, Nat.add_assoc]
  have htoks : Automatic.Poly (fun p : Str × Str => splitUnary p.2) :=
    poly_splitUnary.comp Automatic.Poly.snd
  have hw : Automatic.Poly (fun p : Str × Str => (splitUnary p.2)[0]?.getD 0) :=
    (Automatic.Poly.list_getD 0).comp (htoks.pair (Automatic.Poly.const 0))
  have hraw : Automatic.Poly (fun p : Str × Str => parseRawInstrs (splitUnary p.2).tail.tail) :=
    poly_parseRawInstrs.comp (Automatic.Poly.list_tail.comp (Automatic.Poly.list_tail.comp htoks))
  have hr : Automatic.Poly (fun p : Str × Str => rRaw p.1) :=
    poly_rRaw.comp Automatic.Poly.fst
  have hlw : Automatic.Poly (fun p : Str × Str => labWRaw p.1) :=
    poly_labWRaw.comp Automatic.Poly.fst
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (Str × Str) × (ℕ × ℕ × ℕ) => q.1))
  have hlw1 := hlw.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (Str × Str) × (ℕ × ℕ × ℕ) => q.1))
  have hg1 : Automatic.Poly (fun q : (Str × Str) × (ℕ × ℕ × ℕ) => q.2) := Automatic.Poly.snd
  have hmapped := Automatic.Poly.list_map (f := fun (x : Str × Str) (b : ℕ × ℕ × ℕ) =>
    remapRawInstr (rRaw x.1) (labWRaw x.1) b) (poly_remapRawInstr_comp hr1 hlw1 hg1) hraw
  exact Automatic.Poly.list_append.comp ((poly_encNatFuel_comp hfuelI hw).pair (poly_encRawLayerFuel_comp hfuelI hmapped))

lemma mapCirc_toRawInstr_equiv {N : ℕ} (r W : ℕ) (hN : 2 * (r + 1) * W ≤ N)
    (e : Fin N ≃ Fin N) (he : ∀ i : Fin N, (e.symm i).val = tagToFq2Nat r W i.val)
    (c : List (Instr N)) :
    (mapCirc e.symm.toEmbedding c).map toRawInstr = (c.map toRawInstr).map (remapRawInstr r W) := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [mapCirc, List.map_cons, ih]
    congr 1
    cases g with
    | h i => simp [mapInstr, toRawInstr, remapRawInstr, he i]
    | s i => simp [mapInstr, toRawInstr, remapRawInstr, he i]
    | t i => simp [mapInstr, toRawInstr, remapRawInstr, he i]
    | x i => simp [mapInstr, toRawInstr, remapRawInstr, he i]
    | cnot i j _ => simp [mapInstr, toRawInstr, remapRawInstr, he i, he j]

lemma encNat_length_le_add (n : ℕ) : n < (encNat n).length := by
  simp [encNat]

lemma encLayer_length_ge_len {m : ℕ} (c : List (Instr m)) : c.length < (encLayer c).length := by
  rw [encLayer_eq_flatMap, List.length_append]
  have := encNat_length_le_add c.length
  omega

lemma H_fq2_pair :
    UniformlyImplementsOn (fun _ => True) (fun D => fq2Code D) (fun D => fq2Code D)
      (fun D => (phiFplusPair D).submatrix (fq2EquivPair D) (fq2EquivPair D)) := by
  rcases H_tagPair with ⟨wires, circ, f_tag, c_tag, hf_poly, hf_spec, hlen, himp⟩
  have hN_ge : ∀ (D : FieldData) (k : ℕ), 2 * (D.r + 1) * D.labW ≤ wires D k := fun D k => by
    have h1 := (himp D trivial k).1
    dsimp [tagPairCode] at h1
    have h2 : 2 * (D.r + 1) * D.labW = (D.r + 1) * D.labW + (D.r + 1) * D.labW := by ring
    omega
  let circ' : (D : FieldData) → (k : ℕ) → List (Instr (wires D k)) := fun D k =>
    mapCirc (fq2ToTagEquiv D.r D.labW (wires D k) (hN_ge D k)).symm.toEmbedding (circ D k)
  refine ⟨wires, circ', (fun xs => postRemap (xs, f_tag xs)), c_tag,
    polyTime_pair_with_input hf_poly poly_postRemap, ?_, ?_, ?_⟩
  · intro D _ k
    have hout := hf_spec D trivial k
    set out := f_tag (D.encData ++ encNat k)
    have hF_w : wires D k ≤ out.length + 4 := by
      have h1 := encNat_length_le_add (wires D k)
      have h2 : (encNat (wires D k)).length ≤ out.length := by
        rw [hout, List.length_append]; omega
      omega
    have hF_c : (circ D k).length ≤ out.length + 4 := by
      have h1 := encLayer_length_ge_len (circ D k)
      have h2 : (encLayer (circ D k)).length ≤ out.length := by
        rw [hout, List.length_append]; omega
      omega
    have hF_4 : 4 ≤ out.length + 4 := by omega
    have hsplit : splitUnary out =
        (wires D k) :: (circ D k).length :: (circ D k).flatMap instrTokens := by
      rw [hout, encLayer_eq_flatMap, splitUnary_encNat_append, splitUnary_encNat_append,
        ← List.append_nil (((circ D k).flatMap instrTokens).flatMap encNat),
        splitUnary_flatMap_encNat]
      simp [splitUnary, falseIdx]
    have hraw_eq : parseRawInstrs (splitUnary out).tail.tail = (circ D k).map toRawInstr := by
      rw [hsplit]
      exact parseRawInstrs_spec (circ D k)
    have hr_eq : rRaw (D.encData ++ encNat k) = D.r := rRaw_encData D (encNat k)
    have hw_eq : labWRaw (D.encData ++ encNat k) = D.labW := labWRaw_encData D (encNat k)
    change postRemap (D.encData ++ encNat k, out) = encNat (wires D k) ++ encLayer (circ' D k)
    dsimp only [postRemap]
    rw [hsplit]
    simp only [List.tail_cons, List.getElem?_cons_zero, Option.getD_some,
      show parseRawInstrs (List.flatMap instrTokens (circ D k)) = (circ D k).map toRawInstr from
        parseRawInstrs_spec (circ D k),
      hr_eq, hw_eq, encNatFuel_eq hF_w, List.append_right_inj]
    rw [← mapCirc_toRawInstr_equiv D.r D.labW (hN_ge D k)
        (fq2ToTagEquiv D.r D.labW (wires D k) (hN_ge D k)) (fun _ => rfl)]
    refine encRawLayerFuel_eq hF_4 hF_w (circ' D k) ?_
    simpa [circ', mapCirc] using hF_c
  · intro D _ k
    simpa [circ', mapCirc] using hlen D trivial k
  · intro D _ k
    have hD_imp := himp D trivial k
    have h2rW : 2 * D.r * D.labW ≤ wires D k := by
      have := hN_ge D k
      have : 2 * D.r * D.labW ≤ 2 * (D.r + 1) * D.labW := by nlinarith
      omega
    refine ⟨h2rW, h2rW, ?_⟩
    exact implements_wireRemap (fq2ToTagEquiv D.r D.labW (wires D k) (hN_ge D k)) (fq2EquivPair D)
      (circ D k) (fun ab => padTo (wires D k) (tagPairCode D ab))
      (fun z => padTo (wires D k) (fq2Code D z))
      (phiFplusPair D) ((1 / 2) ^ k)
      (fun z i => padTo_fq2Code_eq_tagPairCode D (hN_ge D k) z i)
      hD_imp.2.2

end Fq2PairPart


section ClassicalDataAndGJ

open OAI.MetricKMedian.Binary
open LocalHamiltonian (encBin)

@[fun_prop] lemma poly_natDiv : Automatic.Poly (fun p : ℕ × ℕ => p.1 / p.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] lemma poly_natMod : Automatic.Poly (fun p : ℕ × ℕ => p.1 % p.2) := ⟨PolyProgram.natMod⟩

@[fun_prop] lemma poly_list_sum : Automatic.Poly (List.sum : List ℕ → ℕ) := by
  have hadd : Automatic.Poly (fun p : ℕ × ℕ => p.1 + p.2) := by fun_prop
  rcases hadd with ⟨Padd⟩
  have hfold : PolyProgram (encodePair (encodeList Nat.bits) Nat.bits) Nat.bits
      (fun x : List ℕ × ℕ => x.1.foldl (· + ·) x.2) :=
    PolyProgram.listFoldLinear Padd 0 1 fun b a => by
      have hba : (b + a).bits.length ≤ max b.bits.length a.bits.length + 1 := by
        rw [natBits_length_le_iff]
        have hb : b < 2 ^ b.bits.length := natBits_length_le_iff.mp le_rfl
        have ha : a < 2 ^ a.bits.length := natBits_length_le_iff.mp le_rfl
        have h1 : 2 ^ b.bits.length ≤ 2 ^ max b.bits.length a.bits.length :=
          Nat.pow_le_pow_right (by decide) (le_max_left _ _)
        have h2 : 2 ^ a.bits.length ≤ 2 ^ max b.bits.length a.bits.length :=
          Nat.pow_le_pow_right (by decide) (le_max_right _ _)
        rw [pow_succ']
        omega
      have hmax : max b.bits.length a.bits.length + 1 ≤
          b.bits.length + 1 * (2 * a.bits.length + 1) := by omega
      exact hba.trans hmax
  have hpair : Automatic.Poly (fun l : List ℕ => (l, (0 : ℕ))) := by fun_prop
  rcases hpair with ⟨Ppair⟩
  exact ⟨(Ppair.comp hfold).congr _ fun l => (List.sum_eq_foldl (xs := l)).symm⟩

lemma poly_map_comp {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    [Inhabited β] [Inhabited γ] {f : α × β → γ} {as : α → List β}
    (hf : Automatic.Poly f) (has : Automatic.Poly as) :
    Automatic.Poly (fun x => (as x).map (fun b => f (x, b))) :=
  Automatic.Poly.list_map (f := fun x b => f (x, b)) hf has

lemma poly_filter_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited α] [Inhabited β] {f : α × β → Bool} {as : α → List β}
    (hf : Automatic.Poly f) (has : Automatic.Poly as) :
    Automatic.Poly (fun x => (as x).filter (fun b => f (x, b))) :=
  Automatic.Poly.list_filter (f := fun x b => f (x, b)) hf has

lemma poly_add_comp {α : Type} [Automatic.Coding α] {f g : α → ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x + g x) :=
  Automatic.Poly.nat_add.comp (hf.pair hg)

lemma poly_sub_comp {α : Type} [Automatic.Coding α] {f g : α → ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x - g x) :=
  Automatic.Poly.nat_sub.comp (hf.pair hg)

lemma poly_mul_comp {α : Type} [Automatic.Coding α] {f g : α → ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x * g x) :=
  Automatic.Poly.nat_mul.comp (hf.pair hg)

lemma poly_div_comp {α : Type} [Automatic.Coding α] {f g : α → ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x / g x) :=
  poly_natDiv.comp (hf.pair hg)

lemma poly_mod_comp {α : Type} [Automatic.Coding α] {f g : α → ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x % g x) :=
  poly_natMod.comp (hf.pair hg)

lemma poly_eq_comp {α : Type} [Automatic.Coding α] {f g : α → ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => decide (f x = g x)) :=
  Automatic.Poly.nat_eq.comp (hf.pair hg)

lemma poly_lt_comp {α : Type} [Automatic.Coding α] {f g : α → ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => decide (f x < g x)) :=
  Automatic.Poly.nat_lt.comp (hf.pair hg)

lemma poly_le_comp {α : Type} [Automatic.Coding α] {f g : α → ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => decide (f x ≤ g x)) :=
  Automatic.Poly.nat_le.comp (hf.pair hg)

lemma poly_or_comp {α : Type} [Automatic.Coding α] {f g : α → Bool}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x || g x) :=
  Automatic.Poly.bool_or.comp (hf.pair hg)

lemma poly_and_comp {α : Type} [Automatic.Coding α] {f g : α → Bool}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) : Automatic.Poly (fun x => f x && g x) :=
  Automatic.Poly.bool_and.comp (hf.pair hg)

lemma poly_getD_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] (a0 : β)
    {l : α → List β} {i : α → ℕ} (hl : Automatic.Poly l) (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => (l x)[i x]?.getD a0) :=
  (Automatic.Poly.list_getD a0).comp (hl.pair hi)

lemma poly_ite_of_bool {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    (p : α → Prop) [DecidablePred p] {b : α → Bool} {f g : α → β}
    (hb : Automatic.Poly b) (hf : Automatic.Poly f) (hg : Automatic.Poly g)
    (heq : ∀ x, b x = decide (p x)) :
    Automatic.Poly (fun x => if p x then f x else g x) := by
  rcases Automatic.Poly.ite hb hf hg with ⟨P⟩
  refine ⟨P.congr _ fun x => ?_⟩
  rw [heq x]; by_cases hx : p x <;> simp [hx]

lemma rangeFuel_eq {F n : ℕ} (hn : n ≤ F) : rangeFuel (List.range F) n = List.range n := by
  rw [rangeFuel, filter_range_lt_eq hn]

def evenFalse (xs : List Bool) : List ℕ :=
  (List.range xs.length).filter (fun i => !Nat.bodd i && !xs[i]?.getD true)

def parseBinBetween (xs : List Bool) (s e : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (s ≤ i) && decide (i < e) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

def parseAllBins (xs : List Bool) : List ℕ :=
  ((0 :: (evenFalse xs).map (· + 2)).zip (evenFalse xs)).map (fun p => parseBinBetween xs p.1 p.2)

@[fun_prop] lemma poly_evenFalse : Automatic.Poly evenFalse := by
  unfold evenFalse; fun_prop

@[fun_prop] lemma poly_parseBinBetween_pair :
    Automatic.Poly (fun p : List Bool × (ℕ × ℕ) => parseBinBetween p.1 p.2.1 p.2.2) := by
  unfold parseBinBetween; fun_prop

@[fun_prop] lemma poly_parseAllBins : Automatic.Poly parseAllBins := by
  have hef : Automatic.Poly evenFalse := poly_evenFalse
  have hz : Automatic.Poly (fun xs : List Bool =>
      (0 :: (evenFalse xs).map (· + 2)).zip (evenFalse xs)) := by fun_prop
  have hp : Automatic.Poly (fun x : List Bool × (ℕ × ℕ) => parseBinBetween x.1 x.2.1 x.2.2) :=
    poly_parseBinBetween_pair
  exact Automatic.Poly.list_map (hp.comp (Automatic.Poly.fst.pair Automatic.Poly.snd)) hz

lemma evenFalse_mem_lt {xs : List Bool} {i : ℕ} (hi : i ∈ evenFalse xs) : i < xs.length := by
  simp only [evenFalse, List.mem_filter, List.mem_range] at hi
  exact hi.1

lemma evenFalse_encBin_append (m : ℕ) (suf : List Bool) :
    evenFalse (encBin m ++ suf) =
      (2 * m.bits.length) :: (evenFalse suf).map (· + (2 * m.bits.length + 2)) := by
  unfold evenFalse
  have hlen : (encBin m ++ suf).length = 2 * m.bits.length + 2 + suf.length := by
    simp [encBin_length]
  rw [hlen]
  have hsplit : List.range (2 * m.bits.length + 2 + suf.length) =
      List.range (2 * m.bits.length) ++ [2 * m.bits.length, 2 * m.bits.length + 1] ++
        (List.range suf.length).map (fun j => 2 * m.bits.length + 2 + j) := by
    rw [List.range_add, List.range_add, show List.range 2 = [0, 1] by decide]
    simp only [List.map_cons, List.map_nil, Nat.add_zero, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [hsplit, List.filter_append, List.filter_append]
  have hpre : (List.range (2 * m.bits.length)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ suf)[i]?.getD true) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i hi => ?_
    rw [List.mem_range] at hi
    by_cases hodd : Nat.bodd i
    · simp [hodd]
    · have hbo : Nat.bodd i = false := Bool.eq_false_iff.mpr hodd
      have hi_lt : i < (encBin m).length := by rw [encBin_length]; omega
      have hdiv : i = 2 * (i / 2) := by
        have hm : i % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbo]; rfl
        omega
      have hj : i / 2 < m.bits.length := by omega
      have hget : (encBin m ++ suf)[i]? = some true := by
        rw [List.getElem?_append_left hi_lt, hdiv]
        exact encBin_getElem?_even hj
      simp [hbo, hget]
  have hmid : [2 * m.bits.length, 2 * m.bits.length + 1].filter
      (fun i => !Nat.bodd i && !(encBin m ++ suf)[i]?.getD true) = [2 * m.bits.length] := by
    have hbe : Nat.bodd (2 * m.bits.length) = false := by simp [Nat.bodd_mul]
    have hget : (encBin m ++ suf)[2 * m.bits.length]? = some false := by
      rw [List.getElem?_append_left (by rw [encBin_length]; omega)]
      exact encBin_getElem?_end m
    simp [hbe, hget]
  have hsuf : ((List.range suf.length).map (fun j => 2 * m.bits.length + 2 + j)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ suf)[i]?.getD true) =
      (evenFalse suf).map (· + (2 * m.bits.length + 2)) := by
    rw [List.filter_map]
    unfold evenFalse
    have hf : (List.range suf.length).filter
        ((fun i => !Nat.bodd i && !(encBin m ++ suf)[i]?.getD true) ∘
          fun j => 2 * m.bits.length + 2 + j) =
        (List.range suf.length).filter (fun i => !Nat.bodd i && !suf[i]?.getD true) := by
      apply List.filter_congr; intro j _
      have hd : Nat.bodd (2 * m.bits.length + 2) = false := by
        rw [show 2 * m.bits.length + 2 = 2 * (m.bits.length + 1) by omega, Nat.bodd_mul]; simp
      have hget : (encBin m ++ suf)[2 * m.bits.length + 2 + j]? = suf[j]? := by
        rw [List.getElem?_append_right (by rw [encBin_length]; omega)]
        congr 1; rw [encBin_length]; omega
      simp [Function.comp_def, Nat.bodd_add, hd, hget]
    rw [hf]
    apply List.map_congr_left; intro x _; omega
  rw [hpre, hmid, hsuf, List.nil_append]
  rfl

lemma zip_map_add {d : ℕ} (l1 l2 : List ℕ) :
    (l1.map (d + ·)).zip (l2.map (d + ·)) = (l1.zip l2).map (fun p => (d + p.1, d + p.2)) := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    cases l2 with
    | nil => simp
    | cons y ys => simp [ih ys]

lemma parseBinBetween_encBin_head (m : ℕ) (suf : List Bool) :
    parseBinBetween (encBin m ++ suf) 0 (2 * m.bits.length) = m := by
  unfold parseBinBetween
  have hN : 2 * 0 + 2 * m.bits.length ≤ (encBin m ++ suf).length := by
    simp [encBin_length]; omega
  rw [show (fun i => decide (0 ≤ i) && decide (i < 2 * m.bits.length) && Nat.bodd i) =
      (fun i => decide (2 * 0 ≤ i) && decide (i < 2 * 0 + 2 * m.bits.length) && Nat.bodd i) by simp]
  rw [filter_range_odd_between (encBin m ++ suf).length 0 m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * 0 + 2 * j + 1)).map
      (fun i => (encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj _
      simp only [List.length_map, List.length_range] at hj
      simp only [List.getElem_map, List.getElem_range]
      have hlt : 2 * j + 1 < (encBin m).length := by rw [encBin_length]; omega
      rw [show 2 * 0 + 2 * j + 1 = 2 * j + 1 by omega, List.getElem?_append_left hlt,
        encBin_getElem?_odd hj, Option.getD_some]
  rw [hmap, decodeBits_bits]

lemma parseBinBetween_encBin_shift (m : ℕ) (suf : List Bool) (s e : ℕ) :
    parseBinBetween (encBin m ++ suf) (2 * m.bits.length + 2 + s) (2 * m.bits.length + 2 + e) =
      parseBinBetween suf s e := by
  unfold parseBinBetween
  set d := 2 * m.bits.length + 2
  have hlen : (encBin m ++ suf).length = d + suf.length := by
    simp [d, encBin_length]
  rw [hlen, List.range_add, List.filter_append]
  have hnil : (List.range d).filter
      (fun i => decide (d + s ≤ i) && decide (i < d + e) && Nat.bodd i) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i hi => ?_
    rw [List.mem_range] at hi
    simp [show ¬ (d + s ≤ i) by omega]
  have hd_bodd : Nat.bodd d = false := by
    rw [show d = 2 * (m.bits.length + 1) by omega, Nat.bodd_mul]; simp
  have hsuf_eq : ((List.range suf.length).map (d + ·)).filter
      (fun i => decide (d + s ≤ i) && decide (i < d + e) && Nat.bodd i) =
      ((List.range suf.length).filter
        (fun i => decide (s ≤ i) && decide (i < e) && Nat.bodd i)).map (d + ·) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr; intro j _
    simp [Function.comp_def, Nat.bodd_add, hd_bodd]
  rw [hnil, List.nil_append, hsuf_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  have hget : (encBin m ++ suf)[d + j]? = suf[j]? := by
    rw [List.getElem?_append_right (by rw [encBin_length]; omega)]
    congr 1; rw [encBin_length]; omega
  simp [Function.comp_def, hget]

lemma parseAllBins_encBin_append (m : ℕ) (suf : List Bool) :
    parseAllBins (encBin m ++ suf) = m :: parseAllBins suf := by
  unfold parseAllBins
  rw [evenFalse_encBin_append m suf]
  set d := 2 * m.bits.length + 2
  have hm : (2 * m.bits.length :: (evenFalse suf).map (· + d)).map (· + 2) =
      d :: (evenFalse suf).map (fun x => d + (x + 2)) := by
    simp only [List.map_cons, List.map_map, Function.comp_def]
    refine congrArg₂ List.cons (by omega) (List.map_congr_left fun x _ => by omega)
  have he2 : (2 * m.bits.length :: (evenFalse suf).map (· + d)) =
      2 * m.bits.length :: (evenFalse suf).map (d + ·) := by
    refine congrArg (2 * m.bits.length :: ·) (List.map_congr_left fun x _ => by omega)
  rw [hm, he2]
  simp only [List.zip_cons_cons, List.map_cons]
  refine congrArg₂ List.cons (parseBinBetween_encBin_head m suf) ?_
  have hz : (d :: (evenFalse suf).map (fun x => d + (x + 2))) =
      ((0 :: (evenFalse suf).map (· + 2)).map (d + ·)) := by
    simp only [List.map_cons, Nat.add_zero, List.map_map, Function.comp_def]
  rw [hz, zip_map_add, List.map_map]
  apply List.map_congr_left
  intro p _
  exact parseBinBetween_encBin_shift m suf p.1 p.2

lemma parseAllBins_flatMap_encBin (ns : List ℕ) (suf : List Bool) :
    parseAllBins (ns.flatMap encBin ++ suf) = ns ++ parseAllBins suf := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append]
    rw [parseAllBins_encBin_append, ih]

lemma encData_parseAllBins (D : FieldData) (tail : List Bool) :
    ∃ rest : List ℕ,
      parseAllBins (D.encData ++ tail) =
        [D.p, D.r] ++ (List.range (D.r + 1)).map (fun j => (D.f.coeff j).val) ++ rest := by
  unfold FieldData.encData
  simp only [List.append_assoc]
  have hmap : List.flatMap (fun j => encBin (D.f.coeff j).val) (List.range (D.r + 1)) =
      (((List.range (D.r + 1)).map (fun j => (D.f.coeff j).val)).flatMap encBin) := by
    rw [List.flatMap_map]
  rw [parseAllBins_encBin_append, parseAllBins_encBin_append, hmap, parseAllBins_flatMap_encBin]
  simp only [List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

lemma parseAllBins_p (D : FieldData) (tail : List Bool) :
    (parseAllBins (D.encData ++ tail))[0]? = some D.p := by
  obtain ⟨rest, hr⟩ := encData_parseAllBins D tail
  rw [hr]; rfl

lemma parseAllBins_r (D : FieldData) (tail : List Bool) :
    (parseAllBins (D.encData ++ tail))[1]? = some D.r := by
  obtain ⟨rest, hr⟩ := encData_parseAllBins D tail
  rw [hr]; rfl

lemma parseAllBins_fCoeff (D : FieldData) (tail : List Bool) {k : ℕ} (hk : k ≤ D.r) :
    (parseAllBins (D.encData ++ tail))[2 + k]? = some (D.f.coeff k).val := by
  obtain ⟨rest, hr⟩ := encData_parseAllBins D tail
  rw [hr]
  have hlt : k < ((List.range (D.r + 1)).map (fun j => (D.f.coeff j).val)).length := by
    simp; omega
  change (D.p :: D.r :: (((List.range (D.r + 1)).map (fun j => (D.f.coeff j).val)) ++ rest))[2 + k]? = _
  rw [show 2 + k = k + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
  simp

lemma natBits_length_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [natBits_length_le_iff]
  exact lt_of_le_of_lt h (natBits_length_le_iff.mp le_rfl)

def pow2Fuel (fuel : List ℕ) (n : ℕ) : ℕ :=
  (rangeFuel fuel n).foldl (fun v _ => 2 * v) 1

@[fun_prop] lemma poly_pow2Fuel_pair :
    Automatic.Poly (fun p : List ℕ × ℕ => pow2Fuel p.1 p.2) := by
  have hstep : Automatic.Poly (fun p : ℕ × ℕ => 2 * p.1) := by fun_prop
  rcases hstep with ⟨Pmul⟩
  have hfold : PolyProgram (encodePair (encodeList Nat.bits) Nat.bits) Nat.bits
      (fun x : List ℕ × ℕ => x.1.foldl (fun v _ => 2 * v) x.2) :=
    PolyProgram.listFoldLinear Pmul 0 1 fun v a => by
      have hv2 : (2 * v).bits.length ≤ v.bits.length + 1 := by
        rw [natBits_length_le_iff]
        have hv : v < 2 ^ v.bits.length := natBits_length_le_iff.mp le_rfl
        rw [pow_succ']
        omega
      change (2 * v).bits.length ≤ v.bits.length + 1 * (2 * a.bits.length + 1)
      omega
  have hr : Automatic.Poly (fun p : List ℕ × ℕ => (rangeFuel p.1 p.2, (1 : ℕ))) := by fun_prop
  rcases hr with ⟨Pr⟩
  exact ⟨(Pr.comp hfold).congr _ fun _ => rfl⟩

@[fun_prop] lemma poly_pow2Fuel_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {n : α → ℕ} (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => pow2Fuel (fuel x) (n x)) :=
  poly_pow2Fuel_pair.comp (hf.pair hn)

lemma pow2Fuel_eq {F n : ℕ} (hn : n ≤ F) : pow2Fuel (List.range F) n = 2 ^ n := by
  unfold pow2Fuel
  rw [rangeFuel_eq hn]
  suffices h : ∀ (l : List ℕ) (v : ℕ), l.foldl (fun a _ => 2 * a) v = v * 2 ^ l.length by
    simpa [List.length_range] using h (List.range n) 1
  intro l
  induction l with
  | nil => intro v; simp
  | cons _ tl ih =>
    intro v
    rw [List.foldl_cons, ih (2 * v), List.length_cons, pow_succ']
    ring

def bitAt (fuel : List ℕ) (c k : ℕ) : Bool :=
  decide (((rangeFuel fuel k).foldl (fun v _ => v / 2) c) % 2 = 1)

@[fun_prop] lemma poly_bitAt_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {c k : α → ℕ} (hf : Automatic.Poly fuel)
    (hc : Automatic.Poly c) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => bitAt (fuel x) (c x) (k x)) := by
  have hstep : Automatic.Poly (fun p : ℕ × ℕ => p.1 / 2) := by fun_prop
  rcases hstep with ⟨Pdiv⟩
  have hfold : PolyProgram (encodePair (encodeList Nat.bits) Nat.bits) Nat.bits
      (fun x : List ℕ × ℕ => x.1.foldl (fun v _ => v / 2) x.2) :=
    PolyProgram.listFoldLinear Pdiv 0 0 fun v a => by
      change (v / 2).bits.length ≤ v.bits.length + 0 * (2 * a.bits.length + 1)
      have := natBits_length_mono (Nat.div_le_self v 2)
      omega
  have hfoldPoly : Automatic.Poly (fun x => ((rangeFuel (fuel x) (k x)).foldl (fun v _ => v / 2) (c x))) := by
    have hr : Automatic.Poly (fun x => (rangeFuel (fuel x) (k x), c x)) := by fun_prop
    rcases hr with ⟨Pr⟩
    exact ⟨(Pr.comp hfold).congr _ fun _ => rfl⟩
  unfold bitAt
  exact Automatic.Poly.nat_eq.comp
    ((poly_mod_comp hfoldPoly (Automatic.Poly.const 2)).pair (Automatic.Poly.const 1))

lemma bitAt_eq {F c k : ℕ} (hk : k ≤ F) : bitAt (List.range F) c k = Nat.testBit c k := by
  unfold bitAt
  rw [rangeFuel_eq hk]
  suffices h : ∀ (l : List ℕ) (v : ℕ), l.foldl (fun a _ => a / 2) v = v / 2 ^ l.length by
    rw [h, List.length_range, Nat.testBit_eq_decide_div_mod_eq]
  intro l
  induction l with
  | nil => intro v; simp
  | cons _ tl ih =>
    intro v
    rw [List.foldl_cons, ih (v / 2), List.length_cons, pow_succ', ← Nat.div_div_eq_div_mul]

lemma le_encPair_left_3 (a b : ℕ) : a ≤ 2 * a + 1 + b := by omega
lemma le_encPair_right_3 (a b : ℕ) : b ≤ 2 * a + 1 + b := by omega

lemma list_nat_maxBitLen (l : List ℕ) :
    ∃ M : ℕ, (∀ v ∈ l, v.bits.length ≤ M) ∧ M ≤ (encodeList Nat.bits l).length := by
  refine ⟨(encodeList Nat.bits l).length, fun v hv => ?_, le_rfl⟩
  exact EncodedList.member_length Nat.bits l v hv

lemma poly_foldl_mat_mod {α : Type} [Automatic.Coding α]
    (step : (α × List ℕ) × ℕ → α × List ℕ)
    (hstep : Automatic.Poly step)
    (bnd : α → ℕ) (hbnd : ∀ a, (bnd a).bits.length ≤ (Automatic.enc a).length)
    (hpres : ∀ (a : α) (mat : List ℕ) (c : ℕ),
      (step ((a, mat), c)).1 = a ∧
      (step ((a, mat), c)).2.length = mat.length ∧
      (∀ v ∈ (step ((a, mat), c)).2, v ≤ bnd a ∨ v ∈ mat)) :
    Automatic.Poly (fun p : List ℕ × (α × List ℕ) => p.1.foldl (fun x c => step (x, c)) p.2) := by
  have hinv : ∀ (pre : List ℕ) (a : α) (mat : List ℕ),
      (pre.foldl (fun x c => step (x, c)) (a, mat)).1 = a ∧
      (pre.foldl (fun x c => step (x, c)) (a, mat)).2.length = mat.length ∧
      (∀ v ∈ (pre.foldl (fun x c => step (x, c)) (a, mat)).2, v ≤ bnd a ∨ v ∈ mat) := by
    intro pre
    induction pre with
    | nil => intro a mat; exact ⟨rfl, rfl, fun _ h => Or.inr h⟩
    | cons c rest ih =>
      intro a mat
      rw [List.foldl_cons]
      obtain ⟨h1, h2, h3⟩ := hpres a mat c
      have heq : step ((a, mat), c) = (a, (step ((a, mat), c)).2) := Prod.ext h1 rfl
      rw [heq]
      obtain ⟨ih1, ih2, ih3⟩ := ih a (step ((a, mat), c)).2
      refine ⟨ih1, ih2.trans h2, fun v hv => ?_⟩
      rcases ih3 v hv with hl | hr
      · exact Or.inl hl
      · exact h3 v hr
  rcases hstep with ⟨Pstep⟩
  refine ⟨PolyProgram.listFold Pstep 0 (Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X + Polynomial.C 10) ?_⟩
  intro as x pre suf he
  let L := (encodePair (encodeList Nat.bits) Automatic.enc (as, x)).length
  have hx : (Automatic.enc x).length ≤ L := by
    simp only [L, encodePair_length]; exact le_encPair_right_3 _ _
  have hx1 : (Automatic.enc x.1).length ≤ L := by
    have h0 : (Automatic.enc x.1).length ≤ (encodePair Automatic.enc Automatic.enc (x.1, x.2)).length := by
      simp only [encodePair_length]; exact le_encPair_left_3 _ _
    exact h0.trans hx
  have hx2 : (encodeList Nat.bits x.2).length ≤ L := by
    have h0 : (encodeList Nat.bits x.2).length ≤ (encodePair Automatic.enc Automatic.enc (x.1, x.2)).length := by
      simp only [encodePair_length]; exact le_encPair_right_3 _ _
    exact h0.trans hx
  have hx2_len : x.2.length ≤ L := (EncodedList.length_le Nat.bits x.2).trans hx2
  obtain ⟨hres1, hres_len, hres_mem⟩ := hinv pre x.1 x.2
  have hbit_bound : ∀ v ∈ (pre.foldl (fun y c => step (y, c)) x).2, v.bits.length ≤ L := by
    intro v hv
    have hv' := hres_mem v hv
    rcases hv' with hle | hmem
    · exact (natBits_length_mono hle).trans ((hbnd x.1).trans hx1)
    · exact (EncodedList.member_length Nat.bits x.2 v hmem).trans hx2
  have hlist_enc : (encodeList Nat.bits (pre.foldl (fun y c => step (y, c)) x).2).length ≤
      x.2.length * (2 * L + 1) := by
    rw [← hres_len]
    exact EncodedList.length_bound Nat.bits _ L hbit_bound
  have hmul : x.2.length * (2 * L + 1) ≤ 2 * L ^ 2 + L := by
    have := Nat.mul_le_mul_right (2 * L + 1) hx2_len
    have heq : L * (2 * L + 1) = 2 * L ^ 2 + L := by ring
    exact this.trans_eq heq
  have htot : (Automatic.enc (pre.foldl (fun y c => step (y, c)) x)).length =
      2 * (Automatic.enc x.1).length + 1 +
        (encodeList Nat.bits (pre.foldl (fun y c => step (y, c)) x).2).length := by
    change (encodePair Automatic.enc (encodeList Nat.bits) (pre.foldl (fun y c => step (y, c)) x)).length = _
    simp only [encodePair_length]
    rw [show (pre.foldl (fun y c => step (y, c)) x).1 = x.1 from by cases x; exact hres1]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  change (Automatic.enc (pre.foldl (fun y c => step (y, c)) x)).length ≤ 10 * L ^ 2 + 10 * L + 10
  rw [htot]
  omega

def matMulCompStep (p r : ℕ) (fcs M : List ℕ) : List ℕ :=
  (List.range M.length).map fun idx =>
    let i := idx / r
    let j := idx % r
    if p = 0 ∨ r = 0 then 0
    else if j + 1 < r then (M[i * r + (j + 1)]?.getD 0) % p
    else ((List.range fcs.length).map fun k =>
      ((M[i * r + k]?.getD 0) * (p - (fcs[k]?.getD 0) % p)) % p).sum % p

@[fun_prop] lemma poly_matMulCompStep :
    Automatic.Poly (fun x : ((ℕ × ℕ) × List ℕ) × List ℕ =>
      matMulCompStep x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have hp0 : Automatic.Poly (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.1.1) := by fun_prop
  have hr0 : Automatic.Poly (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.1.2) := by fun_prop
  have hfcs0 : Automatic.Poly (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.1.2) := by fun_prop
  have hM0 : Automatic.Poly (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.1.2) := by fun_prop
  have hidx0 : Automatic.Poly (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => q.2) := by fun_prop
  have hi := poly_div_comp hidx0 hr0
  have hj := poly_mod_comp hidx0 hr0
  have hcond1 := poly_or_comp (poly_eq_comp hp0 (Automatic.Poly.const 0)) (poly_eq_comp hr0 (Automatic.Poly.const 0))
  have hcond2 := poly_lt_comp (poly_add_comp hj (Automatic.Poly.const 1)) hr0
  have hbr1 := poly_mod_comp
    (poly_getD_comp 0 hM0 (poly_add_comp (poly_mul_comp hi hr0) (poly_add_comp hj (Automatic.Poly.const 1))))
    hp0
  have hinner : Automatic.Poly (fun y : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ =>
      ((y.1.1.2[y.1.2 / y.1.1.1.1.2 * y.1.1.1.1.2 + y.2]?.getD 0) *
        (y.1.1.1.1.1 - (y.1.1.1.2[y.2]?.getD 0) % y.1.1.1.1.1)) % y.1.1.1.1.1) := by
    have hp : Automatic.Poly (fun y : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => y.1.1.1.1.1) := by fun_prop
    have hr : Automatic.Poly (fun y : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => y.1.1.1.1.2) := by fun_prop
    have hfcs : Automatic.Poly (fun y : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => y.1.1.1.2) := by fun_prop
    have hM : Automatic.Poly (fun y : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => y.1.1.2) := by fun_prop
    have hidx : Automatic.Poly (fun y : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => y.1.2) := by fun_prop
    have hk : Automatic.Poly (fun y : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ => y.2) := by fun_prop
    have h1 := poly_getD_comp 0 hM (poly_add_comp (poly_mul_comp (poly_div_comp hidx hr) hr) hk)
    have h2 := poly_sub_comp hp (poly_mod_comp (poly_getD_comp 0 hfcs hk) hp)
    exact poly_mod_comp (poly_mul_comp h1 h2) hp
  have hsum := poly_list_sum.comp (poly_map_comp hinner (Automatic.Poly.list_indices.comp hfcs0))
  have hbr2 := poly_mod_comp hsum hp0
  have hbody2 := poly_ite_of_bool (fun q => q.2 % q.1.1.1.2 + 1 < q.1.1.1.2) hcond2 hbr1 hbr2 (fun _ => by simp)
  have hbody1 := poly_ite_of_bool (fun q => q.1.1.1.1 = 0 ∨ q.1.1.1.2 = 0) hcond1 (Automatic.Poly.const 0) hbody2
    (fun _ => by simp)
  have hrng : Automatic.Poly (fun x : ((ℕ × ℕ) × List ℕ) × List ℕ => List.range x.2.length) :=
    Automatic.Poly.list_indices.comp (Automatic.Poly.snd)
  rcases poly_map_comp hbody1 hrng with ⟨P⟩
  exact ⟨P.congr _ fun x => rfl⟩

lemma matMulCompStep_length (p r : ℕ) (fcs M : List ℕ) :
    (matMulCompStep p r fcs M).length = M.length := by
  simp [matMulCompStep]

lemma matMulCompStep_le (p r : ℕ) (fcs M : List ℕ) :
    ∀ v ∈ matMulCompStep p r fcs M, v ≤ p := by
  intro v hv
  simp only [matMulCompStep, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨idx, _, rfl⟩
  split_ifs with h0 h1
  · exact Nat.zero_le _
  · have hp : 0 < p := Nat.pos_of_ne_zero (fun hp0 => h0 (Or.inl hp0))
    exact (Nat.mod_lt _ hp).le
  · have hp : 0 < p := Nat.pos_of_ne_zero (fun hp0 => h0 (Or.inl hp0))
    exact (Nat.mod_lt _ hp).le

def matPowComp (fuel : List ℕ) (p r : ℕ) (fcs : List ℕ) (k : ℕ) : List ℕ :=
  let idM : List ℕ := (rangeFuel fuel (r * r)).map fun idx =>
    if p = 0 ∨ r = 0 then 0 else if idx / r = idx % r then 1 % p else 0
  ((rangeFuel fuel k).foldl
    (fun (st : ((ℕ × ℕ) × List ℕ) × List ℕ) (_ : ℕ) =>
      (st.1, matMulCompStep st.1.1.1 st.1.1.2 st.1.2 st.2))
    (((p, r), fcs), idM)).2

@[fun_prop] lemma poly_matPowComp_comp {α : Type} [Automatic.Coding α]
    {fuel fcs : α → List ℕ} {p r k : α → ℕ}
    (hfuel : Automatic.Poly fuel) (hp : Automatic.Poly p) (hr : Automatic.Poly r)
    (hfcs : Automatic.Poly fcs) (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => matPowComp (fuel x) (p x) (r x) (fcs x) (k x)) := by
  have hstep : Automatic.Poly (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ =>
      (q.1.1, matMulCompStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2)) :=
    (Automatic.Poly.fst.comp Automatic.Poly.fst).pair (poly_matMulCompStep.comp Automatic.Poly.fst)
  have hfold : Automatic.Poly (fun q : List ℕ × (((ℕ × ℕ) × List ℕ) × List ℕ) =>
      q.1.foldl (fun (st : ((ℕ × ℕ) × List ℕ) × List ℕ) (_ : ℕ) =>
        (st.1, matMulCompStep st.1.1.1 st.1.1.2 st.1.2 st.2)) q.2) := by
    refine @poly_foldl_mat_mod ((ℕ × ℕ) × List ℕ) _
      (fun x => (x.1.1, matMulCompStep x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2))
      hstep (fun a => a.1.1) (fun a => by
        change a.1.1.bits.length ≤ (encodePair (encodePair Nat.bits Nat.bits) (encodeList Nat.bits) ((a.1.1, a.1.2), a.2)).length
        have h1 : a.1.1.bits.length ≤ (encodePair Nat.bits Nat.bits (a.1.1, a.1.2)).length := by
          simp only [encodePair_length]; exact le_encPair_left_3 _ _
        have h2 : (encodePair Nat.bits Nat.bits (a.1.1, a.1.2)).length ≤
            (encodePair (encodePair Nat.bits Nat.bits) (encodeList Nat.bits) ((a.1.1, a.1.2), a.2)).length := by
          simp only [encodePair_length]; exact le_encPair_left_3 _ _
        exact h1.trans h2)
      (fun a mat _ => ⟨rfl, matMulCompStep_length _ _ _ _,
        fun v hv => Or.inl (matMulCompStep_le _ _ _ _ v hv)⟩)
  have hid : Automatic.Poly (fun x => (rangeFuel (fuel x) (r x * r x)).map fun idx =>
      if p x = 0 ∨ r x = 0 then 0 else if idx / r x = idx % r x then 1 % p x else 0) := by
    have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
    have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
    have hidx : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
    have hc1 := poly_or_comp (poly_eq_comp hp1 (Automatic.Poly.const 0)) (poly_eq_comp hr1 (Automatic.Poly.const 0))
    have hc2 := poly_eq_comp (poly_div_comp hidx hr1) (poly_mod_comp hidx hr1)
    have hb2 := poly_ite_of_bool (fun q : α × ℕ => q.2 / r q.1 = q.2 % r q.1)
      hc2 (poly_mod_comp (Automatic.Poly.const 1) hp1) (Automatic.Poly.const 0) (fun _ => by simp)
    have hb1 := poly_ite_of_bool (fun q : α × ℕ => p q.1 = 0 ∨ r q.1 = 0)
      hc1 (Automatic.Poly.const 0) hb2 (fun _ => by simp)
    exact poly_map_comp hb1 (poly_rangeFuel_comp hfuel (poly_mul_comp hr hr))
  exact Automatic.Poly.snd.comp (hfold.comp ((poly_rangeFuel_comp hfuel hk).pair
    ((((hp.pair hr).pair hfcs).pair hid))))


lemma sum_map_range_eq_fin (p n : ℕ) (f : ℕ → ℕ) :
    (((List.range n).map f).sum : ZMod p) = ∑ i : Fin n, (f i.val : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

lemma matPowComp_correct (D : FieldData) {F : ℕ} (hF : D.r * D.r ≤ F) (fcs : List ℕ)
    (hfcs_len : fcs.length = D.r)
    (hfcs : ∀ j : Fin D.r, fcs[j.val]? = some (D.f.coeff j.val).val)
    (k : ℕ) (hk : k ≤ F) :
    (matPowComp (List.range F) D.p D.r fcs k).length = D.r * D.r ∧
    ∀ i j : Fin D.r,
      (((matPowComp (List.range F) D.p D.r fcs k)[i.val * D.r + j.val]?.getD 0 : ℕ) : ZMod D.p) =
        ((companionMat D) ^ k) i j := by
  have hp0 : D.p ≠ 0 := D.hp.ne_zero
  have hr0 : D.r ≠ 0 := D.hr.ne'
  have h1 : ∀ t, t ≤ F →
      let M := ((rangeFuel (List.range F) t).foldl
        (fun (st : ((ℕ × ℕ) × List ℕ) × List ℕ) (_ : ℕ) =>
          (st.1, matMulCompStep st.1.1.1 st.1.1.2 st.1.2 st.2))
        (((D.p, D.r), fcs),
          (rangeFuel (List.range F) (D.r * D.r)).map fun idx =>
            if D.p = 0 ∨ D.r = 0 then 0 else if idx / D.r = idx % D.r then 1 % D.p else 0)).2
      M.length = D.r * D.r ∧
      ∀ i j : Fin D.r, (((M[i.val * D.r + j.val]?.getD 0 : ℕ) : ZMod D.p)) = ((companionMat D) ^ t) i j := by
    intro t ht
    rw [rangeFuel_eq ht]
    induction t with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, rangeFuel_eq hF, List.length_map,
        List.length_range, true_and, pow_zero]
      intro i j
      have hij_lt : i.val * D.r + j.val < D.r * D.r := by nlinarith [i.isLt, j.isLt]
      have hdiv : (i.val * D.r + j.val) / D.r = i.val := by
        rw [Nat.mul_comm i.val D.r, Nat.mul_add_div D.hr, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (i.val * D.r + j.val) % D.r = j.val := by
        rw [Nat.mul_comm i.val D.r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      rw [List.getElem?_eq_getElem (by simp [hij_lt]), List.getElem_map, List.getElem_range]
      simp only [hp0, hr0, or_self, ↓reduceIte, hdiv, hmod, Option.getD_some, Matrix.one_apply]
      by_cases heq : i = j
      · subst heq; simp [ZMod.natCast_mod]
      · have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
        simp [hne, heq]
    | succ t ih =>
      obtain ⟨ih_len, ih_val⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set initM := (rangeFuel (List.range F) (D.r * D.r)).map fun idx =>
        if D.p = 0 ∨ D.r = 0 then 0 else if idx / D.r = idx % D.r then 1 % D.p else 0
      set prev := ((List.range t).foldl
        (fun (st : ((ℕ × ℕ) × List ℕ) × List ℕ) (_ : ℕ) =>
          (st.1, matMulCompStep st.1.1.1 st.1.1.2 st.1.2 st.2))
        (((D.p, D.r), fcs), initM)).2
      have hfst : ((List.range t).foldl
          (fun (st : ((ℕ × ℕ) × List ℕ) × List ℕ) (_ : ℕ) =>
            (st.1, matMulCompStep st.1.1.1 st.1.1.2 st.1.2 st.2))
          (((D.p, D.r), fcs), initM)).1 = ((D.p, D.r), fcs) := by
        suffices h : ∀ u : ℕ, ((List.range u).foldl
            (fun (st : ((ℕ × ℕ) × List ℕ) × List ℕ) (_ : ℕ) =>
              (st.1, matMulCompStep st.1.1.1 st.1.1.2 st.1.2 st.2))
            (((D.p, D.r), fcs), initM)).1 = ((D.p, D.r), fcs) from h t
        intro u
        induction u with
        | zero => rfl
        | succ s ihs =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact ihs
      rw [hfst]
      refine ⟨by rw [matMulCompStep_length, ih_len], fun i j => ?_⟩
      have hij_lt : i.val * D.r + j.val < prev.length := by
        rw [ih_len]; nlinarith [i.isLt, j.isLt]
      have hdiv : (i.val * D.r + j.val) / D.r = i.val := by
        rw [Nat.mul_comm i.val D.r, Nat.mul_add_div D.hr, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (i.val * D.r + j.val) % D.r = j.val := by
        rw [Nat.mul_comm i.val D.r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      rw [matMulCompStep, List.getElem?_eq_getElem (by simp [hij_lt]), List.getElem_map,
        List.getElem_range]
      simp only [hp0, hr0, or_self, ↓reduceIte, hdiv, hmod, Option.getD_some, pow_succ,
        Matrix.mul_apply]
      by_cases hj : j.val + 1 < D.r
      · rw [if_pos hj, ZMod.natCast_mod]
        have heq := ih_val i ⟨j.val + 1, hj⟩
        rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
        · have hjne : j.val + 1 ≠ D.r := by omega
          simpa [companionMat, hjne] using heq
        · intro k _ hk
          have hk1 : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
          have hjne : j.val + 1 ≠ D.r := by omega
          simp [companionMat, hk1, hjne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg hj, ZMod.natCast_mod, hfcs_len, sum_map_range_eq_fin]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hkr : k.val ≠ j.val + 1 := by omega
        have hjr : j.val + 1 = D.r := by omega
        rw [ZMod.natCast_mod, Nat.cast_mul, ih_val i k]
        simp only [companionMat, Matrix.of_apply, if_neg hkr, if_pos hjr, zero_add]
        congr 1
        rw [hfcs k, Option.getD_some]
        have hlt_fc : (D.f.coeff k.val).val % D.p = (D.f.coeff k.val).val :=
          Nat.mod_eq_of_lt (ZMod.val_lt _)
        rw [hlt_fc, Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val,
          zero_sub]
  exact h1 k hk


def powModStep (st : ℕ × (ℕ × ℕ × ℕ)) (_ : ℕ) : ℕ × (ℕ × ℕ × ℕ) :=
  let p := st.1
  if p ≤ 1 then st
  else (p,
    (st.2.1 / 2, (st.2.2.1 * st.2.2.1) % p,
      if st.2.1 % 2 = 1 then (st.2.2.2 * st.2.2.1) % p else st.2.2.2))

@[fun_prop] lemma poly_powModStep :
    Automatic.Poly (fun p : (ℕ × (ℕ × ℕ × ℕ)) × ℕ => powModStep p.1 p.2) := by
  unfold powModStep; fun_prop

def powMod (fuel : List ℕ) (p a e : ℕ) : ℕ :=
  if p ≤ 1 then 0
  else (fuel.foldl powModStep (p, (e, a % p, 1))).2.2.2

lemma poly_powMod_fold :
    Automatic.Poly (fun q : List ℕ × (ℕ × (ℕ × ℕ × ℕ)) => q.1.foldl powModStep q.2) := by
  have hinv : ∀ (pre : List ℕ) (p e pw r : ℕ),
      let res := pre.foldl powModStep (p, (e, pw, r))
      res.1 = p ∧ res.2.1 ≤ e ∧ (res.2.2.1 ≤ p ∨ res.2.2.1 = pw) ∧
        (res.2.2.2 ≤ p ∨ res.2.2.2 = r) := by
    intro pre
    induction pre with
    | nil => intro p e pw r; exact ⟨rfl, le_rfl, Or.inr rfl, Or.inr rfl⟩
    | cons hd tl ih =>
      intro p e pw r
      rw [List.foldl_cons]
      by_cases hp : p ≤ 1
      · have hs : powModStep (p, (e, pw, r)) hd = (p, (e, pw, r)) := by
          simp [powModStep, hp]
        rw [hs]
        exact ih p e pw r
      · have hp0 : 0 < p := by omega
        have hs : powModStep (p, (e, pw, r)) hd =
            (p, (e / 2, (pw * pw) % p, if e % 2 = 1 then (r * pw) % p else r)) := by
          simp [powModStep, hp]
        rw [hs]
        obtain ⟨h1, h2, h3, h4⟩ := ih p (e / 2) ((pw * pw) % p) (if e % 2 = 1 then (r * pw) % p else r)
        refine ⟨h1, h2.trans (Nat.div_le_self _ _), ?_, ?_⟩
        · rcases h3 with ha | hb
          · exact Or.inl ha
          · rw [hb]; exact Or.inl (Nat.mod_lt (pw * pw) hp0).le
        · rcases h4 with ha | hb
          · exact Or.inl ha
          · by_cases hodd : e % 2 = 1
            · rw [if_pos hodd] at hb ⊢; rw [hb]; exact Or.inl (Nat.mod_lt (r * pw) hp0).le
            · rw [if_neg hodd] at hb ⊢; exact Or.inr hb
  rcases poly_powModStep with ⟨Pstep⟩
  refine ⟨PolyProgram.listFold Pstep 0 (Polynomial.C 20 * Polynomial.X + Polynomial.C 20) ?_⟩
  intro as x pre suf he
  let L := (encodePair (encodeList Nat.bits) Automatic.enc (as, x)).length
  have hx : (Automatic.enc x).length ≤ L := by
    simp only [L, encodePair_length]; exact le_encPair_right_3 _ _
  have hx1 : x.1.bits.length ≤ L := by
    have h0 : x.1.bits.length ≤ (encodePair Nat.bits (encodePair Nat.bits (encodePair Nat.bits Nat.bits))
        (x.1, (x.2.1, (x.2.2.1, x.2.2.2)))).length := by
      simp only [encodePair_length]; exact le_encPair_left_3 _ _
    exact h0.trans hx
  have hx2_pair : (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (x.2.1, (x.2.2.1, x.2.2.2))).length ≤ L := by
    have h0 : (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (x.2.1, (x.2.2.1, x.2.2.2))).length ≤
        (encodePair Nat.bits (encodePair Nat.bits (encodePair Nat.bits Nat.bits))
          (x.1, (x.2.1, (x.2.2.1, x.2.2.2)))).length := by
      simp only [encodePair_length]; exact le_encPair_right_3 _ _
    exact h0.trans hx
  have hx21 : x.2.1.bits.length ≤ L := by
    have h0 : x.2.1.bits.length ≤
        (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (x.2.1, (x.2.2.1, x.2.2.2))).length := by
      simp only [encodePair_length]; exact le_encPair_left_3 _ _
    exact h0.trans hx2_pair
  have hx22 : (encodePair Nat.bits Nat.bits (x.2.2.1, x.2.2.2)).length ≤ L := by
    have h0 : (encodePair Nat.bits Nat.bits (x.2.2.1, x.2.2.2)).length ≤
        (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (x.2.1, (x.2.2.1, x.2.2.2))).length := by
      simp only [encodePair_length]; exact le_encPair_right_3 _ _
    exact h0.trans hx2_pair
  have hx221 : x.2.2.1.bits.length ≤ L := by
    have h0 : x.2.2.1.bits.length ≤ (encodePair Nat.bits Nat.bits (x.2.2.1, x.2.2.2)).length := by
      simp only [encodePair_length]; exact le_encPair_left_3 _ _
    exact h0.trans hx22
  have hx222 : x.2.2.2.bits.length ≤ L := by
    have h0 : x.2.2.2.bits.length ≤ (encodePair Nat.bits Nat.bits (x.2.2.1, x.2.2.2)).length := by
      simp only [encodePair_length]; exact le_encPair_right_3 _ _
    exact h0.trans hx22
  obtain ⟨h1, h2, h3, h4⟩ := hinv pre x.1 x.2.1 x.2.2.1 x.2.2.2
  have hb1 : (pre.foldl powModStep x).2.1.bits.length ≤ L := (natBits_length_mono h2).trans hx21
  have hb2 : (pre.foldl powModStep x).2.2.1.bits.length ≤ L := by
    rcases h3 with ha | hb
    · exact (natBits_length_mono ha).trans hx1
    · rw [hb]; exact hx221
  have hb3 : (pre.foldl powModStep x).2.2.2.bits.length ≤ L := by
    rcases h4 with ha | hb
    · exact (natBits_length_mono ha).trans hx1
    · rw [hb]; exact hx222
  have htot : (Automatic.enc (pre.foldl powModStep x)).length =
      2 * (pre.foldl powModStep x).1.bits.length + 1 +
        (2 * (pre.foldl powModStep x).2.1.bits.length + 1 +
          (2 * (pre.foldl powModStep x).2.2.1.bits.length + 1 +
            (pre.foldl powModStep x).2.2.2.bits.length)) := by
    change (encodePair Nat.bits (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) _).length = _
    simp only [encodePair_length]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  change (Automatic.enc (pre.foldl powModStep x)).length ≤ 20 * L + 20
  rw [htot, h1]
  omega

@[fun_prop] lemma poly_powMod_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {p a e : α → ℕ}
    (hf : Automatic.Poly fuel) (hp : Automatic.Poly p)
    (ha : Automatic.Poly a) (he : Automatic.Poly e) :
    Automatic.Poly (fun x => powMod (fuel x) (p x) (a x) (e x)) := by
  have hfold : Automatic.Poly (fun x => (fuel x).foldl powModStep (p x, (e x, a x % p x, 1))) :=
    poly_powMod_fold.comp (hf.pair (hp.pair (he.pair ((poly_natMod.comp (ha.pair hp)).pair (Automatic.Poly.const 1)))))
  have hsnd : Automatic.Poly (fun x => ((fuel x).foldl powModStep (p x, (e x, a x % p x, 1))).2.2.2) :=
    Automatic.Poly.snd.comp (Automatic.Poly.snd.comp (Automatic.Poly.snd.comp hfold))
  unfold powMod
  exact poly_ite_of_bool (fun x => p x ≤ 1)
    (poly_le_comp hp (Automatic.Poly.const 1)) (Automatic.Poly.const 0) hsnd
    (fun _ => by simp)

lemma powMod_correct (p a e : ℕ) (hp : 1 < p) (fuel : List ℕ) (hf : e.bits.length ≤ fuel.length) :
    powMod fuel p a e = (a ^ e) % p := by
  have hp0 : 0 < p := by omega
  have hstep : ∀ (l : List ℕ) (e0 pw0 r0 : ℕ),
      let res := l.foldl powModStep (p, (e0, pw0, r0))
      res.1 = p ∧ res.2.1 = e0 / 2 ^ l.length ∧
      (res.2.2.2 * res.2.2.1 ^ (e0 / 2 ^ l.length)) % p = (r0 * pw0 ^ e0) % p ∧
      (r0 < p → res.2.2.2 < p) := by
    intro l
    induction l with
    | nil => intro e0 pw0 r0; simp
    | cons hd tl ih =>
      intro e0 pw0 r0
      rw [List.foldl_cons]
      have hs : powModStep (p, (e0, pw0, r0)) hd =
          (p, (e0 / 2, (pw0 * pw0) % p, if e0 % 2 = 1 then (r0 * pw0) % p else r0)) := by
        simp [powModStep, show ¬ (p ≤ 1) by omega]
      rw [hs]
      obtain ⟨h1, h2, h3, h4⟩ := ih (e0 / 2) ((pw0 * pw0) % p) (if e0 % 2 = 1 then (r0 * pw0) % p else r0)
      have hdiv : (e0 / 2) / 2 ^ tl.length = e0 / 2 ^ (tl.length + 1) := by
        rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ tl.length = 2 ^ (tl.length + 1) by ring]
      refine ⟨h1, by rw [List.length_cons, h2, hdiv], ?_, ?_⟩
      · rw [List.length_cons, ← hdiv, h3]
        have he0 : e0 = 2 * (e0 / 2) + e0 % 2 := (Nat.div_add_mod e0 2).symm
        by_cases hodd : e0 % 2 = 1
        · rw [if_pos hodd]
          have hmod1 : ((r0 * pw0) % p * ((pw0 * pw0) % p) ^ (e0 / 2)) % p =
              ((r0 * pw0) * (pw0 ^ 2) ^ (e0 / 2)) % p := by
            rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
              show pw0 * pw0 = pw0 ^ 2 by ring]
          rw [hmod1]
          congr 1
          conv_rhs => rw [he0, hodd, pow_add, pow_mul, pow_one]
          ring
        · have heven : e0 % 2 = 0 := by omega
          rw [if_neg hodd]
          have hmod0 : (r0 * ((pw0 * pw0) % p) ^ (e0 / 2)) % p = (r0 * (pw0 ^ 2) ^ (e0 / 2)) % p := by
            rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
              show pw0 * pw0 = pw0 ^ 2 by ring]
          rw [hmod0]
          congr 1
          conv_rhs => rw [he0, heven, add_zero, pow_mul]
      · intro hr0
        apply h4
        split_ifs
        · exact Nat.mod_lt _ hp0
        · exact hr0
  unfold powMod
  rw [if_neg (by omega)]
  obtain ⟨_, hdiv, hmod, hlt⟩ := hstep fuel e (a % p) 1
  have he_lt : e < 2 ^ fuel.length :=
    lt_of_lt_of_le (natBits_length_le_iff.mp le_rfl) (Nat.pow_le_pow_right (by decide) hf)
  have hzero : e / 2 ^ fuel.length = 0 := Nat.div_eq_of_lt he_lt
  rw [hzero, pow_zero, mul_one] at hmod
  have hlt1 : (fuel.foldl powModStep (p, (e, a % p, 1))).2.2.2 < p := hlt hp
  rw [Nat.mod_eq_of_lt hlt1] at hmod
  rw [hmod, one_mul, ← Nat.pow_mod]

lemma zmod_inv_eq_pow_sub_two (D : FieldData) (x : ZMod D.p) (hx : x ≠ 0) :
    x⁻¹ = x ^ (D.p - 2) := by
  have : Fact D.p.Prime := ⟨D.hp⟩
  have hfermat : x ^ (D.p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have hsub : D.p - 1 = (D.p - 2) + 1 := by have := D.hp.two_le; omega
  rw [hsub, pow_succ] at hfermat
  calc x⁻¹ = (x ^ (D.p - 2) * x) * x⁻¹ := by rw [hfermat, one_mul]
    _ = x ^ (D.p - 2) * (x * x⁻¹) := by ring
    _ = x ^ (D.p - 2) := by rw [mul_inv_cancel₀ hx, mul_one]

def gjSwap (p r c piv : ℕ) (S : List ℕ) : List ℕ :=
  (List.range S.length).map fun idx =>
    let w := 2 * r
    let i := idx / w
    let j := idx % w
    let i' := if i = c then piv else if i = piv then c else i
    if p = 0 ∨ r = 0 then 0 else (S[i' * w + j]?.getD 0) % p

def gjScale (p r c inv : ℕ) (S : List ℕ) : List ℕ :=
  (List.range S.length).map fun idx =>
    let i := idx / (2 * r)
    let v := S[idx]?.getD 0
    if p = 0 ∨ r = 0 then 0 else if i = c then (v * inv) % p else v % p

def gjElim (p r c : ℕ) (S : List ℕ) : List ℕ :=
  (List.range S.length).map fun idx =>
    let w := 2 * r
    let i := idx / w
    let j := idx % w
    let v := S[idx]?.getD 0
    let vc := S[c * w + j]?.getD 0
    let fac := S[i * w + c]?.getD 0
    if p = 0 ∨ r = 0 then 0 else if i = c then v % p else (v + (p - (fac * vc) % p)) % p

@[fun_prop] lemma poly_gjSwap_comp {α : Type} [Automatic.Coding α]
    {p r c piv : α → ℕ} {S : α → List ℕ}
    (hp : Automatic.Poly p) (hr : Automatic.Poly r) (hc : Automatic.Poly c)
    (hpiv : Automatic.Poly piv) (hS : Automatic.Poly S) :
    Automatic.Poly (fun x => gjSwap (p x) (r x) (c x) (piv x) (S x)) := by
  have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hc1 := hc.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hpiv1 := hpiv.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hS1 := hS.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hidx : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hw := poly_mul_comp (Automatic.Poly.const 2) hr1
  have hi := poly_div_comp hidx hw
  have hj := poly_mod_comp hidx hw
  have hi' := poly_ite_of_bool (fun q => q.2 / (2 * r q.1) = c q.1) (poly_eq_comp hi hc1) hpiv1
    (poly_ite_of_bool (fun q => q.2 / (2 * r q.1) = piv q.1) (poly_eq_comp hi hpiv1) hc1 hi (fun _ => by simp))
    (fun _ => by simp)
  have hval := poly_mod_comp (poly_getD_comp 0 hS1 (poly_add_comp (poly_mul_comp hi' hw) hj)) hp1
  have hcond := poly_or_comp (poly_eq_comp hp1 (Automatic.Poly.const 0)) (poly_eq_comp hr1 (Automatic.Poly.const 0))
  have hbody := poly_ite_of_bool (fun q => p q.1 = 0 ∨ r q.1 = 0) hcond (Automatic.Poly.const 0) hval
    (fun _ => by simp)
  exact poly_map_comp hbody (Automatic.Poly.list_indices.comp hS)

@[fun_prop] lemma poly_gjScale_comp {α : Type} [Automatic.Coding α]
    {p r c inv : α → ℕ} {S : α → List ℕ}
    (hp : Automatic.Poly p) (hr : Automatic.Poly r) (hc : Automatic.Poly c)
    (hinv : Automatic.Poly inv) (hS : Automatic.Poly S) :
    Automatic.Poly (fun x => gjScale (p x) (r x) (c x) (inv x) (S x)) := by
  have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hc1 := hc.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hinv1 := hinv.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hS1 := hS.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hidx : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hi := poly_div_comp hidx (poly_mul_comp (Automatic.Poly.const 2) hr1)
  have hv := poly_getD_comp 0 hS1 hidx
  have hbr := poly_ite_of_bool (fun q => q.2 / (2 * r q.1) = c q.1) (poly_eq_comp hi hc1)
    (poly_mod_comp (poly_mul_comp hv hinv1) hp1) (poly_mod_comp hv hp1) (fun _ => by simp)
  have hcond := poly_or_comp (poly_eq_comp hp1 (Automatic.Poly.const 0)) (poly_eq_comp hr1 (Automatic.Poly.const 0))
  have hbody := poly_ite_of_bool (fun q => p q.1 = 0 ∨ r q.1 = 0) hcond (Automatic.Poly.const 0) hbr
    (fun _ => by simp)
  exact poly_map_comp hbody (Automatic.Poly.list_indices.comp hS)

@[fun_prop] lemma poly_gjElim_comp {α : Type} [Automatic.Coding α]
    {p r c : α → ℕ} {S : α → List ℕ}
    (hp : Automatic.Poly p) (hr : Automatic.Poly r) (hc : Automatic.Poly c) (hS : Automatic.Poly S) :
    Automatic.Poly (fun x => gjElim (p x) (r x) (c x) (S x)) := by
  have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hc1 := hc.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hS1 := hS.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hidx : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hw := poly_mul_comp (Automatic.Poly.const 2) hr1
  have hi := poly_div_comp hidx hw
  have hj := poly_mod_comp hidx hw
  have hv := poly_getD_comp 0 hS1 hidx
  have hvc := poly_getD_comp 0 hS1 (poly_add_comp (poly_mul_comp hc1 hw) hj)
  have hfac := poly_getD_comp 0 hS1 (poly_add_comp (poly_mul_comp hi hw) hc1)
  have helim := poly_mod_comp (poly_add_comp hv (poly_sub_comp hp1 (poly_mod_comp (poly_mul_comp hfac hvc) hp1))) hp1
  have hbr := poly_ite_of_bool (fun q => q.2 / (2 * r q.1) = c q.1) (poly_eq_comp hi hc1)
    (poly_mod_comp hv hp1) helim (fun _ => by simp)
  have hcond := poly_or_comp (poly_eq_comp hp1 (Automatic.Poly.const 0)) (poly_eq_comp hr1 (Automatic.Poly.const 0))
  have hbody := poly_ite_of_bool (fun q => p q.1 = 0 ∨ r q.1 = 0) hcond (Automatic.Poly.const 0) hbr
    (fun _ => by simp)
  exact poly_map_comp hbody (Automatic.Poly.list_indices.comp hS)

def gjPivot (r c : ℕ) (S : List ℕ) : ℕ :=
  ((List.range S.length).filter
    (fun i => decide (c ≤ i) && decide (i < r) && decide (0 < S[i * (2 * r) + c]?.getD 0))).head?.getD c

@[fun_prop] lemma poly_gjPivot_comp {α : Type} [Automatic.Coding α]
    {r c : α → ℕ} {S : α → List ℕ}
    (hr : Automatic.Poly r) (hc : Automatic.Poly c) (hS : Automatic.Poly S) :
    Automatic.Poly (fun x => gjPivot (r x) (c x) (S x)) := by
  have hbase : Automatic.Poly (fun q : (ℕ × ℕ) × List ℕ => gjPivot q.1.1 q.1.2 q.2) := by
    have hr1 : Automatic.Poly (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1) := by fun_prop
    have hc1 : Automatic.Poly (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.2) := by fun_prop
    have hS1 : Automatic.Poly (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.2) := by fun_prop
    have hi : Automatic.Poly (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.2) := Automatic.Poly.snd
    have hc0 : Automatic.Poly (fun q : (ℕ × ℕ) × List ℕ => q.1.2) := by fun_prop
    have hS0 : Automatic.Poly (fun q : (ℕ × ℕ) × List ℕ => q.2) := by fun_prop
    have hent := poly_getD_comp 0 hS1
      (poly_add_comp (poly_mul_comp hi (poly_mul_comp (Automatic.Poly.const 2) hr1)) hc1)
    have hpred := poly_and_comp (poly_and_comp (poly_le_comp hc1 hi) (poly_lt_comp hi hr1))
      (poly_lt_comp (Automatic.Poly.const 0) hent)
    have hfilt := poly_filter_comp hpred (Automatic.Poly.list_indices.comp hS0)
    rcases Automatic.Poly.ite (Automatic.Poly.list_empty.comp hfilt) hc0
      (poly_getD_comp 0 hfilt (Automatic.Poly.const 0)) with ⟨P⟩
    refine ⟨P.congr _ fun x => ?_⟩
    dsimp only [gjPivot]
    cases ((List.range x.2.length).filter _) <;> rfl
  exact hbase.comp ((hr.pair hc).pair hS)

def gjStep (st : ((ℕ × ℕ) × List ℕ) × List ℕ) (c : ℕ) : ((ℕ × ℕ) × List ℕ) × List ℕ :=
  let p := st.1.1.1
  let r := st.1.1.2
  let fuel := st.1.2
  let S := st.2
  if p ≤ 1 ∨ r = 0 ∨ ¬ (S.length = 2 * r * r) ∨ r ≤ c then (st.1, S)
  else
    let piv := gjPivot r c S
    let S1 := gjSwap p r c piv S
    let inv := powMod fuel p (S1[c * (2 * r) + c]?.getD 0) (p - 2)
    let S2 := gjScale p r c inv S1
    (st.1, gjElim p r c S2)

@[fun_prop] lemma poly_gjStep :
    Automatic.Poly (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => gjStep x.1 x.2) := by
  have hp : Automatic.Poly (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => x.1.1.1.1) := by fun_prop
  have hr : Automatic.Poly (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => x.1.1.1.2) := by fun_prop
  have hfuel : Automatic.Poly (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => x.1.1.2) := by fun_prop
  have hS : Automatic.Poly (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => x.1.2) := by fun_prop
  have hc : Automatic.Poly (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => x.2) := by fun_prop
  have hpiv := poly_gjPivot_comp hr hc hS
  have hS1 := poly_gjSwap_comp hp hr hc hpiv hS
  have hcc := poly_getD_comp 0 hS1 (poly_add_comp (poly_mul_comp hc (poly_mul_comp (Automatic.Poly.const 2) hr)) hc)
  have hinv := poly_powMod_comp hfuel hp hcc (poly_sub_comp hp (Automatic.Poly.const 2))
  have hS2 := poly_gjScale_comp hp hr hc hinv hS1
  have hS3 := poly_gjElim_comp hp hr hc hS2
  have hcond : Automatic.Poly (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ =>
      decide (x.1.1.1.1 ≤ 1) || decide (x.1.1.1.2 = 0) ||
        !decide (x.1.2.length = 2 * x.1.1.1.2 * x.1.1.1.2) || decide (x.1.1.1.2 ≤ x.2)) := by
    fun_prop
  exact poly_ite_of_bool
    (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ =>
      x.1.1.1.1 ≤ 1 ∨ x.1.1.1.2 = 0 ∨ ¬ (x.1.2.length = 2 * x.1.1.1.2 * x.1.1.1.2) ∨ x.1.1.1.2 ≤ x.2)
    hcond
    (by fun_prop : Automatic.Poly (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => (x.1.1, x.1.2)))
    ((by fun_prop : Automatic.Poly (fun x : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => x.1.1)).pair hS3)
    (fun x => by
      by_cases h1 : x.1.1.1.1 ≤ 1 <;> by_cases h2 : x.1.1.1.2 = 0 <;>
        by_cases h3 : x.1.2.length = 2 * x.1.1.1.2 * x.1.1.1.2 <;>
        by_cases h4 : x.1.1.1.2 ≤ x.2 <;> simp [h1, h2, h3, h4])

def gaussJordanInv (fuel : List ℕ) (p r : ℕ) (T_raw : List ℕ) : List ℕ :=
  let aug0 : List ℕ := (rangeFuel fuel (2 * r * r)).map fun idx =>
    let w := 2 * r
    let i := idx / w
    let j := idx % w
    if p ≤ 1 ∨ r = 0 then 0
    else if j < r then (T_raw[i * r + j]?.getD 0) % p
    else if i + r = j then 1 % p else 0
  let Sfin := ((rangeFuel fuel r).foldl gjStep (((p, r), fuel), aug0)).2
  (rangeFuel fuel (r * r)).map fun idx =>
    let i := idx / r
    let j := idx % r
    if p ≤ 1 ∨ r = 0 then 0 else (Sfin[i * (2 * r) + (r + j)]?.getD 0) % p

@[fun_prop] lemma poly_gaussJordanInv_comp {α : Type} [Automatic.Coding α]
    {fuel T_raw : α → List ℕ} {p r : α → ℕ}
    (hf : Automatic.Poly fuel) (hp : Automatic.Poly p) (hr : Automatic.Poly r)
    (hT : Automatic.Poly T_raw) :
    Automatic.Poly (fun x => gaussJordanInv (fuel x) (p x) (r x) (T_raw x)) := by
  have hfold : Automatic.Poly (fun q : List ℕ × (((ℕ × ℕ) × List ℕ) × List ℕ) =>
      q.1.foldl gjStep q.2) := by
    refine @poly_foldl_mat_mod ((ℕ × ℕ) × List ℕ) _ (fun x => gjStep x.1 x.2) poly_gjStep (fun a => a.1.1)
      (fun a => by
        change a.1.1.bits.length ≤
            (encodePair (encodePair Nat.bits Nat.bits) (encodeList Nat.bits) ((a.1.1, a.1.2), a.2)).length
        have h1 : a.1.1.bits.length ≤ (encodePair Nat.bits Nat.bits (a.1.1, a.1.2)).length := by
          simp only [encodePair_length]; exact le_encPair_left_3 _ _
        have h2 : (encodePair Nat.bits Nat.bits (a.1.1, a.1.2)).length ≤
            (encodePair (encodePair Nat.bits Nat.bits) (encodeList Nat.bits) ((a.1.1, a.1.2), a.2)).length := by
          simp only [encodePair_length]; exact le_encPair_left_3 _ _
        exact h1.trans h2)
      (fun a mat c => by
        dsimp only [gjStep]
        by_cases h : a.1.1 ≤ 1 ∨ a.1.2 = 0 ∨ ¬ (mat.length = 2 * a.1.2 * a.1.2) ∨ a.1.2 ≤ c
        · simp [h]; exact fun _ hv => Or.inr hv
        · rw [if_neg h]
          push_neg at h
          have hp0 : 0 < a.1.1 := by omega
          refine ⟨rfl, by simp [gjElim, gjScale, gjSwap], fun v hv => Or.inl ?_⟩
          simp only [gjElim, List.mem_map, List.mem_range] at hv
          rcases hv with ⟨idx, _, rfl⟩
          split_ifs with h0 h1
          · exact Nat.zero_le _
          · exact (Nat.mod_lt _ hp0).le
          · exact (Nat.mod_lt _ hp0).le)
  have haug : Automatic.Poly (fun x =>
      (rangeFuel (fuel x) (2 * r x * r x)).map fun idx =>
        if p x ≤ 1 ∨ r x = 0 then 0
        else if idx % (2 * r x) < r x then ((T_raw x)[idx / (2 * r x) * r x + idx % (2 * r x)]?.getD 0) % p x
        else if idx / (2 * r x) + r x = idx % (2 * r x) then 1 % p x else 0) := by
    have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
    have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
    have hT1 := hT.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
    have hidx : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
    have hw := poly_mul_comp (Automatic.Poly.const 2) hr1
    have hi := poly_div_comp hidx hw
    have hj := poly_mod_comp hidx hw
    have hbr2 := poly_ite_of_bool (fun q => q.2 / (2 * r q.1) + r q.1 = q.2 % (2 * r q.1))
      (poly_eq_comp (poly_add_comp hi hr1) hj)
      (poly_mod_comp (Automatic.Poly.const 1) hp1) (Automatic.Poly.const 0) (fun _ => by simp)
    have hbr1 := poly_ite_of_bool (fun q => q.2 % (2 * r q.1) < r q.1)
      (poly_lt_comp hj hr1)
      (poly_mod_comp (poly_getD_comp 0 hT1 (poly_add_comp (poly_mul_comp hi hr1) hj)) hp1)
      hbr2 (fun _ => by simp)
    have hcond := poly_or_comp (poly_le_comp hp1 (Automatic.Poly.const 1)) (poly_eq_comp hr1 (Automatic.Poly.const 0))
    have hbody := poly_ite_of_bool (fun q => p q.1 ≤ 1 ∨ r q.1 = 0)
      hcond (Automatic.Poly.const 0) hbr1 (fun _ => by simp)
    exact poly_map_comp hbody (poly_rangeFuel_comp hf (poly_mul_comp (poly_mul_comp (Automatic.Poly.const 2) hr) hr))
  have hSfin := Automatic.Poly.snd.comp (hfold.comp ((poly_rangeFuel_comp hf hr).pair
    ((((hp.pair hr).pair hf).pair haug))))
  have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hSfin1 := hSfin.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hidx : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hi := poly_div_comp hidx hr1
  have hj := poly_mod_comp hidx hr1
  have hent := poly_mod_comp (poly_getD_comp 0 hSfin1
    (poly_add_comp (poly_mul_comp hi (poly_mul_comp (Automatic.Poly.const 2) hr1)) (poly_add_comp hr1 hj))) hp1
  have hcond := poly_or_comp (poly_le_comp hp1 (Automatic.Poly.const 1)) (poly_eq_comp hr1 (Automatic.Poly.const 0))
  have hbody := poly_ite_of_bool (fun q => p q.1 ≤ 1 ∨ r q.1 = 0)
    hcond (Automatic.Poly.const 0) hent (fun _ => by simp)
  exact poly_map_comp hbody (poly_rangeFuel_comp hf (poly_mul_comp hr hr))


lemma encData_parseAllBins_ext (D : FieldData) (tail : List Bool) :
    parseAllBins (D.encData ++ tail) =
      D.p :: D.r ::
        (((List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++
          ((List.range D.r).map fun l => D.digit (D.F.coeff 0) l) ++
          ((List.range D.r).map fun l => D.digit (D.F.coeff 1) l) ++
          ((List.range D.r).map fun l => D.digit (D.F.coeff 2) l) ++
          parseAllBins ((List.range 2).flatMap (fun j =>
            (List.range D.r).flatMap (fun l =>
              encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff j) l))) ++ tail)) := by
  have hr3 : List.range 3 = [0, 1, 2] := by decide
  unfold FieldData.encData
  rw [hr3]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [show (List.range (D.r + 1)).flatMap (fun j => encBin (D.f.coeff j).val) =
      ((List.range (D.r + 1)).map (fun j => (D.f.coeff j).val)).flatMap encBin from by
        simp [List.flatMap_map],
    show (List.range D.r).flatMap (fun l => encBin (D.digit (D.F.coeff 0) l)) =
      ((List.range D.r).map (fun l => D.digit (D.F.coeff 0) l)).flatMap encBin from by
        simp [List.flatMap_map],
    show (List.range D.r).flatMap (fun l => encBin (D.digit (D.F.coeff 1) l)) =
      ((List.range D.r).map (fun l => D.digit (D.F.coeff 1) l)).flatMap encBin from by
        simp [List.flatMap_map],
    show (List.range D.r).flatMap (fun l => encBin (D.digit (D.F.coeff 2) l)) =
      ((List.range D.r).map (fun l => D.digit (D.F.coeff 2) l)).flatMap encBin from by
        simp [List.flatMap_map]]
  rw [parseAllBins_encBin_append, parseAllBins_encBin_append,
    parseAllBins_flatMap_encBin, parseAllBins_flatMap_encBin,
    parseAllBins_flatMap_encBin, parseAllBins_flatMap_encBin]

lemma parseAllBins_F0 (D : FieldData) (tail : List Bool) {l : ℕ} (hl : l < D.r) :
    (parseAllBins (D.encData ++ tail))[3 + D.r + l]? = some (D.digit (D.F.coeff 0) l) := by
  rw [encData_parseAllBins_ext]
  simp only [List.append_assoc]
  have h0 : 3 + D.r + l = (D.r + 1 + l) + 1 + 1 := by omega
  rw [h0, List.getElem?_cons_succ, List.getElem?_cons_succ]
  have hlen1 : ((List.range (D.r + 1)).map fun j => (D.f.coeff j).val).length = D.r + 1 := by simp
  rw [List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hl])]
  simp [hl]

lemma parseAllBins_F1 (D : FieldData) (tail : List Bool) {l : ℕ} (hl : l < D.r) :
    (parseAllBins (D.encData ++ tail))[3 + 2 * D.r + l]? = some (D.digit (D.F.coeff 1) l) := by
  rw [encData_parseAllBins_ext]
  simp only [List.append_assoc]
  have h0 : 3 + 2 * D.r + l = (D.r + 1 + D.r + l) + 1 + 1 := by omega
  rw [h0, List.getElem?_cons_succ, List.getElem?_cons_succ]
  have hlen1 : ((List.range (D.r + 1)).map fun j => (D.f.coeff j).val).length = D.r + 1 := by simp
  have hlen2 : ((List.range D.r).map fun l => D.digit (D.F.coeff 0) l).length = D.r := by simp
  rw [List.getElem?_append_right (by omega), hlen1]
  have hsub1 : D.r + 1 + D.r + l - (D.r + 1) = D.r + l := by omega
  rw [hsub1, List.getElem?_append_right (by omega), hlen2, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hl])]
  simp [hl]

def linCombComp (fuel : List ℕ) (p r : ℕ) (fcs cs : List ℕ) : List ℕ :=
  (rangeFuel fuel (r * r)).map fun idx =>
    if p = 0 ∨ r = 0 then 0
    else ((rangeFuel fuel r).map (fun k =>
      (cs[k]?.getD 0) * ((matPowComp fuel p r fcs k)[idx]?.getD 0))).sum % p

@[fun_prop] lemma poly_linCombComp_comp {α : Type} [Automatic.Coding α]
    {fuel fcs cs : α → List ℕ} {p r : α → ℕ}
    (hfuel : Automatic.Poly fuel) (hp : Automatic.Poly p) (hr : Automatic.Poly r)
    (hfcs : Automatic.Poly fcs) (hcs : Automatic.Poly cs) :
    Automatic.Poly (fun x => linCombComp (fuel x) (p x) (r x) (fcs x) (cs x)) := by
  have hfuel1 := hfuel.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hfcs1 := hfcs.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hcs1 := hcs.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hidx1 : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hfuel2 := hfuel1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hp2 := hp1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hr2 := hr1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hfcs2 := hfcs1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hcs2 := hcs1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hidx2 := hidx1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hk2 : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.2) := Automatic.Poly.snd
  have hM := poly_matPowComp_comp hfuel2 hp2 hr2 hfcs2 hk2
  have hterm := poly_mul_comp (poly_getD_comp 0 hcs2 hk2) (poly_getD_comp 0 hM hidx2)
  have hsum := poly_list_sum.comp (poly_map_comp hterm (poly_rangeFuel_comp hfuel1 hr1))
  have hbr := poly_mod_comp hsum hp1
  have hc1 := poly_or_comp (poly_eq_comp hp1 (Automatic.Poly.const 0)) (poly_eq_comp hr1 (Automatic.Poly.const 0))
  have hbody := poly_ite_of_bool (fun q : α × ℕ => p q.1 = 0 ∨ r q.1 = 0)
    hc1 (Automatic.Poly.const 0) hbr (fun _ => by simp)
  rcases poly_map_comp hbody (poly_rangeFuel_comp hfuel (poly_mul_comp hr hr)) with ⟨P⟩
  exact ⟨P.congr _ fun x => rfl⟩

lemma linCombComp_correct (D : FieldData) {F : ℕ} (hF : D.r * D.r ≤ F)
    (fcs cs : List ℕ) (hfcs_len : fcs.length = D.r)
    (hfcs : ∀ j : Fin D.r, fcs[j.val]? = some (D.f.coeff j.val).val)
    (a : D.Fq) (hcs : ∀ k : Fin D.r, cs[k.val]? = some ((fqBasis D).repr a k).val) :
    (linCombComp (List.range F) D.p D.r fcs cs).length = D.r * D.r ∧
    ∀ i j : Fin D.r,
      (((linCombComp (List.range F) D.p D.r fcs cs)[i.val * D.r + j.val]?.getD 0 : ℕ) : ZMod D.p) =
        mulMatFq D a i j := by
  have hp0 : D.p ≠ 0 := D.hp.ne_zero
  have hr0 : D.r ≠ 0 := D.hr.ne'
  have hrF : D.r ≤ F := by nlinarith [D.hr]
  refine ⟨by simp [linCombComp, rangeFuel_eq hF], ?_⟩
  intro i j
  have hij : i.val * D.r + j.val < D.r * D.r := by nlinarith [i.isLt, j.isLt]
  rw [linCombComp, rangeFuel_eq hF, List.getElem?_eq_getElem (by simp [hij]),
    List.getElem_map, List.getElem_range, Option.getD_some, if_neg (by omega),
    rangeFuel_eq hrF, ZMod.natCast_mod, sum_map_range_eq_fin]
  simp only [mulMatFq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow := (matPowComp_correct D hF fcs hfcs_len hfcs k.val (by omega)).2 i j
  rw [Nat.cast_mul, hpow, hcs k, Option.getD_some, ZMod.natCast_zmod_val]

def matMulMod (fuel : List ℕ) (p r : ℕ) (A B : List ℕ) : List ℕ :=
  (rangeFuel fuel (r * r)).map fun idx =>
    let i := idx / r
    let j := idx % r
    if p = 0 ∨ r = 0 then 0
    else ((rangeFuel fuel r).map (fun k => (A[i * r + k]?.getD 0) * (B[k * r + j]?.getD 0))).sum % p

@[fun_prop] lemma poly_matMulMod_comp {α : Type} [Automatic.Coding α]
    {fuel A B : α → List ℕ} {p r : α → ℕ}
    (hfuel : Automatic.Poly fuel) (hp : Automatic.Poly p) (hr : Automatic.Poly r)
    (hA : Automatic.Poly A) (hB : Automatic.Poly B) :
    Automatic.Poly (fun x => matMulMod (fuel x) (p x) (r x) (A x) (B x)) := by
  have hfuel1 := hfuel.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hA1 := hA.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hB1 := hB.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hidx1 : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hr2 := hr1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hA2 := hA1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hB2 := hB1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hidx2 := hidx1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.1))
  have hk2 : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.2) := Automatic.Poly.snd
  have hi2 := poly_div_comp hidx2 hr2
  have hj2 := poly_mod_comp hidx2 hr2
  have hterm := poly_mul_comp
    (poly_getD_comp 0 hA2 (poly_add_comp (poly_mul_comp hi2 hr2) hk2))
    (poly_getD_comp 0 hB2 (poly_add_comp (poly_mul_comp hk2 hr2) hj2))
  have hsum := poly_list_sum.comp (poly_map_comp hterm (poly_rangeFuel_comp hfuel1 hr1))
  have hbr := poly_mod_comp hsum hp1
  have hc1 := poly_or_comp (poly_eq_comp hp1 (Automatic.Poly.const 0)) (poly_eq_comp hr1 (Automatic.Poly.const 0))
  have hbody := poly_ite_of_bool (fun q : α × ℕ => p q.1 = 0 ∨ r q.1 = 0)
    hc1 (Automatic.Poly.const 0) hbr (fun _ => by simp)
  rcases poly_map_comp hbody (poly_rangeFuel_comp hfuel (poly_mul_comp hr hr)) with ⟨P⟩
  exact ⟨P.congr _ fun x => rfl⟩

lemma matMulMod_correct (D : FieldData) {F : ℕ} (hF : D.r * D.r ≤ F)
    (A B : List ℕ) (AM BM : Matrix (Fin D.r) (Fin D.r) (ZMod D.p))
    (hA : ∀ i j : Fin D.r, ((A[i.val * D.r + j.val]?.getD 0 : ℕ) : ZMod D.p) = AM i j)
    (hB : ∀ i j : Fin D.r, ((B[i.val * D.r + j.val]?.getD 0 : ℕ) : ZMod D.p) = BM i j) :
    (matMulMod (List.range F) D.p D.r A B).length = D.r * D.r ∧
    ∀ i j : Fin D.r,
      (((matMulMod (List.range F) D.p D.r A B)[i.val * D.r + j.val]?.getD 0 : ℕ) : ZMod D.p) =
        (AM * BM) i j := by
  have hp0 : D.p ≠ 0 := D.hp.ne_zero
  have hr0 : D.r ≠ 0 := D.hr.ne'
  have hrF : D.r ≤ F := by nlinarith [D.hr]
  refine ⟨by simp [matMulMod, rangeFuel_eq hF], ?_⟩
  intro i j
  have hij : i.val * D.r + j.val < D.r * D.r := by nlinarith [i.isLt, j.isLt]
  have hdiv : (i.val * D.r + j.val) / D.r = i.val := by
    rw [Nat.mul_comm i.val D.r, Nat.mul_add_div D.hr, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * D.r + j.val) % D.r = j.val := by
    rw [Nat.mul_comm i.val D.r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [matMulMod, rangeFuel_eq hF, List.getElem?_eq_getElem (by simp [hij]),
    List.getElem_map, List.getElem_range, Option.getD_some, if_neg (by omega),
    hdiv, hmod, rangeFuel_eq hrF, ZMod.natCast_mod, sum_map_range_eq_fin, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, hA i k, hB k j]

def G2Raw (fuel : List ℕ) (p r : ℕ) (fcs F0s F1s : List ℕ) : List ℕ :=
  let A0 := linCombComp fuel p r fcs F0s
  let A1 := linCombComp fuel p r fcs F1s
  let A1sq := matMulMod fuel p r A1 A1
  (rangeFuel fuel (4 * r * r)).map fun idx =>
    let w := 2 * r
    let i := idx / w
    let j := idx % w
    let bi := i / r
    let bj := j / r
    let ii := i % r
    let jj := j % r
    let e0 := (A0[ii * r + jj]?.getD 0) % p
    let e1 := (A1[ii * r + jj]?.getD 0) % p
    let esq := (A1sq[ii * r + jj]?.getD 0) % p
    if p = 0 ∨ r = 0 then 0
    else if bi = 0 ∧ bj = 0 then (if ii = jj then 2 % p else 0)
    else if bi = 1 ∧ bj = 1 then (esq + 2 * (p - e0)) % p
    else (p - e1) % p

@[fun_prop] lemma poly_G2Raw_comp {α : Type} [Automatic.Coding α]
    {fuel fcs F0s F1s : α → List ℕ} {p r : α → ℕ}
    (hfuel : Automatic.Poly fuel) (hp : Automatic.Poly p) (hr : Automatic.Poly r)
    (hfcs : Automatic.Poly fcs) (hF0s : Automatic.Poly F0s) (hF1s : Automatic.Poly F1s) :
    Automatic.Poly (fun x => G2Raw (fuel x) (p x) (r x) (fcs x) (F0s x) (F1s x)) := by
  have hA0 := poly_linCombComp_comp hfuel hp hr hfcs hF0s
  have hA1 := poly_linCombComp_comp hfuel hp hr hfcs hF1s
  have hA1sq := poly_matMulMod_comp hfuel hp hr hA1 hA1
  have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hA0_1 := hA0.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hA1_1 := hA1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hAsq_1 := hA1sq.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hidx : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hw := poly_mul_comp (Automatic.Poly.const 2) hr1
  have hi := poly_div_comp hidx hw
  have hj := poly_mod_comp hidx hw
  have hbi := poly_div_comp hi hr1
  have hbj := poly_div_comp hj hr1
  have hii := poly_mod_comp hi hr1
  have hjj := poly_mod_comp hj hr1
  have hsub := poly_add_comp (poly_mul_comp hii hr1) hjj
  have he0 := poly_mod_comp (poly_getD_comp 0 hA0_1 hsub) hp1
  have he1 := poly_mod_comp (poly_getD_comp 0 hA1_1 hsub) hp1
  have hesq := poly_mod_comp (poly_getD_comp 0 hAsq_1 hsub) hp1
  have hbr00 := poly_ite_of_bool (fun q => (q.2 / (2 * r q.1)) % r q.1 = (q.2 % (2 * r q.1)) % r q.1)
    (poly_eq_comp hii hjj) (poly_mod_comp (Automatic.Poly.const 2) hp1) (Automatic.Poly.const 0) (fun _ => by simp)
  have hbr11 := poly_mod_comp (poly_add_comp hesq (poly_mul_comp (Automatic.Poly.const 2) (poly_sub_comp hp1 he0))) hp1
  have hbr01 := poly_mod_comp (poly_sub_comp hp1 he1) hp1
  have hite11 := poly_ite_of_bool (fun q => (q.2 / (2 * r q.1)) / r q.1 = 1 ∧ (q.2 % (2 * r q.1)) / r q.1 = 1)
    (poly_and_comp (poly_eq_comp hbi (Automatic.Poly.const 1)) (poly_eq_comp hbj (Automatic.Poly.const 1)))
    hbr11 hbr01 (fun _ => by simp)
  have hite00 := poly_ite_of_bool (fun q => (q.2 / (2 * r q.1)) / r q.1 = 0 ∧ (q.2 % (2 * r q.1)) / r q.1 = 0)
    (poly_and_comp (poly_eq_comp hbi (Automatic.Poly.const 0)) (poly_eq_comp hbj (Automatic.Poly.const 0)))
    hbr00 hite11 (fun _ => by simp)
  have hc1 := poly_or_comp (poly_eq_comp hp1 (Automatic.Poly.const 0)) (poly_eq_comp hr1 (Automatic.Poly.const 0))
  have hbody := poly_ite_of_bool (fun q => p q.1 = 0 ∨ r q.1 = 0) hc1 (Automatic.Poly.const 0) hite00 (fun _ => by simp)
  rcases poly_map_comp hbody (poly_rangeFuel_comp hfuel (poly_mul_comp (poly_mul_comp (Automatic.Poly.const 4) hr) hr)) with ⟨P⟩
  exact ⟨P.congr _ fun x => rfl⟩

lemma G2Raw_correct (D : FieldData) {F : ℕ} (hF : 4 * D.r * D.r ≤ F)
    (fcs F0s F1s : List ℕ) (hfcs_len : fcs.length = D.r)
    (hfcs : ∀ j : Fin D.r, fcs[j.val]? = some (D.f.coeff j.val).val)
    (hF0s : ∀ l : Fin D.r, F0s[l.val]? = some (D.digit (D.F.coeff 0) l.val))
    (hF1s : ∀ l : Fin D.r, F1s[l.val]? = some (D.digit (D.F.coeff 1) l.val)) :
    (G2Raw (List.range F) D.p D.r fcs F0s F1s).length = (2 * D.r) * (2 * D.r) ∧
    ∀ i j : Fin (2 * D.r),
      (((G2Raw (List.range F) D.p D.r fcs F0s F1s)[i.val * (2 * D.r) + j.val]?.getD 0 : ℕ) : ZMod D.p) =
        G2 D i j := by
  have hp0 : 0 < D.p := D.hp.pos
  have hr0 : D.r ≠ 0 := D.hr.ne'
  have hFr2 : D.r * D.r ≤ F := by nlinarith [D.hr]
  have hF4 : 4 * D.r * D.r ≤ F := hF
  have hc0 : ∀ k : Fin D.r, F0s[k.val]? = some ((fqBasis D).repr (D.F.coeff 0) k).val := fun k => by
    rw [val_fqBasis_repr]; exact hF0s k
  have hc1 : ∀ k : Fin D.r, F1s[k.val]? = some ((fqBasis D).repr (D.F.coeff 1) k).val := fun k => by
    rw [val_fqBasis_repr]; exact hF1s k
  obtain ⟨_, hA0⟩ := linCombComp_correct D hFr2 fcs F0s hfcs_len hfcs (D.F.coeff 0) hc0
  obtain ⟨_, hA1⟩ := linCombComp_correct D hFr2 fcs F1s hfcs_len hfcs (D.F.coeff 1) hc1
  obtain ⟨_, hA1sq⟩ := matMulMod_correct D hFr2 _ _ (mulMatFq D (D.F.coeff 1)) (mulMatFq D (D.F.coeff 1)) hA1 hA1
  have hmul_hom : ∀ x y : D.Fq, mulMatFq D (x * y) = mulMatFq D x * mulMatFq D y := by
    intro x y
    ext i j
    have hmv := congrFun (mulMatFq_mulVec D x y)
    have h_col : ∀ b : D.Fq, mulMatFq D (x * y) *ᵥ (fun k => (fqBasis D).repr b k) =
        (mulMatFq D x * mulMatFq D y) *ᵥ (fun k => (fqBasis D).repr b k) := fun b => by
      rw [← Matrix.mulVec_mulVec, mulMatFq_mulVec, mulMatFq_mulVec, mulMatFq_mulVec, mul_assoc]
    have hej := congrFun (h_col (fqBasis D j)) i
    have hbasis : (fun k : Fin D.r => (fqBasis D).repr (fqBasis D j) k) = Pi.single j 1 := by
      ext k; simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [hbasis] at hej
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hej
  have hadd_hom : ∀ x y : D.Fq, mulMatFq D (x + y) = mulMatFq D x + mulMatFq D y := by
    intro x y; ext i j
    simp [mulMatFq, map_add, add_smul, Finset.sum_add_distrib]
  have hneg_hom : ∀ x : D.Fq, mulMatFq D (-x) = -mulMatFq D x := by
    intro x; ext i j
    simp [mulMatFq, map_neg, neg_smul, Finset.sum_neg_distrib]
  have hsmul_hom : ∀ (c : ZMod D.p) (x : D.Fq), mulMatFq D (c • x) = c • mulMatFq D x := by
    intro c x; ext i j
    simp only [mulMatFq, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  have hone_hom : mulMatFq D 1 = 1 := by
    ext i j
    have h_col := mulMatFq_mulVec D 1 (fqBasis D j)
    have hbasis : (fun k : Fin D.r => (fqBasis D).repr (fqBasis D j) k) = Pi.single j 1 := by
      ext k; simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [one_mul, hbasis] at h_col
    have hej := congrFun h_col i
    rw [Matrix.one_apply]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using hej
  have hofNat2 : mulMatFq D (2 : D.Fq) = (2 : ZMod D.p) • (1 : Matrix (Fin D.r) (Fin D.r) (ZMod D.p)) := by
    rw [show (2 : D.Fq) = (2 : ZMod D.p) • (1 : D.Fq) by rw [Algebra.smul_def, mul_one, map_ofNat],
      hsmul_hom, hone_hom]
  have hM00 : M2 D 0 0 = 2 := (M2_entries D).1
  have hM01 : M2 D 0 1 = -(D.F.coeff 1) := (M2_entries D).2.1
  have hM10 : M2 D 1 0 = -(D.F.coeff 1) := (M2_entries D).2.2.1
  have hM11 : M2 D 1 1 = (D.F.coeff 1) ^ 2 - 2 * (D.F.coeff 0) := (M2_entries D).2.2.2
  refine ⟨by simp [G2Raw, rangeFuel_eq hF4]; ring, ?_⟩
  intro i j
  have hij : i.val * (2 * D.r) + j.val < 4 * D.r * D.r := by
    have : i.val * (2 * D.r) + j.val < (2 * D.r) * (2 * D.r) := by nlinarith [i.isLt, j.isLt]
    linarith
  have hdiv : (i.val * (2 * D.r) + j.val) / (2 * D.r) = i.val := by
    have h2r : 0 < 2 * D.r := by omega
    rw [Nat.mul_comm i.val (2 * D.r), Nat.mul_add_div h2r, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * (2 * D.r) + j.val) % (2 * D.r) = j.val := by
    rw [Nat.mul_comm i.val (2 * D.r), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [G2Raw, show (4 * D.r * D.r) = 4 * D.r * D.r from rfl, rangeFuel_eq hF4,
    List.getElem?_eq_getElem (by simp [hij]), List.getElem_map, List.getElem_range,
    Option.getD_some]
  dsimp only
  rw [hdiv, hmod, if_neg (by omega)]
  set bi := i.val / D.r
  set bj := j.val / D.r
  set ii : Fin D.r := ⟨i.val % D.r, Nat.mod_lt _ D.hr⟩
  set jj : Fin D.r := ⟨j.val % D.r, Nat.mod_lt _ D.hr⟩
  have hbi_lt : bi < 2 := Nat.div_lt_of_lt_mul (by linarith [i.isLt])
  have hbj_lt : bj < 2 := Nat.div_lt_of_lt_mul (by linarith [j.isLt])
  have he0 : (((((linCombComp (List.range F) D.p D.r fcs F0s)[ii.val * D.r + jj.val]?.getD 0) % D.p : ℕ) : ZMod D.p)) =
      mulMatFq D (D.F.coeff 0) ii jj := by
    rw [ZMod.natCast_mod]; exact hA0 ii jj
  have he1 : (((((linCombComp (List.range F) D.p D.r fcs F1s)[ii.val * D.r + jj.val]?.getD 0) % D.p : ℕ) : ZMod D.p)) =
      mulMatFq D (D.F.coeff 1) ii jj := by
    rw [ZMod.natCast_mod]; exact hA1 ii jj
  have hesq : (((((matMulMod (List.range F) D.p D.r (linCombComp (List.range F) D.p D.r fcs F1s)
        (linCombComp (List.range F) D.p D.r fcs F1s))[ii.val * D.r + jj.val]?.getD 0) % D.p : ℕ) : ZMod D.p)) =
      (mulMatFq D (D.F.coeff 1) * mulMatFq D (D.F.coeff 1)) ii jj := by
    rw [ZMod.natCast_mod]; exact hA1sq ii jj
  have he0_lt : (linCombComp (List.range F) D.p D.r fcs F0s)[ii.val * D.r + jj.val]?.getD 0 % D.p < D.p :=
    Nat.mod_lt _ hp0
  have he1_lt : (linCombComp (List.range F) D.p D.r fcs F1s)[ii.val * D.r + jj.val]?.getD 0 % D.p < D.p :=
    Nat.mod_lt _ hp0
  change _ = mulMatFq D (M2 D ⟨i.val / D.r, hbi_lt⟩ ⟨j.val / D.r, hbj_lt⟩) ii jj
  have hbi01 : bi = 0 ∨ bi = 1 := by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hbi_lt) with hlt1 | h1
    · exact Or.inl (Nat.lt_one_iff.mp hlt1)
    · exact Or.inr h1
  have hbj01 : bj = 0 ∨ bj = 1 := by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hbj_lt) with hlt1 | h1
    · exact Or.inl (Nat.lt_one_iff.mp hlt1)
    · exact Or.inr h1
  rcases hbi01 with hbi0 | hbi1 <;> rcases hbj01 with hbj0 | hbj1
  · conv_lhs => simp only [bi, bj, hbi0, hbj0, and_self, ↓reduceIte]
    have hM : M2 D ⟨i.val / D.r, hbi_lt⟩ ⟨j.val / D.r, hbj_lt⟩ = 2 := by
      rw [show (⟨i.val / D.r, hbi_lt⟩ : Fin 2) = 0 from Fin.ext hbi0,
          show (⟨j.val / D.r, hbj_lt⟩ : Fin 2) = 0 from Fin.ext hbj0]
      exact hM00
    rw [hM, hofNat2]
    by_cases hij' : ii.val = jj.val
    · have hij_fin : ii = jj := Fin.ext hij'
      rw [if_pos hij', ZMod.natCast_mod, hij_fin]
      simp [Matrix.one_apply]
    · have hij_fin : ii ≠ jj := fun h => hij' (congrArg Fin.val h)
      rw [if_neg hij']
      simp [Matrix.one_apply, hij_fin]
  · conv_lhs => simp only [bi, bj, hbi0, hbj1, zero_ne_one, one_ne_zero, false_and, ↓reduceIte, and_false]
    have hM : M2 D ⟨i.val / D.r, hbi_lt⟩ ⟨j.val / D.r, hbj_lt⟩ = -(D.F.coeff 1) := by
      rw [show (⟨i.val / D.r, hbi_lt⟩ : Fin 2) = 0 from Fin.ext hbi0,
          show (⟨j.val / D.r, hbj_lt⟩ : Fin 2) = 1 from Fin.ext hbj1]
      exact hM01
    rw [hM, hneg_hom, Matrix.neg_apply, ZMod.natCast_mod, Nat.cast_sub he1_lt.le, ZMod.natCast_self,
      zero_sub, he1]
  · conv_lhs => simp only [bi, bj, hbi1, hbj0, one_ne_zero, zero_ne_one, false_and, ↓reduceIte, and_false]
    have hM : M2 D ⟨i.val / D.r, hbi_lt⟩ ⟨j.val / D.r, hbj_lt⟩ = -(D.F.coeff 1) := by
      rw [show (⟨i.val / D.r, hbi_lt⟩ : Fin 2) = 1 from Fin.ext hbi1,
          show (⟨j.val / D.r, hbj_lt⟩ : Fin 2) = 0 from Fin.ext hbj0]
      exact hM10
    rw [hM, hneg_hom, Matrix.neg_apply, ZMod.natCast_mod, Nat.cast_sub he1_lt.le, ZMod.natCast_self,
      zero_sub, he1]
  · conv_lhs => simp only [bi, bj, hbi1, hbj1, one_ne_zero, false_and, ↓reduceIte, and_self]
    have hM : M2 D ⟨i.val / D.r, hbi_lt⟩ ⟨j.val / D.r, hbj_lt⟩ = (D.F.coeff 1) ^ 2 - 2 * (D.F.coeff 0) := by
      rw [show (⟨i.val / D.r, hbi_lt⟩ : Fin 2) = 1 from Fin.ext hbi1,
          show (⟨j.val / D.r, hbj_lt⟩ : Fin 2) = 1 from Fin.ext hbj1]
      exact hM11
    rw [hM, sub_eq_add_neg, hadd_hom, hneg_hom, sq, hmul_hom,
      show (2 : D.Fq) * D.F.coeff 0 = (2 : ZMod D.p) • D.F.coeff 0 by rw [Algebra.smul_def, map_ofNat],
      hsmul_hom]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub he0_lt.le, ZMod.natCast_self,
      zero_sub, hesq, he0]
    ring

def matM2 (D : FieldData) (n : ℕ) (S : List ℕ) : Matrix (Fin n) (Fin n) (ZMod D.p) :=
  Matrix.of fun i j => (S[i.val * (2 * n) + j.val]?.getD 0 : ℕ)

def matB2 (D : FieldData) (n : ℕ) (S : List ℕ) : Matrix (Fin n) (Fin n) (ZMod D.p) :=
  Matrix.of fun i j => (S[i.val * (2 * n) + (n + j.val)]?.getD 0 : ℕ)

def GJState2 (D : FieldData) (n : ℕ) (T : Matrix (Fin n) (Fin n) (ZMod D.p)) (c : ℕ) (S : List ℕ) : Prop :=
  S.length = 2 * n * n ∧
  (∀ idx < S.length, S[idx]?.getD 0 < D.p) ∧
  matB2 D n S * T = matM2 D n S ∧
  Function.Injective (matM2 D n S).mulVec ∧
  ∀ j : Fin n, j.val < c → ∀ i : Fin n, matM2 D n S i j = if i = j then 1 else 0

lemma matM2_mulVec_eq_zero_iff (D : FieldData) (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod D.p)) :
    Function.Injective M.mulVec ↔ ∀ v : Fin n → ZMod D.p, M.mulVec v = 0 → v = 0 := by
  constructor
  · intro hinj v hv; exact hinj (hv.trans M.mulVec_zero.symm)
  · intro h0 u v huv
    apply sub_eq_zero.mp; apply h0
    rw [Matrix.mulVec_sub, huv, sub_self]

lemma idx_div_mod_2n (n : ℕ) (i : Fin n) {col : ℕ} (hcol : col < 2 * n) :
    i.val * (2 * n) + col < 2 * n * n ∧
    (i.val * (2 * n) + col) / (2 * n) = i.val ∧
    (i.val * (2 * n) + col) % (2 * n) = col := by
  have h2n : 0 < 2 * n := by omega
  refine ⟨by nlinarith [i.isLt], ?_, ?_⟩
  · rw [Nat.mul_comm i.val (2 * n), Nat.mul_add_div h2n, Nat.div_eq_of_lt hcol, add_zero]
  · rw [Nat.mul_comm i.val (2 * n), Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]

lemma gjPivot2_spec (D : FieldData) (n : ℕ) (T : Matrix (Fin n) (Fin n) (ZMod D.p))
    (c : ℕ) (hc : c < n) (S : List ℕ) (hS : GJState2 D n T c S) :
    let piv := gjPivot n c S
    c ≤ piv ∧ piv < n ∧ 0 < S[piv * (2 * n) + c]?.getD 0 := by
  rcases hS with ⟨hlen, hlt, _, hinj, hcols⟩
  have hex : ∃ k : ℕ, c ≤ k ∧ k < n ∧ 0 < S[k * (2 * n) + c]?.getD 0 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ i : Fin n, c ≤ i.val → matM2 D n S i ⟨c, hc⟩ = 0 := fun i hi => by
      have hk := hno i.val hi i.isLt
      have hk0 : S[i.val * (2 * n) + c]?.getD 0 = 0 := by omega
      simp [matM2, hk0]
    let v : Fin n → ZMod D.p := fun j =>
      if hj : j.val < c then -matM2 D n S ⟨j.val, by omega⟩ ⟨c, hc⟩
      else if j.val = c then 1 else 0
    have hv0 : (matM2 D n S).mulVec v = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hi : i.val < c
      · have hsplit : ∀ j : Fin n, matM2 D n S i j * v j =
            (if j = i then -matM2 D n S i ⟨c, hc⟩ else 0) +
            (if j = ⟨c, hc⟩ then matM2 D n S i ⟨c, hc⟩ else 0) := by
          intro j
          by_cases hjc : j.val < c
          · have hjc' : j ≠ ⟨c, hc⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
            rw [if_neg hjc', add_zero]
            by_cases hji : j = i
            · subst hji; have hcol := hcols j hjc j; simp [v, hjc, hcol]
            · have hm := hcols j hjc i; rw [if_neg (Ne.symm hji)] at hm
              simp [v, hjc, hm, hji, Ne.symm hji]
          · by_cases hjec : j.val = c
            · have hjec' : j = ⟨c, hc⟩ := Fin.ext hjec
              have hji : j ≠ i := fun h => by subst h; omega
              have hci : (⟨c, hc⟩ : Fin n) ≠ i := fun h => hji (hjec'.trans h)
              simp [v, hjec', hci, Ne.symm hci]
            · have hji : j ≠ i := fun h => by subst h; omega
              have hjec' : j ≠ ⟨c, hc⟩ := fun h => hjec (congrArg Fin.val h)
              simp [v, hjc, hjec, hji, Ne.symm hji, hjec']
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      · have hzero_row : ∀ j : Fin n, matM2 D n S i j * v j = 0 := by
          intro j
          by_cases hjc : j.val < c
          · have hm := hcols j hjc i
            have hne : i ≠ j := fun h => by subst h; exact hi hjc
            rw [if_neg hne] at hm
            rw [hm, zero_mul]
          · by_cases hjec : j.val = c
            · have hjec' : j = ⟨c, hc⟩ := Fin.ext hjec
              rw [hjec', hzero i (by omega), zero_mul]
            · simp [v, hjc, hjec]
        exact Finset.sum_eq_zero fun j _ => hzero_row j
    have hv_zero := ((matM2_mulVec_eq_zero_iff D n (matM2 D n S)).mp hinj) v hv0
    have hvc := congrFun hv_zero ⟨c, hc⟩
    simp [v] at hvc
  let P := (List.range S.length).filter
    (fun i => decide (c ≤ i) && decide (i < n) && decide (0 < S[i * (2 * n) + c]?.getD 0))
  have hPne : P ≠ [] := by
    obtain ⟨k, hk1, hk2, hk3⟩ := hex
    have hk_lt : k < S.length := by
      have : n ≤ 2 * n * n := by nlinarith
      omega
    have hk_mem : k ∈ P := by
      simp [P, List.mem_filter, List.mem_range, hk_lt, hk1, hk2, hk3]
    exact List.ne_nil_of_mem hk_mem
  obtain ⟨piv, tl, hP⟩ := List.exists_cons_of_ne_nil hPne
  have hpiv_head : piv = P.head?.getD c := by rw [hP]; rfl
  have hpiv_mem : piv ∈ P := by rw [hP]; exact List.mem_cons_self
  simp only [P, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hpiv_mem
  change c ≤ P.head?.getD c ∧ P.head?.getD c < n ∧ 0 < S[(P.head?.getD c) * (2 * n) + c]?.getD 0
  rw [← hpiv_head]
  exact ⟨hpiv_mem.2.1.1, hpiv_mem.2.1.2, hpiv_mem.2.2⟩

lemma gjStep2_preserves (D : FieldData) (n : ℕ) (hn : 0 < n) (T : Matrix (Fin n) (Fin n) (ZMod D.p))
    (fuel : List ℕ) (hfb : (D.p - 2).bits.length ≤ fuel.length)
    (c : ℕ) (hc : c < n) (S : List ℕ) (hS : GJState2 D n T c S) :
    let res := gjStep (((D.p, n), fuel), S) c
    res.1 = ((D.p, n), fuel) ∧ GJState2 D n T (c + 1) res.2 := by
  have hp0 : 0 < D.p := D.hp.pos
  have hp1 : 1 < D.p := D.hp.one_lt
  have hS_copy := hS
  rcases hS with ⟨hlen, hlt, hBM, hinj, hcols⟩
  have hcond : ¬ (D.p ≤ 1 ∨ n = 0 ∨ ¬ (S.length = 2 * n * n) ∨ n ≤ c) := by omega
  dsimp only [gjStep]
  rw [if_neg hcond]
  refine ⟨rfl, ?_⟩
  set piv := gjPivot n c S
  obtain ⟨hpiv_ge, hpiv_lt, hpiv_pos⟩ := gjPivot2_spec D n T c hc S hS_copy
  set S1 := gjSwap D.p n c piv S
  set pivNat := S1[c * (2 * n) + c]?.getD 0
  set inv := powMod fuel D.p pivNat (D.p - 2)
  set S2 := gjScale D.p n c inv S1
  set S3 := gjElim D.p n c S2
  have hS1_len : S1.length = 2 * n * n := by simp [S1, gjSwap, hlen]
  have hS1_lt : ∀ idx < S1.length, S1[idx]?.getD 0 < D.p := by
    intro idx hidx
    simp only [S1, gjSwap, List.length_map, List.length_range] at hidx ⊢
    rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_map, List.getElem_range]
    rw [Option.getD_some, if_neg (by omega)]
    exact Nat.mod_lt _ hp0
  let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨c, hc⟩ ⟨piv, hpiv_lt⟩
  have hsw : ∀ i : Fin n,
      (if i.val = c then piv else if i.val = piv then c else i.val) = (sw i).val := by
    intro i; dsimp only [sw]; rw [Equiv.swap_apply_def]
    by_cases h1 : i.val = c
    · have hi1 : i = ⟨c, hc⟩ := Fin.ext h1
      rw [if_pos h1, if_pos hi1]
    · by_cases h2 : i.val = piv
      · have hi2 : i = ⟨piv, hpiv_lt⟩ := Fin.ext h2
        have hi1 : i ≠ ⟨c, hc⟩ := fun h => h1 (congrArg Fin.val h)
        rw [if_neg h1, if_pos h2, if_neg hi1, if_pos hi2]
      · have hi1 : i ≠ ⟨c, hc⟩ := fun h => h1 (congrArg Fin.val h)
        have hi2 : i ≠ ⟨piv, hpiv_lt⟩ := fun h => h2 (congrArg Fin.val h)
        rw [if_neg h1, if_neg h2, if_neg hi1, if_neg hi2]
  have hS1_entry : ∀ (i : Fin n) {col : ℕ} (hcol : col < 2 * n),
      ((S1[i.val * (2 * n) + col]?.getD 0 : ℕ) : ZMod D.p) =
        ((S[(sw i).val * (2 * n) + col]?.getD 0 : ℕ) : ZMod D.p) := by
    intro i col hcol
    obtain ⟨hlt_idx, hdiv, hmod⟩ := idx_div_mod_2n n i hcol
    rw [show S1 = gjSwap D.p n c piv S from rfl, gjSwap,
      List.getElem?_eq_getElem (by simp [hlen, hlt_idx]), List.getElem_map, List.getElem_range]
    dsimp only
    rw [Option.getD_some, if_neg (by omega), hdiv, hmod, hsw i, ZMod.natCast_mod]
  have hM1 : ∀ i j : Fin n, matM2 D n S1 i j = matM2 D n S (sw i) j := fun i j => by
    simp only [matM2, Matrix.of_apply]
    exact hS1_entry i (by have := j.isLt; omega)
  have hB1 : ∀ i j : Fin n, matB2 D n S1 i j = matB2 D n S (sw i) j := fun i j => by
    simp only [matB2, Matrix.of_apply]
    exact hS1_entry i (by have := j.isLt; omega)
  have hBM1 : matB2 D n S1 * T = matM2 D n S1 := by
    ext i j
    simp only [Matrix.mul_apply]
    rw [hM1 i j, ← congrFun (congrFun hBM (sw i)) j]
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hB1 i k]
  have hinj1 : Function.Injective (matM2 D n S1).mulVec := by
    rw [matM2_mulVec_eq_zero_iff] at hinj ⊢
    intro v hv
    apply hinj v
    ext i
    have hi := congrFun hv (sw.symm i)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    convert hi using 1
    exact Finset.sum_congr rfl fun j _ => by rw [hM1, Equiv.apply_symm_apply]
  have hcols1 : ∀ j : Fin n, j.val < c → ∀ i : Fin n, matM2 D n S1 i j = if i = j then 1 else 0 := by
    intro j hj i
    rw [hM1 i j, hcols j hj (sw i)]
    have hsw_j : sw j = j := by
      dsimp only [sw]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro heq; have := congrArg Fin.val heq; simp at this; omega
      · intro heq; have := congrArg Fin.val heq; simp at this; omega
    by_cases h : sw i = j
    · have hi' : i = j := sw.injective (h.trans hsw_j.symm)
      rw [if_pos h, if_pos hi']
    · have hi' : i ≠ j := fun heq => h (heq ▸ hsw_j)
      rw [if_neg h, if_neg hi']
  have hpiv1_eq : pivNat = S[piv * (2 * n) + c]?.getD 0 := by
    obtain ⟨hlt_c, hdiv_c, hmod_c⟩ := idx_div_mod_2n n ⟨c, hc⟩ (by omega : c < 2 * n)
    change (gjSwap D.p n c piv S)[c * (2 * n) + c]?.getD 0 = _
    rw [gjSwap, List.getElem?_eq_getElem (by simp [hlen, hlt_c]), List.getElem_map, List.getElem_range]
    dsimp only
    rw [Option.getD_some, if_neg (by omega), hdiv_c, hmod_c, if_pos rfl]
    have hlt_piv : piv * (2 * n) + c < S.length := by
      rw [hlen]; exact (idx_div_mod_2n n ⟨piv, hpiv_lt⟩ (by omega : c < 2 * n)).1
    exact Nat.mod_eq_of_lt (hlt _ hlt_piv)
  have hpiv1_pos : 0 < pivNat := by rw [hpiv1_eq]; exact hpiv_pos
  have hpiv1_lt : pivNat < D.p := by
    have hlt_c : c * (2 * n) + c < S1.length := by
      rw [hS1_len]; exact (idx_div_mod_2n n ⟨c, hc⟩ (by omega : c < 2 * n)).1
    exact hS1_lt _ hlt_c
  have hpivZ_ne : (pivNat : ZMod D.p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hpiv1_pos hpiv1_lt
  have hinvZ : (inv : ZMod D.p) = (pivNat : ZMod D.p)⁻¹ := by
    change ((powMod fuel D.p pivNat (D.p - 2) : ℕ) : ZMod D.p) = _
    rw [powMod_correct D.p pivNat (D.p - 2) hp1 fuel hfb, ZMod.natCast_mod, Nat.cast_pow,
      zmod_inv_eq_pow_sub_two D _ hpivZ_ne]
  have hinvZ_ne : (inv : ZMod D.p) ≠ 0 := by rw [hinvZ]; exact inv_ne_zero hpivZ_ne
  have hS2_len : S2.length = 2 * n * n := by simp [S2, gjScale, hS1_len]
  have hS2_lt : ∀ idx < S2.length, S2[idx]?.getD 0 < D.p := by
    intro idx hidx
    simp only [S2, gjScale, List.length_map, List.length_range] at hidx ⊢
    rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_map, List.getElem_range]
    rw [Option.getD_some, if_neg (by omega)]
    split_ifs <;> exact Nat.mod_lt _ hp0
  have hS2_entry : ∀ (i : Fin n) {col : ℕ} (hcol : col < 2 * n),
      ((S2[i.val * (2 * n) + col]?.getD 0 : ℕ) : ZMod D.p) =
        (if i.val = c then (inv : ZMod D.p) else 1) * ((S1[i.val * (2 * n) + col]?.getD 0 : ℕ) : ZMod D.p) := by
    intro i col hcol
    obtain ⟨hlt_idx, hdiv, _⟩ := idx_div_mod_2n n i hcol
    rw [show S2 = gjScale D.p n c inv S1 from rfl, gjScale,
      List.getElem?_eq_getElem (by simp [hS1_len, hlt_idx]), List.getElem_map, List.getElem_range]
    rw [Option.getD_some, if_neg (by omega), hdiv]
    by_cases hi : i.val = c
    · rw [if_pos hi, if_pos hi, ZMod.natCast_mod, Nat.cast_mul, mul_comm]
    · rw [if_neg hi, if_neg hi, ZMod.natCast_mod, one_mul]
  have hM2 : ∀ i j : Fin n, matM2 D n S2 i j = (if i.val = c then (inv : ZMod D.p) else 1) * matM2 D n S1 i j :=
    fun i j => by simp only [matM2, Matrix.of_apply]; exact hS2_entry i (by have := j.isLt; omega)
  have hB2 : ∀ i j : Fin n, matB2 D n S2 i j = (if i.val = c then (inv : ZMod D.p) else 1) * matB2 D n S1 i j :=
    fun i j => by simp only [matB2, Matrix.of_apply]; exact hS2_entry i (by have := j.isLt; omega)
  have hBM2 : matB2 D n S2 * T = matM2 D n S2 := by
    ext i j
    simp only [Matrix.mul_apply]
    rw [hM2 i j, ← congrFun (congrFun hBM1 i) j]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hB2 i k, mul_assoc]
  have hinj2 : Function.Injective (matM2 D n S2).mulVec := by
    rw [matM2_mulVec_eq_zero_iff] at hinj1 ⊢
    intro v hv
    apply hinj1 v
    ext i
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    have hsum : (∑ j : Fin n, matM2 D n S2 i j * v j) =
        (if i.val = c then (inv : ZMod D.p) else 1) * ∑ j : Fin n, matM2 D n S1 i j * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hM2 i j, mul_assoc]
    rw [hsum] at hi
    by_cases hic : i.val = c
    · rw [if_pos hic] at hi; exact eq_zero_of_ne_zero_of_mul_left_eq_zero hinvZ_ne hi
    · rw [if_neg hic, one_mul] at hi; exact hi
  have hM2_cc : matM2 D n S2 ⟨c, hc⟩ ⟨c, hc⟩ = 1 := by
    rw [hM2, if_pos rfl]
    have hm1 : matM2 D n S1 ⟨c, hc⟩ ⟨c, hc⟩ = (pivNat : ZMod D.p) := by
      simp [matM2, pivNat]
    rw [hm1, hinvZ, inv_mul_cancel₀ hpivZ_ne]
  have hcols2 : ∀ j : Fin n, j.val < c → ∀ i : Fin n, matM2 D n S2 i j = if i = j then 1 else 0 := by
    intro j hj i
    rw [hM2, hcols1 j hj i]
    by_cases hic : i.val = c
    · have hne : i ≠ j := fun h => by subst h; omega
      rw [if_neg hne, mul_zero]
    · rw [if_neg hic, one_mul]
  have hS3_len : S3.length = 2 * n * n := by simp [S3, gjElim, hS2_len]
  have hS3_lt : ∀ idx < S3.length, S3[idx]?.getD 0 < D.p := by
    intro idx hidx
    simp only [S3, gjElim, List.length_map, List.length_range] at hidx ⊢
    rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_map, List.getElem_range]
    rw [Option.getD_some, if_neg (by omega)]
    split_ifs <;> exact Nat.mod_lt _ hp0
  have hS3_entry : ∀ (i : Fin n) {col : ℕ} (hcol : col < 2 * n),
      ((S3[i.val * (2 * n) + col]?.getD 0 : ℕ) : ZMod D.p) =
        if i.val = c then ((S2[i.val * (2 * n) + col]?.getD 0 : ℕ) : ZMod D.p)
        else ((S2[i.val * (2 * n) + col]?.getD 0 : ℕ) : ZMod D.p) -
          matM2 D n S2 i ⟨c, hc⟩ * ((S2[c * (2 * n) + col]?.getD 0 : ℕ) : ZMod D.p) := by
    intro i col hcol
    obtain ⟨hlt_idx, hdiv, hmod⟩ := idx_div_mod_2n n i hcol
    rw [show S3 = gjElim D.p n c S2 from rfl, gjElim,
      List.getElem?_eq_getElem (by simp [hS2_len, hlt_idx]), List.getElem_map, List.getElem_range]
    rw [Option.getD_some, if_neg (by omega), hdiv, hmod]
    by_cases hi : i.val = c
    · rw [if_pos hi, if_pos hi, ZMod.natCast_mod]
    · rw [if_neg hi, if_neg hi]
      have hltm : (S2[i.val * (2 * n) + c]?.getD 0 * S2[c * (2 * n) + col]?.getD 0) % D.p < D.p :=
        Nat.mod_lt _ hp0
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hltm.le, ZMod.natCast_self, ZMod.natCast_mod,
        Nat.cast_mul, zero_sub, ← sub_eq_add_neg]
      rfl
  have hM3 : ∀ i j : Fin n,
      matM2 D n S3 i j = if i.val = c then matM2 D n S2 i j else matM2 D n S2 i j - matM2 D n S2 i ⟨c, hc⟩ * matM2 D n S2 ⟨c, hc⟩ j :=
    fun i j => by simp only [matM2, Matrix.of_apply]; exact hS3_entry i (by have := j.isLt; omega)
  have hB3 : ∀ i j : Fin n,
      matB2 D n S3 i j = if i.val = c then matB2 D n S2 i j else matB2 D n S2 i j - matM2 D n S2 i ⟨c, hc⟩ * matB2 D n S2 ⟨c, hc⟩ j :=
    fun i j => by simp only [matB2, Matrix.of_apply]; exact hS3_entry i (by have := j.isLt; omega)
  refine ⟨hS3_len, hS3_lt, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply]
    by_cases hi : i.val = c
    · rw [hM3, if_pos hi, ← congrFun (congrFun hBM2 i) j]
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hB3, if_pos hi]
    · rw [hM3, if_neg hi]
      have hsum : ∀ k : Fin n, matB2 D n S3 i k * T k j =
          matB2 D n S2 i k * T k j - matM2 D n S2 i ⟨c, hc⟩ * (matB2 D n S2 ⟨c, hc⟩ k * T k j) := by
        intro k; rw [hB3 i k, if_neg hi]; ring
      simp_rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← Matrix.mul_apply, ← Matrix.mul_apply, hBM2]
  · rw [matM2_mulVec_eq_zero_iff] at hinj2 ⊢
    intro v hv
    apply hinj2 v
    have hc0 : (matM2 D n S2).mulVec v ⟨c, hc⟩ = 0 := by
      have h := congrFun hv ⟨c, hc⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h ⊢
      convert h using 1
      exact Finset.sum_congr rfl fun j _ => by rw [hM3, if_pos rfl]
    ext i
    by_cases hi : i.val = c
    · have hi' : i = ⟨c, hc⟩ := Fin.ext hi
      rw [hi', hc0]; rfl
    · have h := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h ⊢
      have hsum : ∀ j : Fin n, matM2 D n S3 i j * v j =
          matM2 D n S2 i j * v j - matM2 D n S2 i ⟨c, hc⟩ * (matM2 D n S2 ⟨c, hc⟩ j * v j) := by
        intro j; rw [hM3, if_neg hi]; ring
      simp_rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
      have hcf : (∑ j : Fin n, matM2 D n S2 ⟨c, hc⟩ j * v j) = 0 := hc0
      rw [hcf, mul_zero, sub_zero] at h
      exact h
  · intro j hj i
    by_cases hjc : j.val < c
    · have hmcj : matM2 D n S2 ⟨c, hc⟩ j = 0 := by
        rw [hcols2 j hjc ⟨c, hc⟩, if_neg (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      by_cases hic : i.val = c
      · rw [hM3, if_pos hic, hcols2 j hjc i]
      · rw [hM3, if_neg hic, hmcj, mul_zero, sub_zero, hcols2 j hjc i]
    · have hjeq : j = ⟨c, hc⟩ := Fin.ext (by dsimp; omega)
      subst hjeq
      by_cases hic : i.val = c
      · have hieq : i = ⟨c, hc⟩ := Fin.ext hic
        subst hieq
        rw [hM3, if_pos rfl, if_pos rfl, hM2_cc]
      · have hine : i ≠ ⟨c, hc⟩ := fun h => hic (congrArg Fin.val h)
        rw [hM3, if_neg hic, if_neg hine, hM2_cc, mul_one, sub_self]

lemma G2Raw_inv_correct (D : FieldData) {F : ℕ} (hF : 8 * D.r * D.r ≤ F)
    (hFbits : (D.p - 2).bits.length ≤ F) (fcs F0s F1s : List ℕ) (hfcs_len : fcs.length = D.r)
    (hfcs : ∀ j : Fin D.r, fcs[j.val]? = some (D.f.coeff j.val).val)
    (hF0s : ∀ l : Fin D.r, F0s[l.val]? = some (D.digit (D.F.coeff 0) l.val))
    (hF1s : ∀ l : Fin D.r, F1s[l.val]? = some (D.digit (D.F.coeff 1) l.val)) :
    let n := 2 * D.r
    let L := gaussJordanInv (List.range F) D.p n (G2Raw (List.range F) D.p D.r fcs F0s F1s)
    L.length = n * n ∧
    (∀ idx < L.length, L[idx]?.getD 0 < D.p) ∧
    ∀ i j : Fin n, (((L[i.val * n + j.val]?.getD 0 : ℕ) : ZMod D.p)) = invG2 D i j := by
  have hp0 : 0 < D.p := D.hp.pos
  have hp1 : 1 < D.p := D.hp.one_lt
  set n := 2 * D.r
  have hn_eq : n = 2 * D.r := rfl
  have hn0 : 0 < n := by rw [hn_eq]; have := D.hr; omega
  have hF4 : 4 * D.r * D.r ≤ F := by linarith
  have hF2n2 : 2 * n * n ≤ F := by
    have : 2 * n * n = 8 * D.r * D.r := by rw [hn_eq]; ring
    omega
  have hFn2 : n * n ≤ F := by linarith
  have hnF : n ≤ F := by nlinarith [hn0]
  obtain ⟨hTlen, hTval⟩ := G2Raw_correct D hF4 fcs F0s F1s hfcs_len hfcs hF0s hF1s
  set fuel := List.range F
  set T_raw := G2Raw fuel D.p D.r fcs F0s F1s
  let aug0 : List ℕ := (rangeFuel fuel (2 * n * n)).map fun idx =>
    let w := 2 * n
    let i := idx / w
    let j := idx % w
    if D.p ≤ 1 ∨ n = 0 then 0
    else if j < n then (T_raw[i * n + j]?.getD 0) % D.p
    else if i + n = j then 1 % D.p else 0
  have hG2_inj : Function.Injective (G2 D).mulVec := by
    rw [matM2_mulVec_eq_zero_iff]
    exact G2_mulVec_eq_zero D
  have haug0 : GJState2 D n (G2 D) 0 aug0 := by
    have hlen0 : aug0.length = 2 * n * n := by simp [aug0, fuel, rangeFuel_eq hF2n2]
    have hlt0 : ∀ idx < aug0.length, aug0[idx]?.getD 0 < D.p := by
      intro idx hidx
      simp only [aug0, fuel, rangeFuel_eq hF2n2, List.length_map, List.length_range] at hidx ⊢
      rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_map, List.getElem_range]
      rw [Option.getD_some, if_neg (by omega)]
      split_ifs <;> [exact Nat.mod_lt _ hp0; exact Nat.mod_lt _ hp0; exact hp0]
    have hM0 : matM2 D n aug0 = G2 D := by
      ext i j
      obtain ⟨hlt_idx, hdiv, hmod⟩ := idx_div_mod_2n n i (col := j.val) (by have := j.isLt; omega)
      change ((aug0[i.val * (2 * n) + j.val]?.getD 0 : ℕ) : ZMod D.p) = G2 D i j
      dsimp only [aug0]
      rw [show rangeFuel fuel (2 * n * n) = List.range (2 * n * n) from rangeFuel_eq hF2n2,
        List.getElem?_eq_getElem (by simp [hlt_idx]), List.getElem_map, List.getElem_range]
      rw [Option.getD_some, if_neg (by omega), hdiv, hmod, if_pos j.isLt, ZMod.natCast_mod]
      exact hTval i j
    have hB0 : matB2 D n aug0 = 1 := by
      ext i j
      obtain ⟨hlt_idx, hdiv, hmod⟩ := idx_div_mod_2n n i (col := n + j.val) (by have := j.isLt; omega)
      change ((aug0[i.val * (2 * n) + (n + j.val)]?.getD 0 : ℕ) : ZMod D.p) =
        (1 : Matrix (Fin n) (Fin n) (ZMod D.p)) i j
      dsimp only [aug0]
      rw [show rangeFuel fuel (2 * n * n) = List.range (2 * n * n) from rangeFuel_eq hF2n2,
        List.getElem?_eq_getElem (by simp [hlt_idx]), List.getElem_map, List.getElem_range]
      rw [Option.getD_some, if_neg (by omega), hdiv, hmod, if_neg (by omega), Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; rw [if_pos (by omega), if_pos rfl, ZMod.natCast_mod]; simp
      · have hne : i.val + n ≠ n + j.val := fun h => hij (Fin.ext (by omega))
        rw [if_neg hne, if_neg hij]; simp
    refine ⟨hlen0, hlt0, by rw [hB0, hM0, one_mul], ?_, fun j hj => by omega⟩
    rw [hM0]; exact hG2_inj
  have hfold : ∀ k, k ≤ n →
      let res := (List.range k).foldl gjStep (((D.p, n), fuel), aug0)
      res.1 = ((D.p, n), fuel) ∧ GJState2 D n (G2 D) k res.2 := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, haug0⟩
    | succ k ih =>
      obtain ⟨ih1, _⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (gjStep ((List.range k).foldl gjStep (((D.p, n), fuel), aug0)) k).1 = _ ∧
        GJState2 D n (G2 D) (k + 1) (gjStep ((List.range k).foldl gjStep (((D.p, n), fuel), aug0)) k).2
      have hfst : (List.range k).foldl gjStep (((D.p, n), fuel), aug0) =
          (((D.p, n), fuel), ((List.range k).foldl gjStep (((D.p, n), fuel), aug0)).2) :=
        Prod.ext ih1 rfl
      rw [hfst]
      obtain ⟨hstep_eq, hstep_gj⟩ := gjStep2_preserves D n hn0 (G2 D) fuel
        (by simpa [fuel] using hFbits) k (by omega) _ (ih (by omega)).2
      exact ⟨by rw [hstep_eq], hstep_gj⟩
  obtain ⟨_, hSfin⟩ := hfold n le_rfl
  set Sfin := ((rangeFuel fuel n).foldl gjStep (((D.p, n), fuel), aug0)).2
  have hSfin_eq : Sfin = ((List.range n).foldl gjStep (((D.p, n), fuel), aug0)).2 := by
    simp only [Sfin, fuel, rangeFuel_eq hnF]
  rw [← hSfin_eq] at hSfin
  rcases hSfin with ⟨hSlen, _, hBM_fin, _, hcols_fin⟩
  have hMfin_one : matM2 D n Sfin = 1 := by
    ext i j; rw [hcols_fin j j.isLt i, Matrix.one_apply]
  have hBfin_inv : matB2 D n Sfin = invG2 D := by
    calc matB2 D n Sfin = matB2 D n Sfin * 1 := (Matrix.mul_one _).symm
      _ = matB2 D n Sfin * (G2 D * invG2 D) := by rw [G2_mul_inv D]
      _ = (matB2 D n Sfin * G2 D) * invG2 D := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * invG2 D := by rw [hBM_fin, hMfin_one]
      _ = invG2 D := Matrix.one_mul _
  refine ⟨by dsimp only [gaussJordanInv]; rw [rangeFuel_eq hFn2, List.length_map, List.length_range], ?_, ?_⟩
  · intro idx hidx
    rw [show gaussJordanInv (List.range F) D.p n (G2Raw (List.range F) D.p D.r fcs F0s F1s) =
        (rangeFuel fuel (n * n)).map fun idx =>
          if D.p ≤ 1 ∨ n = 0 then 0
          else (Sfin[idx / n * (2 * n) + (n + idx % n)]?.getD 0) % D.p from rfl,
      rangeFuel_eq hFn2] at hidx ⊢
    rw [List.length_map, List.length_range] at hidx
    rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_map, Option.getD_some,
      if_neg (by have := D.hp.two_le; omega)]
    exact Nat.mod_lt _ hp0
  · intro i j
    have hij_lt : i.val * n + j.val < n * n := by
      have hi1 : i.val + 1 ≤ n := i.isLt
      nlinarith [hi1, j.isLt]
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.mul_comm i.val n, Nat.mul_add_div hn0, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    change ((((gaussJordanInv (List.range F) D.p n (G2Raw (List.range F) D.p D.r fcs F0s F1s))[i.val * n + j.val]?.getD 0 : ℕ) : ZMod D.p) =
        invG2 D i j)
    rw [show gaussJordanInv (List.range F) D.p n (G2Raw (List.range F) D.p D.r fcs F0s F1s) =
        (rangeFuel fuel (n * n)).map fun idx =>
          if D.p ≤ 1 ∨ n = 0 then 0
          else (Sfin[idx / n * (2 * n) + (n + idx % n)]?.getD 0) % D.p from rfl,
      show rangeFuel fuel (n * n) = List.range (n * n) from rangeFuel_eq hFn2,
      List.getElem?_eq_getElem (by simp [hij_lt]), List.getElem_map, List.getElem_range]
    rw [Option.getD_some, if_neg (by omega), hdiv, hmod, ZMod.natCast_mod]
    rw [← hBfin_inv]
    rfl

end ClassicalDataAndGJ

section ReversiblePermCirc

open OAI.MetricKMedian.Binary
open LocalHamiltonian (encBin)

-- 4.1 Poly combinators for list_flatMap / list_cons / reverse
lemma poly_flatMap_comp {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    [Inhabited β] [Inhabited γ] {f : α × β → List γ} {as : α → List β}
    (hf : Automatic.Poly f) (has : Automatic.Poly as) :
    Automatic.Poly (fun x => (as x).flatMap (fun b => f (x, b))) :=
  Automatic.Poly.list_flatMap (f := fun x b => f (x, b)) hf has

lemma poly_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {f g : α → List β} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => f x ++ g x) :=
  Automatic.Poly.list_append.comp (hf.pair hg)

lemma poly_cons_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a : α → β} {l : α → List β} (ha : Automatic.Poly a) (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => a x :: l x) :=
  Automatic.Poly.list_cons.comp (ha.pair hl)

def fuelBig (xs : List Bool) : List ℕ :=
  (true :: true :: xs).flatMap (fun _ =>
    (true :: true :: xs).flatMap (fun _ =>
      (true :: true :: xs).flatMap (fun _ =>
        (true :: true :: xs).flatMap (fun _ =>
          (true :: true :: xs).flatMap (fun _ =>
            (true :: true :: xs).flatMap (fun _ =>
              (true :: true :: xs).flatMap (fun _ =>
                (true :: true :: xs).flatMap (fun _ =>
                  (true :: true :: xs).flatMap (fun _ =>
                    (true :: true :: xs).flatMap (fun _ =>
                      (true :: true :: xs).flatMap (fun _ =>
                        (true :: true :: xs).flatMap (fun _ => List.range 2048))))))))))))

def fuelBigIdx (xs : List Bool) : List ℕ :=
  List.range (fuelBig xs).length

@[fun_prop] lemma poly_fuelBig : Automatic.Poly fuelBig := by
  unfold fuelBig; fun_prop

@[fun_prop] lemma poly_fuelBigIdx : Automatic.Poly fuelBigIdx := by
  unfold fuelBigIdx; fun_prop

lemma fuelBigIdx_eq (xs : List Bool) :
    fuelBigIdx xs = List.range ((xs.length + 2) ^ 12 * 2048) := by
  have h1 : ∀ {α β : Type} (l : List α) (f : α → List β) (k : ℕ),
      (∀ a, (f a).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk
    induction l with
    | nil => simp
    | cons _ _ ih => simp [hk, ih]; ring
  have hlen : (fuelBig xs).length = (xs.length + 2) ^ 12 * 2048 := by
    have hstep : ∀ {k : ℕ} (f : Bool → List ℕ), (∀ b, (f b).length = k) →
        ((true :: true :: xs).flatMap f).length = (xs.length + 2) * k :=
      fun f hf => by simpa [show (true :: true :: xs).length = xs.length + 2 from rfl] using h1 (true :: true :: xs) f _ hf
    unfold fuelBig
    rw [hstep _ fun _ => hstep _ fun _ => hstep _ fun _ => hstep _ fun _ =>
      hstep _ fun _ => hstep _ fun _ => hstep _ fun _ => hstep _ fun _ =>
      hstep _ fun _ => hstep _ fun _ => hstep _ fun _ => hstep _ fun _ => List.length_range]
    ring
  simp [fuelBigIdx, hlen]

-- 4.2 Clifford+T Toffoli (`ccx3`) and permutation embedding (`embedOp_permMat`)
lemma circUnitary_cons_mulVec {n : ℕ} (g : Instr n) (c : List (Instr n)) (v : Qubits n → ℂ) :
    (circUnitary (g :: c)).mulVec v =
      (circUnitary c).mulVec ((embedOp (instrApp g).gate.mat (instrApp g).wires).mulVec v) := by
  rw [circUnitary_cons, Matrix.mulVec_mulVec]

noncomputable def singleKet {n : ℕ} (x : Qubits n) : Qubits n → ℂ :=
  fun y => if y = x then 1 else 0

@[simp] lemma singleKet_apply {n : ℕ} (x y : Qubits n) :
    singleKet x y = if y = x then 1 else 0 := rfl

lemma singleKet_ext {n : ℕ} (M N : Matrix (Qubits n) (Qubits n) ℂ)
    (h : ∀ x, M.mulVec (singleKet x) = N.mulVec (singleKet x)) : M = N := by
  ext y z
  have := congrFun (h z) y
  simpa [Matrix.mulVec, dotProduct, singleKet] using this

lemma permMat_mulVec_singleKet {n : ℕ} (f : Qubits n → Qubits n) (x : Qubits n) :
    (permMat f).mulVec (singleKet x) = singleKet (f x) := by
  ext y
  simp [Matrix.mulVec, dotProduct, permMat, singleKet]

lemma permMat_mul {X Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) : permMat g * permMat f = permMat (g ∘ f) := by
  ext z x
  simp [permMat, Matrix.mul_apply]

lemma embedOp1_entry {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (Gate.ofMatrix1 M).mat (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  change (embedOp (k := 1) (M.submatrix (fun b => b 0) (fun b => b 0)) (wire1 i)) y z = _
  dsimp only [embedOp]
  rw [Matrix.of_apply]
  have hr : (∀ a ∉ Set.range ⇑(wire1 i), y a = z a) ↔ (∀ a : Fin n, a ≠ i → y a = z a) := by
    constructor
    · intro h a ha; apply h a
      simp only [wire1, Set.mem_range]; intro ⟨_, h0⟩; exact ha h0.symm
    · intro h a ha; apply h a
      simp only [wire1, Set.mem_range] at ha; intro heq; exact ha ⟨0, heq.symm⟩
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (hr.mpr hother), if_pos hother]; rfl
  · rw [if_neg (fun h => hother (hr.mp h)), if_neg hother]

lemma embedOp1_mulVec_single {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (x : Qubits n) :
    (embedOp (Gate.ofMatrix1 M).mat (wire1 i)).mulVec (singleKet x) =
      M false (x i) • singleKet (Function.update x i false) +
      M true (x i) • singleKet (Function.update x i true) := by
  ext y
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, singleKet]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one, embedOp1_entry]
    by_cases hother : ∀ a : Fin n, a ≠ i → y a = x a
    · rw [if_pos hother]
      have hyf : (y = Function.update x i false) ↔ y i = false := by
        constructor
        · intro h; simp [h]
        · intro hw; ext j; by_cases hj : j = i
          · subst hj; simp [hw]
          · simp [hj, hother j hj]
      have hyt : (y = Function.update x i true) ↔ y i = true := by
        constructor
        · intro h; simp [h]
        · intro hw; ext j; by_cases hj : j = i
          · subst hj; simp [hw]
          · simp [hj, hother j hj]
      cases hyi : y i
      · rw [if_pos (hyf.mpr hyi), if_neg (mt hyt.mp (by simp [hyi]))]; simp
      · rw [if_neg (mt hyf.mp (by simp [hyi])), if_pos (hyt.mpr hyi)]; simp
    · rw [if_neg hother]
      have h2 : y ≠ Function.update x i false := fun h => hother fun j hji => by
        have := congrFun h j; simp [hji] at this; exact this
      have h3 : y ≠ Function.update x i true := fun h => hother fun j hji => by
        have := congrFun h j; simp [hji] at this; exact this
      simp [h2, h3]
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ x) hm

lemma embedOp2_cnot_entry {n : ℕ} (i j : Fin n) (hij : i ≠ j) (y z : Qubits n) :
    embedOp (instrApp (Instr.cnot i j hij)).gate.mat (instrApp (Instr.cnot i j hij)).wires y z =
      if (∀ a : Fin n, a ≠ i → a ≠ j → y a = z a) ∧ y i = z i ∧ y j = (z j ^^ z i) then 1 else 0 := by
  change (embedOp (k := 2) (cnot.submatrix (fun b => (b 0, b 1)) (fun b => (b 0, b 1))) (wire2 i j hij)) y z = _
  dsimp only [embedOp]
  rw [Matrix.of_apply]
  have hr : (∀ a ∉ Set.range ⇑(wire2 i j hij), y a = z a) ↔ (∀ a : Fin n, a ≠ i → a ≠ j → y a = z a) := by
    constructor
    · intro h a hai haj; apply h a
      simp only [wire2, Set.mem_range, Fin.exists_fin_two]
      rintro (h0 | h1) <;> [exact hai h0.symm; exact haj h1.symm]
    · intro h a ha; apply h a <;> intro heq <;> apply ha <;>
        simp only [wire2, Set.mem_range, Fin.exists_fin_two]
      · exact Or.inl heq.symm
      · exact Or.inr heq.symm
  by_cases hother : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (hr.mpr hother)]
    change (if y i = z i ∧ y j = (z j ^^ z i) then (1 : ℂ) else 0) = _
    by_cases hy : y i = z i ∧ y j = (z j ^^ z i)
    · rw [if_pos hy, if_pos ⟨hother, hy⟩]
    · rw [if_neg hy, if_neg (fun ⟨_, h⟩ => hy h)]
  · rw [if_neg (fun h => hother (hr.mp h)), if_neg (fun ⟨h, _⟩ => hother h)]

lemma embedOp_cnot_mulVec_single {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x : Qubits n) :
    (embedOp (instrApp (Instr.cnot i j hij)).gate.mat (instrApp (Instr.cnot i j hij)).wires).mulVec (singleKet x) =
      singleKet (Function.update x j (xor (x i) (x j))) := by
  ext y
  simp only [Matrix.mulVec, dotProduct, singleKet]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one, embedOp2_cnot_entry]
    by_cases heq : y = Function.update x j (xor (x i) (x j))
    · subst heq
      have hcond : (∀ a : Fin n, a ≠ i → a ≠ j → Function.update x j (x i ^^ x j) a = x a) ∧
          Function.update x j (x i ^^ x j) i = x i ∧
          Function.update x j (x i ^^ x j) j = (x j ^^ x i) := by
        refine ⟨fun a _ haj => Function.update_of_ne haj _ x, Function.update_of_ne hij _ x, ?_⟩
        simp [Bool.xor_comm]
      rw [if_pos hcond, if_pos rfl]
    · rw [if_neg heq]
      by_cases hcond : (∀ a : Fin n, a ≠ i → a ≠ j → y a = x a) ∧ y i = x i ∧ y j = (x j ^^ x i)
      · exfalso; apply heq; ext k
        by_cases hkj : k = j
        · subst hkj; simp [hcond.2.2, Bool.xor_comm]
        · by_cases hki : k = i
          · subst hki; simp [Function.update_of_ne hij, hcond.2.1]
          · simp [Function.update_of_ne hkj, hcond.1 k hki hkj]
      · rw [if_neg hcond]
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ x) hm

noncomputable def ω8 : ℂ := Complex.exp (Complex.I * Real.pi / 4)

lemma ω8_sq : ω8 ^ 2 = Complex.I := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have harg : (↑(2 : ℕ) * (Complex.I * ↑Real.pi / 4)) = ↑(Real.pi / 2) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma h_mulVec {n : ℕ} (i : Fin n) (x : Qubits n) :
    (embedOp (instrApp (Instr.h i)).gate.mat (instrApp (Instr.h i)).wires).mulVec (singleKet x) =
      (√2 : ℂ)⁻¹ • singleKet (Function.update x i false) +
      cond (x i) (-(√2 : ℂ)⁻¹) (√2 : ℂ)⁻¹ • singleKet (Function.update x i true) := by
  rw [instrApp, embedOp1_mulVec_single]
  cases hxi : x i <;> simp [hadamard]

lemma s_mulVec {n : ℕ} (i : Fin n) (x : Qubits n) :
    (embedOp (instrApp (Instr.s i)).gate.mat (instrApp (Instr.s i)).wires).mulVec (singleKet x) =
      cond (x i) Complex.I 1 • singleKet x := by
  rw [instrApp, embedOp1_mulVec_single]
  cases hxi : x i
  · rw [← hxi, Function.update_eq_self]; simp [phaseS, hxi]
  · rw [← hxi, Function.update_eq_self]; simp [phaseS, hxi]

lemma t_mulVec {n : ℕ} (i : Fin n) (x : Qubits n) :
    (embedOp (instrApp (Instr.t i)).gate.mat (instrApp (Instr.t i)).wires).mulVec (singleKet x) =
      cond (x i) ω8 1 • singleKet x := by
  rw [instrApp, embedOp1_mulVec_single]
  cases hxi : x i
  · rw [← hxi, Function.update_eq_self]; simp [gateT, ω8, hxi]
  · rw [← hxi, Function.update_eq_self]; simp [gateT, ω8, hxi]

lemma x_mulVec {n : ℕ} (i : Fin n) (x : Qubits n) :
    (embedOp (instrApp (Instr.x i)).gate.mat (instrApp (Instr.x i)).wires).mulVec (singleKet x) =
      singleKet (Function.update x i (!x i)) := by
  rw [instrApp, embedOp1_mulVec_single]
  cases hxi : x i <;> simp [pauliX]

lemma x_eq_permMat {n : ℕ} (i : Fin n) :
    circUnitary [Instr.x i] = permMat (fun x : Qubits n => Function.update x i (!x i)) := by
  apply singleKet_ext
  intro x
  rw [circUnitary_cons_mulVec, circUnitary_nil, Matrix.one_mulVec, x_mulVec, permMat_mulVec_singleKet]

lemma cnot_eq_permMat {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [Instr.cnot i j hij] = permMat (fun x : Qubits n => Function.update x j (xor (x i) (x j))) := by
  apply singleKet_ext
  intro x
  rw [circUnitary_cons_mulVec, circUnitary_nil, Matrix.one_mulVec, embedOp_cnot_mulVec_single,
    permMat_mulVec_singleKet]

def ccxTdag3 (w : Fin 3) : List (Instr 3) := [.s w, .s w, .s w, .t w]

def ccx3 : List (Instr 3) :=
  ([.h 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ ccxTdag3 2 ++
  ([.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ ccxTdag3 2 ++
  ([.cnot 0 2 (by decide), .t 1, .t 2, .h 2, .cnot 0 1 (by decide), .t 0] : List (Instr 3)) ++ ccxTdag3 1 ++
  ([.cnot 0 1 (by decide)] : List (Instr 3))

lemma vec3_0 (a b c : Bool) : (![a, b, c] : Qubits 3) 0 = a := rfl
lemma vec3_1 (a b c : Bool) : (![a, b, c] : Qubits 3) 1 = b := rfl
lemma vec3_2 (a b c : Bool) : (![a, b, c] : Qubits 3) 2 = c := rfl
lemma update3_1 (a b c v : Bool) : Function.update (![a, b, c] : Qubits 3) 1 v = ![a, v, c] := by
  ext k; fin_cases k <;> rfl
lemma update3_2 (a b c v : Bool) : Function.update (![a, b, c] : Qubits 3) 2 v = ![a, b, v] := by
  ext k; fin_cases k <;> rfl
lemma half_inv_sq : ((√2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, ← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
lemma vec3_eq_iff (a1 b1 c1 a2 b2 c2 : Bool) :
    (![a1, b1, c1] : Qubits 3) = ![a2, b2, c2] ↔ a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma ccx3_mulVec_single (x : Qubits 3) :
    (circUnitary ccx3).mulVec (singleKet x) =
      singleKet (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  have hI6 : Complex.I ^ 6 = (-1 : ℂ) := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hI2]; norm_num
  have hw4 : ω8 ^ 4 = (-1 : ℂ) := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ω8_sq, hI2]
  have hx : x = ![x 0, x 1, x 2] := by ext k; fin_cases k <;> rfl
  rw [hx]; generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
  cases a <;> cases b <;> cases c <;>
    (simp only [ccx3, ccxTdag3, List.cons_append, List.nil_append,
       circUnitary_cons_mulVec, circUnitary_nil, Matrix.one_mulVec,
       h_mulVec, s_mulVec, t_mulVec, embedOp_cnot_mulVec_single,
       Matrix.mulVec_add, Matrix.mulVec_smul,
       vec3_0, vec3_1, vec3_2, update3_1, update3_2,
       Bool.true_xor, Bool.xor_false, Bool.xor_true,
       Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
       cond_true, cond_false, smul_smul, one_smul];
     ext y;
     have hy : y = ![y 0, y 1, y 2] := by ext k; fin_cases k <;> rfl;
     rw [hy]; generalize y 0 = y0; generalize y 1 = y1; generalize y 2 = y2;
     cases y0 <;> cases y1 <;> cases y2 <;>
       simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, singleKet_apply, vec3_eq_iff,
         Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
         mul_one, mul_zero, add_zero, zero_add];
     all_goals (try rfl);
     all_goals (ring_nf; try simp only [half_inv_sq, hI2, hI6, hw4, ω8_sq]; ring))

lemma ccx3_eq_permMat :
    circUnitary ccx3 = permMat (fun x : Qubits 3 => Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  apply singleKet_ext
  intro x
  rw [ccx3_mulVec_single, permMat_mulVec_singleKet]

noncomputable def liftEmb {k n : ℕ} (f : Qubits k → Qubits k) (e : Fin k ↪ Fin n) (z : Qubits n) : Qubits n :=
  fun a => if h : ∃ i : Fin k, e i = a then f (z ∘ e) h.choose else z a

lemma liftEmb_apply_emb {k n : ℕ} (f : Qubits k → Qubits k) (e : Fin k ↪ Fin n) (z : Qubits n) (i : Fin k) :
    liftEmb f e z (e i) = f (z ∘ e) i := by
  dsimp [liftEmb]
  have hex : ∃ j : Fin k, e j = e i := ⟨i, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact e.injective hex.choose_spec

lemma liftEmb_apply_not_mem {k n : ℕ} (f : Qubits k → Qubits k) (e : Fin k ↪ Fin n) (z : Qubits n)
    {a : Fin n} (ha : a ∉ Set.range e) : liftEmb f e z a = z a := by
  dsimp [liftEmb]
  rw [dif_neg (by simpa [Set.mem_range] using ha)]

lemma embedOp_permMat {k n : ℕ} (f : Qubits k → Qubits k) (e : Fin k ↪ Fin n) :
    embedOp (permMat f) e = permMat (liftEmb f e) := by
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  by_cases heq : y = liftEmb f e z
  · subst heq
    rw [if_pos rfl, if_pos (fun a ha => liftEmb_apply_not_mem f e z ha), if_pos]
    ext i; exact liftEmb_apply_emb f e z i
  · rw [if_neg heq]
    split_ifs with ha hf
    · exfalso; apply heq; ext a
      by_cases har : a ∈ Set.range e
      · rcases har with ⟨i, rfl⟩; rw [liftEmb_apply_emb]; exact congrFun hf i
      · rw [liftEmb_apply_not_mem f e z har]; exact ha a har
    · rfl
    · rfl

def emb3 {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin N where
  toFun := ![a, b, c]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

lemma ccxEmb_eq_permMat {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    circUnitary (mapCirc (emb3 a b c hab hac hbc) ccx3) =
      permMat (fun z : Qubits N => Function.update z c (z c ^^ (z a && z b))) := by
  rw [circUnitary_mapCirc', ccx3_eq_permMat, embedOp_permMat]
  congr 1
  ext z k
  have he0 : emb3 a b c hab hac hbc 0 = a := rfl
  have he1 : emb3 a b c hab hac hbc 1 = b := rfl
  have he2 : emb3 a b c hab hac hbc 2 = c := rfl
  by_cases hkc : k = c
  · have hrep : liftEmb (fun x => Function.update x 2 (x 2 ^^ (x 0 && x 1))) (emb3 a b c hab hac hbc) z k =
        liftEmb (fun x => Function.update x 2 (x 2 ^^ (x 0 && x 1))) (emb3 a b c hab hac hbc) z (emb3 a b c hab hac hbc 2) :=
      congrArg (liftEmb _ _ z) (hkc.trans he2.symm)
    rw [hrep, liftEmb_apply_emb]
    simp only [Function.comp_apply, he0, he1, he2, hkc, Function.update_self]
  · by_cases hka : k = a
    · have hrep : liftEmb (fun x => Function.update x 2 (x 2 ^^ (x 0 && x 1))) (emb3 a b c hab hac hbc) z k =
          liftEmb (fun x => Function.update x 2 (x 2 ^^ (x 0 && x 1))) (emb3 a b c hab hac hbc) z (emb3 a b c hab hac hbc 0) :=
        congrArg (liftEmb _ _ z) (hka.trans he0.symm)
      rw [hrep, liftEmb_apply_emb, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne hkc, Function.comp_apply, he0, hka]
    · by_cases hkb : k = b
      · have hrep : liftEmb (fun x => Function.update x 2 (x 2 ^^ (x 0 && x 1))) (emb3 a b c hab hac hbc) z k =
            liftEmb (fun x => Function.update x 2 (x 2 ^^ (x 0 && x 1))) (emb3 a b c hab hac hbc) z (emb3 a b c hab hac hbc 1) :=
          congrArg (liftEmb _ _ z) (hkb.trans he1.symm)
        rw [hrep, liftEmb_apply_emb, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
          Function.update_of_ne hkc, Function.comp_apply, he1, hkb]
      · have hnot : k ∉ Set.range (emb3 a b c hab hac hbc) := by
          simp only [Set.mem_range, emb3]
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hka hi.symm
          · exact hkb hi.symm
          · exact hkc hi.symm
        rw [liftEmb_apply_not_mem _ _ _ hnot, Function.update_of_ne hkc]

-- 4.3 Raw reversible gates (`RG := ℕ × ℕ × ℕ × ℕ`) and Clifford+T compilation
abbrev RG := ℕ × ℕ × ℕ × ℕ

def evalRG1 (g : RG) (x : ℕ → Bool) : ℕ → Bool :=
  if g.1 = 0 then fun w => if w = g.2.1 then !(x w) else x w
  else if g.1 = 1 then
    if g.2.1 = g.2.2.1 then x
    else fun w => if w = g.2.2.1 then xor (x g.2.1) (x w) else x w
  else if g.1 = 2 then
    if g.2.1 = g.2.2.1 ∨ g.2.1 = g.2.2.2 ∨ g.2.2.1 = g.2.2.2 then x
    else fun w => if w = g.2.2.2 then xor (x w) (x g.2.1 && x g.2.2.1) else x w
  else x

def evalRGs (gs : List RG) (x : ℕ → Bool) : ℕ → Bool :=
  gs.foldl (fun st g => evalRG1 g st) x

lemma evalRG1_involution (g : RG) (x : ℕ → Bool) : evalRG1 g (evalRG1 g x) = x := by
  rcases g with ⟨op, a, b, c⟩
  dsimp only [evalRG1]
  by_cases h0 : op = 0
  · simp only [h0, ↓reduceIte]; ext w; by_cases hw : w = a <;> simp [hw]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : op = 1
    · simp only [h1, ↓reduceIte]
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte]; ext w; by_cases hw : w = b
        · subst hw; simp [hab]
        · simp [hw]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : op = 2
      · simp only [h2, ↓reduceIte]
        by_cases hne : a = b ∨ a = c ∨ b = c
        · simp [hne]
        · simp only [hne, ↓reduceIte]; push Not at hne
          ext w; by_cases hw : w = c
          · subst hw; simp [hne.2.1, hne.2.2]
          · simp [hw]
      · simp [h2]

lemma evalRGs_append (a b : List RG) (x : ℕ → Bool) :
    evalRGs (a ++ b) x = evalRGs b (evalRGs a x) := by
  simp [evalRGs, List.foldl_append]

lemma evalRG1_x (a : ℕ) (x : ℕ → Bool) :
    evalRG1 (0, a, 0, 0) x = fun w => if w = a then !(x w) else x w := by
  simp [evalRG1]

lemma evalRG1_cnot (a b : ℕ) (hab : a ≠ b) (x : ℕ → Bool) :
    evalRG1 (1, a, b, 0) x = fun w => if w = b then xor (x a) (x w) else x w := by
  simp [evalRG1, hab]

lemma evalRG1_ccx (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : ℕ → Bool) :
    evalRG1 (2, a, b, c) x = fun w => if w = c then xor (x w) (x a && x b) else x w := by
  simp [evalRG1, hab, hac, hbc]

lemma evalRGs_reverse_cancel (gs : List RG) (x : ℕ → Bool) :
    evalRGs (gs ++ gs.reverse) x = x := by
  induction gs generalizing x with
  | nil => simp [evalRGs]
  | cons g tl ih =>
    rw [List.cons_append, List.reverse_cons,
      show g :: (tl ++ (tl.reverse ++ [g])) = ([g] ++ (tl ++ tl.reverse)) ++ [g] by simp,
      evalRGs_append, evalRGs_append]
    have h1 : evalRGs [g] x = evalRG1 g x := rfl
    rw [h1, ih (evalRG1 g x)]
    exact evalRG1_involution g x

def rgTarget (g : RG) : ℕ :=
  if g.1 = 0 then g.2.1 else if g.1 = 1 then g.2.2.1 else g.2.2.2

lemma evalRG1_frame (g : RG) (x : ℕ → Bool) {w : ℕ} (hw : w ≠ rgTarget g) :
    evalRG1 g x w = x w := by
  dsimp only [evalRG1, rgTarget] at hw ⊢
  split_ifs <;> simp_all

lemma evalRGs_frame (gs : List RG) (x : ℕ → Bool) {w : ℕ} (hw : ∀ g ∈ gs, w ≠ rgTarget g) :
    evalRGs gs x w = x w := by
  induction gs generalizing x with
  | nil => rfl
  | cons g tl ih =>
    rw [evalRGs, List.foldl_cons]
    have h1 := ih (evalRG1 g x) (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))
    simp only [evalRGs] at h1
    rw [h1, evalRG1_frame g x (hw g List.mem_cons_self)]

def validRG (N : ℕ) (g : RG) : Prop :=
  (g.1 = 0 ∧ g.2.1 < N) ∨
  (g.1 = 1 ∧ g.2.1 < N ∧ g.2.2.1 < N ∧ g.2.1 ≠ g.2.2.1) ∨
  (g.1 = 2 ∧ g.2.1 < N ∧ g.2.2.1 < N ∧ g.2.2.2 < N ∧
    g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2)

lemma validRG_reverse {N : ℕ} {gs : List RG} (h : ∀ g ∈ gs, validRG N g) :
    ∀ g ∈ gs.reverse, validRG N g :=
  fun g hg => h g (List.mem_reverse.mp hg)

lemma validRG_mono {N M : ℕ} (hNM : N ≤ M) {g : RG} (hg : validRG N g) : validRG M g := by
  rcases hg with ⟨h0, h1⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨h0, lt_of_lt_of_le h1 hNM⟩
  · exact Or.inr (Or.inl ⟨h0, lt_of_lt_of_le h1 hNM, lt_of_lt_of_le h2 hNM, h3⟩)
  · exact Or.inr (Or.inr ⟨h0, lt_of_lt_of_le h1 hNM, lt_of_lt_of_le h2 hNM, lt_of_lt_of_le h3 hNM, h4, h5, h6⟩)

def compileRG1ToRaw (g : RG) : List (ℕ × ℕ × ℕ) :=
  let a := g.2.1; let b := g.2.2.1; let c := g.2.2.2
  if g.1 = 0 then [(3, a, 0)]
  else if g.1 = 1 then [(4, a, b)]
  else if g.1 = 2 then
    [(0, c, 0), (4, b, c), (1, c, 0), (1, c, 0), (1, c, 0), (2, c, 0),
     (4, a, c), (2, c, 0), (4, b, c), (1, c, 0), (1, c, 0), (1, c, 0), (2, c, 0),
     (4, a, c), (2, b, 0), (2, c, 0), (0, c, 0), (4, a, b), (2, a, 0),
     (1, b, 0), (1, b, 0), (1, b, 0), (2, b, 0), (4, a, b)]
  else []

@[fun_prop] lemma poly_compileRG1ToRaw : Automatic.Poly compileRG1ToRaw := by
  have hg1 : Automatic.Poly (fun g : RG => g.1) := by fun_prop
  have ha : Automatic.Poly (fun g : RG => g.2.1) := by fun_prop
  have hb : Automatic.Poly (fun g : RG => g.2.2.1) := by fun_prop
  have hc : Automatic.Poly (fun g : RG => g.2.2.2) := by fun_prop
  have z : Automatic.Poly (fun _ : RG => (0 : ℕ)) := Automatic.Poly.const 0
  have mk (op : ℕ) (x y : RG → ℕ) (hx : Automatic.Poly x) (hy : Automatic.Poly y) :
      Automatic.Poly (fun g : RG => (op, x g, y g)) :=
    (Automatic.Poly.const op).pair (hx.pair hy)
  have h0 : Automatic.Poly (fun g : RG => [(3, g.2.1, 0)]) :=
    poly_cons_comp (mk 3 _ _ ha z) (Automatic.Poly.const [])
  have h1 : Automatic.Poly (fun g : RG => [(4, g.2.1, g.2.2.1)]) :=
    poly_cons_comp (mk 4 _ _ ha hb) (Automatic.Poly.const [])
  have h2 : Automatic.Poly (fun g : RG =>
      [(0, g.2.2.2, 0), (4, g.2.2.1, g.2.2.2), (1, g.2.2.2, 0), (1, g.2.2.2, 0), (1, g.2.2.2, 0), (2, g.2.2.2, 0),
       (4, g.2.1, g.2.2.2), (2, g.2.2.2, 0), (4, g.2.2.1, g.2.2.2), (1, g.2.2.2, 0), (1, g.2.2.2, 0), (1, g.2.2.2, 0), (2, g.2.2.2, 0),
       (4, g.2.1, g.2.2.2), (2, g.2.2.1, 0), (2, g.2.2.2, 0), (0, g.2.2.2, 0), (4, g.2.1, g.2.2.1), (2, g.2.1, 0),
       (1, g.2.2.1, 0), (1, g.2.2.1, 0), (1, g.2.2.1, 0), (2, g.2.2.1, 0), (4, g.2.1, g.2.2.1)]) := by
    let t0c := mk 0 _ _ hc z; let t1c := mk 1 _ _ hc z; let t2c := mk 2 _ _ hc z
    let t1b := mk 1 _ _ hb z; let t2b := mk 2 _ _ hb z; let t2a := mk 2 _ _ ha z
    let t4bc := mk 4 _ _ hb hc; let t4ac := mk 4 _ _ ha hc; let t4ab := mk 4 _ _ ha hb
    exact poly_cons_comp t0c (poly_cons_comp t4bc (poly_cons_comp t1c (poly_cons_comp t1c
      (poly_cons_comp t1c (poly_cons_comp t2c (poly_cons_comp t4ac (poly_cons_comp t2c
      (poly_cons_comp t4bc (poly_cons_comp t1c (poly_cons_comp t1c (poly_cons_comp t1c
      (poly_cons_comp t2c (poly_cons_comp t4ac (poly_cons_comp t2b (poly_cons_comp t2c
      (poly_cons_comp t0c (poly_cons_comp t4ab (poly_cons_comp t2a (poly_cons_comp t1b
      (poly_cons_comp t1b (poly_cons_comp t1b (poly_cons_comp t2b (poly_cons_comp t4ab
      (Automatic.Poly.const []))))))))))))))))))))))))
  have hb2 := poly_ite_of_bool (fun g : RG => g.1 = 2)
    (poly_eq_comp hg1 (Automatic.Poly.const 2)) h2 (Automatic.Poly.const []) (fun _ => by simp)
  have hb1 := poly_ite_of_bool (fun g : RG => g.1 = 1)
    (poly_eq_comp hg1 (Automatic.Poly.const 1)) h1 hb2 (fun _ => by simp)
  exact poly_ite_of_bool (fun g : RG => g.1 = 0)
    (poly_eq_comp hg1 (Automatic.Poly.const 0)) h0 hb1 (fun _ => by simp)

def compileRG1 (N : ℕ) (g : RG) (hg : validRG N g) : List (Instr N) :=
  if h0 : g.1 = 0 then
    have hlt : g.2.1 < N := by
      rcases hg with ⟨_, h⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> [exact h; omega; omega]
    [Instr.x ⟨g.2.1, hlt⟩]
  else if h1 : g.1 = 1 then
    have h : g.2.1 < N ∧ g.2.2.1 < N ∧ g.2.1 ≠ g.2.2.1 := by
      rcases hg with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ <;> [omega; exact h'; omega]
    [Instr.cnot ⟨g.2.1, h.1⟩ ⟨g.2.2.1, h.2.1⟩ (fun heq => h.2.2 (congrArg Fin.val heq))]
  else
    have h : g.2.1 < N ∧ g.2.2.1 < N ∧ g.2.2.2 < N ∧ g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2 := by
      rcases hg with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ <;> [omega; omega; exact h']
    mapCirc (emb3 ⟨g.2.1, h.1⟩ ⟨g.2.2.1, h.2.1⟩ ⟨g.2.2.2, h.2.2.1⟩
      (fun heq => h.2.2.2.1 (congrArg Fin.val heq))
      (fun heq => h.2.2.2.2.1 (congrArg Fin.val heq))
      (fun heq => h.2.2.2.2.2 (congrArg Fin.val heq))) ccx3

def compileRGs (N : ℕ) : (gs : List RG) → (∀ g ∈ gs, validRG N g) → List (Instr N)
  | [], _ => []
  | g :: gs, hgs =>
      compileRG1 N g (hgs g List.mem_cons_self) ++
      compileRGs N gs (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))

lemma compileRG1_map_toRaw {N : ℕ} (g : RG) (hg : validRG N g) :
    (compileRG1 N g hg).map toRawInstr = compileRG1ToRaw g := by
  have he0 : ∀ a b c : Fin N, ∀ h1 h2 h3, ((emb3 a b c h1 h2 h3 0 : Fin N) : ℕ) = a.val := fun _ _ _ _ _ _ => rfl
  have he1 : ∀ a b c : Fin N, ∀ h1 h2 h3, ((emb3 a b c h1 h2 h3 1 : Fin N) : ℕ) = b.val := fun _ _ _ _ _ _ => rfl
  have he2 : ∀ a b c : Fin N, ∀ h1 h2 h3, ((emb3 a b c h1 h2 h3 2 : Fin N) : ℕ) = c.val := fun _ _ _ _ _ _ => rfl
  unfold compileRG1 compileRG1ToRaw
  split_ifs with h0 h1 hg2
  · simp [toRawInstr]
  · simp [toRawInstr]
  · simp [ccx3, ccxTdag3, mapCirc, mapInstr, toRawInstr, he0, he1, he2]
  · rcases hg with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact absurd h' h0
    · exact absurd h' h1
    · exact absurd h' hg2

lemma compileRGs_map_toRaw {N : ℕ} (gs : List RG) (hgs : ∀ g ∈ gs, validRG N g) :
    (compileRGs N gs hgs).map toRawInstr = gs.flatMap compileRG1ToRaw := by
  induction gs with
  | nil => rfl
  | cons g tl ih =>
    simp only [compileRGs, List.map_append, List.flatMap_cons]
    rw [compileRG1_map_toRaw, ih]

lemma compileRGs_length {N : ℕ} (gs : List RG) (hgs : ∀ g ∈ gs, validRG N g) :
    (compileRGs N gs hgs).length ≤ 24 * gs.length := by
  induction gs with
  | nil => simp [compileRGs]
  | cons g tl ih =>
    simp only [compileRGs, List.length_append, List.length_cons]
    have hlen1 : (compileRG1 N g (hgs g List.mem_cons_self)).length ≤ 24 := by
      rw [← List.length_map (f := toRawInstr), compileRG1_map_toRaw]
      dsimp only [compileRG1ToRaw]; split_ifs <;> simp
    have ih' := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    omega

lemma compileRG1_unitary {N : ℕ} (g : RG) (hg : validRG N g) :
    circUnitary (compileRG1 N g hg) =
      permMat (fun x : Qubits N => fun i =>
        evalRG1 g (fun k => if hk : k < N then x ⟨k, hk⟩ else false) i.val) := by
  unfold compileRG1
  split_ifs with h0 h1
  · have hg0 : g.2.1 < N := by rcases hg with ⟨_, h⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> [exact h; omega; omega]
    rw [x_eq_permMat]; congr 1; ext x i
    dsimp only [evalRG1]; rw [if_pos h0]
    by_cases hi : i.val = g.2.1
    · have hi' : i = ⟨g.2.1, hg0⟩ := Fin.ext hi
      simp [hi', hg0]
    · have hi' : i ≠ ⟨g.2.1, hg0⟩ := fun h => hi (congrArg Fin.val h)
      simp [hi, hi']
  · rw [cnot_eq_permMat]; congr 1; ext x i
    have h : g.2.1 < N ∧ g.2.2.1 < N ∧ g.2.1 ≠ g.2.2.1 := by
      rcases hg with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ <;> [omega; exact h'; omega]
    dsimp only [evalRG1]; rw [if_neg h0, if_pos h1, if_neg h.2.2]
    by_cases hi : i.val = g.2.2.1
    · have hi' : i = ⟨g.2.2.1, h.2.1⟩ := Fin.ext hi
      simp [hi, hi', Function.update_apply, h.1, h.2.1]
    · have hi' : i ≠ ⟨g.2.2.1, h.2.1⟩ := fun he => hi (congrArg Fin.val he)
      simp [hi, hi', Function.update_apply]
  · rw [ccxEmb_eq_permMat]; congr 1; ext x i
    have h : g.2.1 < N ∧ g.2.2.1 < N ∧ g.2.2.2 < N ∧ g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2 := by
      rcases hg with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ <;> [omega; omega; exact h']
    have hg2 : g.1 = 2 := by
      rcases hg with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> [omega; omega; exact h']
    dsimp only [evalRG1]
    rw [if_neg h0, if_neg h1, if_pos hg2,
      if_neg (by push Not; exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]
    by_cases hi : i.val = g.2.2.2
    · have hi' : i = ⟨g.2.2.2, h.2.2.1⟩ := Fin.ext hi
      simp [hi, hi', Function.update_apply, h.1, h.2.1, h.2.2.1]
    · have hi' : i ≠ ⟨g.2.2.2, h.2.2.1⟩ := fun he => hi (congrArg Fin.val he)
      simp [hi, hi', Function.update_apply]

@[simp] lemma evalRG1_of_0 {g : RG} (h : g.1 = 0) (x : ℕ → Bool) :
    evalRG1 g x = fun w => if w = g.2.1 then !(x w) else x w := by
  simp [evalRG1, h]

@[simp] lemma evalRG1_of_1 {g : RG} (h : g.1 = 1) (x : ℕ → Bool) :
    evalRG1 g x = if g.2.1 = g.2.2.1 then x else fun w => if w = g.2.2.1 then xor (x g.2.1) (x w) else x w := by
  simp [evalRG1, h]

@[simp] lemma evalRG1_of_2 {g : RG} (h : g.1 = 2) (x : ℕ → Bool) :
    evalRG1 g x = if g.2.1 = g.2.2.1 ∨ g.2.1 = g.2.2.2 ∨ g.2.2.1 = g.2.2.2 then x
      else fun w => if w = g.2.2.2 then xor (x w) (x g.2.1 && x g.2.2.1) else x w := by
  simp [evalRG1, h]

@[simp] lemma evalRG1_of_else {g : RG} (h0 : g.1 ≠ 0) (h1 : g.1 ≠ 1) (h2 : g.1 ≠ 2) (x : ℕ → Bool) :
    evalRG1 g x = x := by
  simp [evalRG1, h0, h1, h2]

lemma evalRG1_ext_lt {N : ℕ} {g : RG} (hg : validRG N g) (x y : ℕ → Bool)
    (hxy : ∀ k < N, x k = y k) (k : ℕ) (hk : k < N) :
    evalRG1 g x k = evalRG1 g y k := by
  rcases hg with ⟨h0, h1⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3, h4, h5, h6⟩
  · rw [evalRG1_of_0 h0, evalRG1_of_0 h0]
    by_cases hkw : k = g.2.1
    · subst hkw; simp [hxy _ hk]
    · simp [hkw, hxy k hk]
  · rw [evalRG1_of_1 h0, evalRG1_of_1 h0, if_neg h3, if_neg h3]
    by_cases hkw : k = g.2.2.1
    · subst hkw; simp [hxy _ hk, hxy _ h1]
    · simp [hkw, hxy k hk]
  · have hneeq : ¬(g.2.1 = g.2.2.1 ∨ g.2.1 = g.2.2.2 ∨ g.2.2.1 = g.2.2.2) := by
      push Not; exact ⟨h4, h5, h6⟩
    rw [evalRG1_of_2 h0, evalRG1_of_2 h0, if_neg hneeq, if_neg hneeq]
    by_cases hkw : k = g.2.2.2
    · subst hkw; simp [hxy _ hk, hxy _ h1, hxy _ h2]
    · simp [hkw, hxy k hk]

lemma evalRGs_ext_lt {N : ℕ} {gs : List RG} (hgs : ∀ g ∈ gs, validRG N g) (x y : ℕ → Bool)
    (hxy : ∀ k < N, x k = y k) (k : ℕ) (hk : k < N) :
    evalRGs gs x k = evalRGs gs y k := by
  induction gs generalizing x y with
  | nil => exact hxy k hk
  | cons g tl ih =>
    simp only [evalRGs, List.foldl_cons]
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (evalRG1 g x) (evalRG1 g y)
      (fun j hj => evalRG1_ext_lt (hgs g List.mem_cons_self) x y hxy j hj)

lemma compileRGs_unitary {N : ℕ} (gs : List RG) (hgs : ∀ g ∈ gs, validRG N g) :
    circUnitary (compileRGs N gs hgs) =
      permMat (fun x : Qubits N => fun i =>
        evalRGs gs (fun k => if hk : k < N then x ⟨k, hk⟩ else false) i.val) := by
  induction gs with
  | nil =>
    simp only [compileRGs, circUnitary_nil, evalRGs, List.foldl_nil]
    ext y x
    have hx : (fun i : Fin N => if hk : i.val < N then x ⟨i.val, hk⟩ else false) = x :=
      funext fun i => dif_pos i.isLt
    simp [Matrix.one_apply, permMat, hx]
  | cons g tl ih =>
    simp only [compileRGs, circUnitary_append, evalRGs, List.foldl_cons]
    rw [ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')), compileRG1_unitary, permMat_mul]
    congr 1; ext x i
    apply evalRGs_ext_lt (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · intro k hk
      simp [hk]
    · exact i.isLt

-- 4.4 Binary register arithmetic & carry/adder/comparator/mod-ladder circuits
def bitsNat (x : ℕ → Bool) (off m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, if x (off + k) then 2 ^ k else 0

lemma bitsNat_lt (x : ℕ → Bool) (off m : ℕ) : bitsNat x off m < 2 ^ m := by
  induction m with
  | zero => simp [bitsNat]
  | succ m ih =>
    rw [bitsNat, Finset.sum_range_succ, pow_succ']
    change bitsNat x off m + (if x (off + m) then 2 ^ m else 0) < 2 * 2 ^ m
    split_ifs <;> omega

lemma testBit_bitsNat (x : ℕ → Bool) (off m k : ℕ) (hk : k < m) :
    Nat.testBit (bitsNat x off m) k = x (off + k) := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [bitsNat, Finset.sum_range_succ]
    change Nat.testBit (bitsNat x off m + (if x (off + m) then 2 ^ m else 0)) k = _
    by_cases hkm : k < m
    · rw [← ih k hkm]
      have hdvd : 2 ^ m = 2 ^ k * (2 * 2 ^ (m - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      cases hxm : x (off + m)
      · simp
      · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        rw [hdvd, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k), Nat.add_mul_mod_self_left]
    · have heq : k = m := by omega
      subst heq
      have hlt := bitsNat_lt x off k
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases hxk : x (off + k)
      · simp [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte]
        have hrew : bitsNat x off k + 2 ^ k = 2 ^ k * 1 + bitsNat x off k := by ring
        rw [hrew, Nat.mul_add_div (by positivity : 0 < 2 ^ k), Nat.div_eq_of_lt hlt]
        simp

lemma bitsNat_eq_of_testBit (x : ℕ → Bool) (off m n : ℕ) (hn : n < 2 ^ m)
    (h : ∀ k < m, x (off + k) = n.testBit k) : bitsNat x off m = n := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < m
  · rw [testBit_bitsNat x off m k hk, h k hk]
  · have h1 : (bitsNat x off m).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsNat_lt x off m) (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : n.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

def carryBit (x y c : Bool) : Bool := (x && y) || ((x || y) && c)

def natCarry (a K k : ℕ) : Bool := decide (2 ^ k ≤ a % 2 ^ k + K % 2 ^ k)

lemma natCarry_zero (a K : ℕ) : natCarry a K 0 = false := by
  simp [natCarry, Nat.mod_one]

lemma mod_two_pow_succ (n k : ℕ) :
    n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * (n / 2 ^ k % 2) := by
  have h1 : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
  have h2 : n / 2 ^ k = 2 * (n / 2 ^ (k + 1)) + n / 2 ^ k % 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod (n / 2 ^ k) 2).symm
  have hdiv : n = 2 ^ (k + 1) * (n / 2 ^ (k + 1)) + (n % 2 ^ k + 2 ^ k * (n / 2 ^ k % 2)) := by
    calc n = 2 ^ k * (2 * (n / 2 ^ (k + 1)) + n / 2 ^ k % 2) + n % 2 ^ k := by
          conv_lhs => rw [h1, h2]
      _ = _ := by rw [pow_succ]; ring
  have hm1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hlt : n % 2 ^ k + 2 ^ k * (n / 2 ^ k % 2) < 2 ^ (k + 1) := by
    rw [pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> rw [h] <;> omega
  conv_lhs => rw [hdiv]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma natCarry_succ (a K k : ℕ) :
    natCarry a K (k + 1) = carryBit (a.testBit k) (K.testBit k) (natCarry a K k) := by
  unfold natCarry carryBit
  have hbit_rew : ∀ n : ℕ, n % 2 ^ (k + 1) = n % 2 ^ k + (if n.testBit k then 2 ^ k else 0) := fun n => by
    rw [mod_two_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]
  have ha := hbit_rew a
  have hK := hbit_rew K
  have ha_lt : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hK_lt : K % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  rw [ha, hK, pow_succ']
  cases a.testBit k <;> cases K.testBit k <;> by_cases hc : 2 ^ k ≤ a % 2 ^ k + K % 2 ^ k <;>
    simp [hc] <;> omega

lemma testBit_add (a K k : ℕ) :
    (a + K).testBit k = xor (xor (a.testBit k) (K.testBit k)) (natCarry a K k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  unfold natCarry
  have ha_eq : a = 2 ^ (k + 1) * (a / 2 ^ (k + 1)) + a % 2 ^ (k + 1) := (Nat.div_add_mod a _).symm
  have hK_eq : K = 2 ^ (k + 1) * (K / 2 ^ (k + 1)) + K % 2 ^ (k + 1) := (Nat.div_add_mod K _).symm
  have ha1 : a % 2 ^ (k + 1) = a % 2 ^ k + 2 ^ k * (a / 2 ^ k % 2) := mod_two_pow_succ a k
  have hK1 : K % 2 ^ (k + 1) = K % 2 ^ k + 2 ^ k * (K / 2 ^ k % 2) := mod_two_pow_succ K k
  have h2pos : 0 < 2 ^ k := by positivity
  have hsum : (a + K) / 2 ^ k =
      2 * (a / 2 ^ (k + 1) + K / 2 ^ (k + 1)) +
        (a / 2 ^ k % 2 + K / 2 ^ k % 2 + (a % 2 ^ k + K % 2 ^ k) / 2 ^ k) := by
    conv_lhs => rw [ha_eq, hK_eq, ha1, hK1]
    have hrew : 2 ^ (k + 1) * (a / 2 ^ (k + 1)) + (a % 2 ^ k + 2 ^ k * (a / 2 ^ k % 2)) +
        (2 ^ (k + 1) * (K / 2 ^ (k + 1)) + (K % 2 ^ k + 2 ^ k * (K / 2 ^ k % 2))) =
        2 ^ k * (2 * (a / 2 ^ (k + 1) + K / 2 ^ (k + 1)) + (a / 2 ^ k % 2 + K / 2 ^ k % 2)) +
        (a % 2 ^ k + K % 2 ^ k) := by
      rw [pow_succ]; ring
    rw [hrew, Nat.mul_add_div h2pos]
    omega
  rw [hsum, Nat.mul_add_mod]
  have ha_lt : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ h2pos
  have hK_lt : K % 2 ^ k < 2 ^ k := Nat.mod_lt _ h2pos
  have hdiv_c : (a % 2 ^ k + K % 2 ^ k) / 2 ^ k = if 2 ^ k ≤ a % 2 ^ k + K % 2 ^ k then 1 else 0 := by
    split_ifs with h
    · have h1 : a % 2 ^ k + K % 2 ^ k = 2 ^ k * 1 + (a % 2 ^ k + K % 2 ^ k - 2 ^ k) := by omega
      rw [h1, Nat.mul_add_div h2pos, Nat.div_eq_of_lt (by omega)]
    · exact Nat.div_eq_of_lt (by omega)
  rw [hdiv_c]
  have ha_m : a / 2 ^ k % 2 = 0 ∨ a / 2 ^ k % 2 = 1 := by omega
  have hK_m : K / 2 ^ k % 2 = 0 ∨ K / 2 ^ k % 2 = 1 := by omega
  rcases ha_m with ha0 | ha0 <;> rcases hK_m with hK0 | hK0 <;>
    by_cases hc : 2 ^ k ≤ a % 2 ^ k + K % 2 ^ k <;> simp [ha0, hK0, hc]

def computeOrBit (a b tmp : ℕ) : List RG :=
  [(0, a, 0, 0), (0, b, 0, 0), (2, a, b, tmp), (0, tmp, 0, 0), (0, a, 0, 0), (0, b, 0, 0)]

lemma computeOrBit_spec (a b tmp : ℕ) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (x : ℕ → Bool) :
    evalRGs (computeOrBit a b tmp) x =
      fun w => if w = tmp then xor (x tmp) (x a || x b) else x w := by
  ext w
  simp only [computeOrBit, evalRGs, List.foldl_cons, List.foldl_nil,
    evalRG1_x, evalRG1_ccx a b tmp hab hat hbt]
  by_cases hw : w = tmp
  · subst hw; simp [hab, hab.symm, hat, hat.symm, hbt, hbt.symm]
    cases x w <;> cases x a <;> cases x b <;> rfl
  · by_cases hwa : w = a <;> by_cases hwb : w = b <;>
      simp [hw, hwa, hwb, hab, hab.symm, hat, hat.symm, hbt, hbt.symm]

lemma computeOrBit_reverse_spec (a b tmp : ℕ) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (x : ℕ → Bool) :
    evalRGs (computeOrBit a b tmp).reverse x =
      fun w => if w = tmp then xor (x tmp) (x a || x b) else x w := by
  ext w
  simp only [computeOrBit, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    evalRGs, List.foldl_cons, List.foldl_nil, evalRG1_x, evalRG1_ccx a b tmp hab hat hbt]
  by_cases hw : w = tmp
  · subst hw; simp [hab, hab.symm, hat, hat.symm, hbt, hbt.symm]
    cases x w <;> cases x a <;> cases x b <;> rfl
  · by_cases hwa : w = a <;> by_cases hwb : w = b <;>
      simp [hw, hwa, hwb, hab, hab.symm, hat, hat.symm, hbt, hbt.symm]

def cAddStepFwd (fuel : List ℕ) (ctrl reg K carryOff tmp k : ℕ) : List RG :=
  let ck := bitAt fuel K k
  if k = 0 then
    if ck then [(2, ctrl, reg + 0, carryOff + 1)] else []
  else
    if ck then
      computeOrBit (reg + k) (carryOff + k) tmp ++
      [(2, ctrl, tmp, carryOff + (k + 1))] ++
      (computeOrBit (reg + k) (carryOff + k) tmp).reverse
    else [(2, reg + k, carryOff + k, carryOff + (k + 1))]

def cAddCarriesFwd (fuel : List ℕ) (m ctrl reg K carryOff tmp : ℕ) : List RG :=
  (rangeFuel fuel (m - 1)).flatMap (fun k => cAddStepFwd fuel ctrl reg K carryOff tmp k)

def cAddSumBwd (fuel : List ℕ) (m ctrl reg K carryOff tmp : ℕ) : List RG :=
  (rangeFuel fuel m).flatMap fun step =>
    let k := m - 1 - step
    (if k < m - 1 then (cAddStepFwd fuel ctrl reg K carryOff tmp k).reverse else []) ++
    (if bitAt fuel K k then [(1, ctrl, reg + k, 0)] else []) ++
    (if 0 < k then [(1, carryOff + k, reg + k, 0)] else [])

def cAddConst (fuel : List ℕ) (m ctrl reg K carryOff tmp : ℕ) : List RG :=
  cAddCarriesFwd fuel m ctrl reg K carryOff tmp ++ cAddSumBwd fuel m ctrl reg K carryOff tmp

@[fun_prop] lemma poly_cAddStepFwd_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {ctrl reg K carryOff tmp k : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (hr : Automatic.Poly reg)
    (hK : Automatic.Poly K) (hco : Automatic.Poly carryOff) (ht : Automatic.Poly tmp)
    (hk : Automatic.Poly k) :
    Automatic.Poly (fun x => cAddStepFwd (fuel x) (ctrl x) (reg x) (K x) (carryOff x) (tmp x) (k x)) := by
  have hck := poly_bitAt_comp hf hK hk
  have z : Automatic.Poly (fun _ : α => (0 : ℕ)) := Automatic.Poly.const 0
  have mk (op : ℕ) {a b c : α → ℕ} (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc' : Automatic.Poly c) :
      Automatic.Poly (fun x => [(op, a x, b x, c x)]) :=
    poly_cons_comp ((Automatic.Poly.const op).pair (ha.pair (hb.pair hc'))) (Automatic.Poly.const [])
  have hrk := poly_add_comp hr hk
  have hck1 := poly_add_comp hco hk
  have hck2 := poly_add_comp hco (poly_add_comp hk (Automatic.Poly.const 1))
  have hco1 := poly_add_comp hco (Automatic.Poly.const 1)
  have hbr0t := mk 2 hc (poly_add_comp hr z) hco1
  have hbr0 := poly_ite_of_bool (fun x => bitAt (fuel x) (K x) (k x) = true) hck
    hbr0t (Automatic.Poly.const []) (fun _ => by simp)
  have hor : Automatic.Poly (fun x => computeOrBit (reg x + k x) (carryOff x + k x) (tmp x)) := by
    have xa := mk 0 hrk z z
    have xb := mk 0 hck1 z z
    have xt := mk 0 ht z z
    have xab := mk 2 hrk hck1 ht
    exact poly_append_comp xa (poly_append_comp xb (poly_append_comp xab
      (poly_append_comp xt (poly_append_comp xa xb))))
  have hbr1t := poly_append_comp hor
    (poly_append_comp (mk 2 hc ht hck2) (poly_listReverse_comp hor))
  have hbr1f := mk 2 hrk hck1 hck2
  have hbr1 := poly_ite_of_bool (fun x => bitAt (fuel x) (K x) (k x) = true) hck
    hbr1t hbr1f (fun _ => by simp)
  exact poly_ite_of_bool (fun x => k x = 0) (poly_eq_comp hk z) hbr0 hbr1 (fun _ => by simp)

@[fun_prop] lemma poly_cAddConst_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {m ctrl reg K carryOff tmp : α → ℕ}
    (hf : Automatic.Poly fuel) (hm : Automatic.Poly m) (hc : Automatic.Poly ctrl)
    (hr : Automatic.Poly reg) (hK : Automatic.Poly K) (hco : Automatic.Poly carryOff)
    (ht : Automatic.Poly tmp) :
    Automatic.Poly (fun x => cAddConst (fuel x) (m x) (ctrl x) (reg x) (K x) (carryOff x) (tmp x)) := by
  have hf1 := hf.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hm1 := hm.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hc1 := hc.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hK1 := hK.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hco1 := hco.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have ht1 := ht.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hk : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hstep1 := poly_cAddStepFwd_comp hf1 hc1 hr1 hK1 hco1 ht1 hk
  have hfwd := poly_flatMap_comp hstep1 (poly_rangeFuel_comp hf (poly_sub_comp hm (Automatic.Poly.const 1)))
  have hkrev := poly_sub_comp (poly_sub_comp hm1 (Automatic.Poly.const 1)) hk
  have hstepRev := poly_listReverse_comp (poly_cAddStepFwd_comp hf1 hc1 hr1 hK1 hco1 ht1 hkrev)
  have hb1' := poly_ite_of_bool (fun q : α × ℕ => m q.1 - 1 - q.2 < m q.1 - 1)
    (poly_lt_comp hkrev (poly_sub_comp hm1 (Automatic.Poly.const 1)))
    hstepRev (Automatic.Poly.const []) (fun _ => by simp)
  have hck := poly_bitAt_comp hf1 hK1 hkrev
  have z : Automatic.Poly (fun _ : α × ℕ => (0 : ℕ)) := Automatic.Poly.const 0
  have cnot1 : Automatic.Poly (fun q : α × ℕ => [(1, ctrl q.1, reg q.1 + (m q.1 - 1 - q.2), 0)]) :=
    poly_cons_comp ((Automatic.Poly.const 1).pair (hc1.pair ((poly_add_comp hr1 hkrev).pair z)))
      (Automatic.Poly.const [])
  have hb2 := poly_ite_of_bool (fun q => bitAt (fuel q.1) (K q.1) (m q.1 - 1 - q.2) = true) hck
    cnot1 (Automatic.Poly.const []) (fun _ => by simp)
  have cnot2 : Automatic.Poly (fun q : α × ℕ => [(1, carryOff q.1 + (m q.1 - 1 - q.2), reg q.1 + (m q.1 - 1 - q.2), 0)]) :=
    poly_cons_comp ((Automatic.Poly.const 1).pair ((poly_add_comp hco1 hkrev).pair ((poly_add_comp hr1 hkrev).pair z)))
      (Automatic.Poly.const [])
  have hb3 := poly_ite_of_bool (fun q => 0 < m q.1 - 1 - q.2)
    (poly_lt_comp z hkrev) cnot2 (Automatic.Poly.const []) (fun _ => by simp)
  have hbwd := poly_flatMap_comp (poly_append_comp (poly_append_comp hb1' hb2) hb3)
    (poly_rangeFuel_comp hf hm)
  exact poly_append_comp hfwd hbwd

def cAddDisjoint (N m ctrl reg carryOff tmp : ℕ) : Prop :=
  2 ≤ m ∧ ctrl < N ∧ tmp < N ∧ reg + m ≤ N ∧ carryOff + m ≤ N ∧
  (reg + m ≤ carryOff ∨ carryOff + m ≤ reg) ∧
  (ctrl < reg ∨ reg + m ≤ ctrl) ∧ (ctrl < carryOff ∨ carryOff + m ≤ ctrl) ∧
  (tmp < reg ∨ reg + m ≤ tmp) ∧ (tmp < carryOff ∨ carryOff + m ≤ tmp) ∧ ctrl ≠ tmp

lemma validRG_x {N a : ℕ} (ha : a < N) : validRG N (0, a, 0, 0) :=
  Or.inl ⟨rfl, ha⟩

lemma validRG_cnot {N a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) : validRG N (1, a, b, 0) :=
  Or.inr (Or.inl ⟨rfl, ha, hb, hab⟩)

lemma validRG_ccx {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : validRG N (2, a, b, c) :=
  Or.inr (Or.inr ⟨rfl, ha, hb, hc, hab, hac, hbc⟩)

lemma cAddStepFwd_valid {N F m ctrl reg K carryOff tmp k : ℕ}
    (hd : cAddDisjoint N m ctrl reg carryOff tmp) (hk : k < m - 1) :
    ∀ g ∈ cAddStepFwd (List.range F) ctrl reg K carryOff tmp k, validRG N g := by
  rcases hd with ⟨hm, hcN, htN, hrN, hcoN, hrc, hcr, hcco, htr, htco, hct⟩
  have hk_m : k < m := by clear hrc hcr hcco htr htco; omega
  have hkp1_m : k + 1 < m := by clear hrc hcr hcco htr htco; omega
  have hrkN : reg + k < N := by clear hrc hcr hcco htr htco; omega
  have hcokN : carryOff + k < N := by clear hrc hcr hcco htr htco; omega
  have hcok1N : carryOff + (k + 1) < N := by clear hrc hcr hcco htr htco; omega
  have hrc' : reg + k ≠ carryOff + k := by rcases hrc with h | h <;> omega
  have hrc1' : reg + k ≠ carryOff + (k + 1) := by rcases hrc with h | h <;> omega
  have hcr' : ctrl ≠ reg + k := by rcases hcr with h | h <;> omega
  have hcc' : ctrl ≠ carryOff + k := by rcases hcco with h | h <;> omega
  have hcc1' : ctrl ≠ carryOff + (k + 1) := by rcases hcco with h | h <;> omega
  have htr' : tmp ≠ reg + k := by rcases htr with h | h <;> omega
  have htc' : tmp ≠ carryOff + k := by rcases htco with h | h <;> omega
  have htc1' : tmp ≠ carryOff + (k + 1) := by rcases htco with h | h <;> omega
  have hck_ck1 : carryOff + k ≠ carryOff + (k + 1) := Nat.ne_of_lt (Nat.add_lt_add_left (Nat.lt_succ_self k) carryOff)
  clear hm hrN hcoN hrc hcr hcco htr htco hk hk_m hkp1_m
  dsimp only [cAddStepFwd]
  split_ifs with hk0 hck1 hck2
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact validRG_ccx hcN (by simpa [hk0] using hrkN) (by simpa [hk0] using hcok1N)
      (by simpa [hk0] using hcr') (by simpa [hk0] using hcc1') (by simpa [hk0] using hrc1')
  · intro g hg; simp at hg
  · intro g hg
    simp only [computeOrBit, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with ((h | h | h | h | h | h) | h) | (h | h | h | h | h | h) <;> subst h
    · exact validRG_x hrkN
    · exact validRG_x hcokN
    · exact validRG_ccx hrkN hcokN htN hrc' htr'.symm htc'.symm
    · exact validRG_x htN
    · exact validRG_x hrkN
    · exact validRG_x hcokN
    · exact validRG_ccx hcN htN hcok1N hct hcc1' htc1'
    · exact validRG_x hrkN
    · exact validRG_x hcokN
    · exact validRG_ccx hrkN hcokN htN hrc' htr'.symm htc'.symm
    · exact validRG_x htN
    · exact validRG_x hrkN
    · exact validRG_x hcokN
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact validRG_ccx hrkN hcokN hcok1N hrc' hrc1' hck_ck1

lemma cAddConst_valid {N F m ctrl reg K carryOff tmp : ℕ}
    (hd : cAddDisjoint N m ctrl reg carryOff tmp) :
    ∀ g ∈ cAddConst (List.range F) m ctrl reg K carryOff tmp, validRG N g := by
  intro g hg
  rcases hd with ⟨hm, hcN, htN, hrN, hcoN, hrc, hcr, hcco, htr, htco, hct⟩
  have hd' : cAddDisjoint N m ctrl reg carryOff tmp :=
    ⟨hm, hcN, htN, hrN, hcoN, hrc, hcr, hcco, htr, htco, hct⟩
  simp only [cAddConst, cAddCarriesFwd, cAddSumBwd, List.mem_append, List.mem_flatMap,
    rangeFuel, List.mem_filter, List.mem_range, decide_eq_true_eq] at hg
  rcases hg with ⟨k, ⟨_, hkl⟩, hg⟩ | ⟨step, ⟨_, hsl⟩, hg⟩
  · exact cAddStepFwd_valid hd' hkl g hg
  · rcases hg with (hg | hg) | hg
    · split_ifs at hg with hlt
      · rw [List.mem_reverse] at hg
        exact cAddStepFwd_valid hd' hlt g hg
      · simp at hg
    · split_ifs at hg
      · simp only [List.mem_singleton] at hg; subst hg
        exact validRG_cnot hcN (by omega) (by omega)
      · simp at hg
    · split_ifs at hg
      · simp only [List.mem_singleton] at hg; subst hg
        exact validRG_cnot (by omega) (by omega) (by omega)
      · simp at hg

lemma cAddStepFwd_spec {N F m ctrl reg K carryOff tmp k : ℕ}
    (hd : cAddDisjoint N m ctrl reg carryOff tmp) (hkF : k ≤ F) (hk : k < m - 1)
    (st : ℕ → Bool) (htmp : st tmp = false) (hc1 : st (carryOff + (k + 1)) = false) :
    let ck := natCarry (bitsNat st reg m) K k
    let cnext := natCarry (bitsNat st reg m) K (k + 1)
    (k = 0 → st (carryOff + k) = false) →
    (0 < k → st (carryOff + k) = (st ctrl && ck)) →
    let st' := evalRGs (cAddStepFwd (List.range F) ctrl reg K carryOff tmp k) st
    st' (carryOff + (k + 1)) = (st ctrl && cnext) ∧
    st' tmp = false ∧
    (∀ w, w ≠ carryOff + (k + 1) → w ≠ tmp → st' w = st w) := by
  intro ck cnext hk0 hkpos st'
  rcases hd with ⟨hm, hcN, htN, hrN, hcoN, hrc, hcr, hcco, htr, htco, hct⟩
  have hkm : k < m := by clear hrc hcr hcco htr htco; omega
  have hkp1m : k + 1 < m := by clear hrc hcr hcco htr htco; omega
  have hrc' : reg + k ≠ carryOff + k := by rcases hrc with h | h <;> omega
  have hrc1' : reg + k ≠ carryOff + (k + 1) := by rcases hrc with h | h <;> omega
  have hcr' : ctrl ≠ reg + k := by rcases hcr with h | h <;> omega
  have hcc1' : ctrl ≠ carryOff + (k + 1) := by rcases hcco with h | h <;> omega
  have htr' : reg + k ≠ tmp := by rcases htr with h | h <;> omega
  have htc' : carryOff + k ≠ tmp := by rcases htco with h | h <;> omega
  have htc1' : tmp ≠ carryOff + (k + 1) := by rcases htco with h | h <;> omega
  have hck_ck1 : carryOff + k ≠ carryOff + (k + 1) := by clear hrc hcr hcco htr htco; omega
  clear hm hcN htN hrN hcoN hrc hcr hcco htr htco
  have hbit : bitAt (List.range F) K k = K.testBit k := bitAt_eq hkF
  have ha_bit : (bitsNat st reg m).testBit k = st (reg + k) := testBit_bitsNat st reg m k hkm
  have hcnext : cnext = carryBit (st (reg + k)) (K.testBit k) ck := by
    dsimp only [cnext, ck]; rw [natCarry_succ, ha_bit]
  dsimp only [st', cAddStepFwd]
  rw [hbit]
  by_cases hkz : k = 0
  · subst hkz; rw [if_pos rfl]
    have hck0 : ck = false := natCarry_zero _ _
    by_cases hKt : K.testBit 0 = true
    · rw [if_pos hKt]
      simp only [evalRGs, List.foldl_cons, List.foldl_nil, evalRG1_ccx ctrl (reg + 0) (carryOff + 1) hcr' hcc1' hrc1']
      refine ⟨?_, ?_, ?_⟩
      · simp [hcnext, hck0, hKt, carryBit, hc1]
      · simp [htc1', htmp]
      · intro w hw1 hw2; simp [hw1]
    · have hKf : K.testBit 0 = false := Bool.eq_false_iff.mpr hKt
      rw [if_neg hKt]
      have hnil : evalRGs [] st = st := rfl
      rw [hnil]
      have hcn : cnext = false := by rw [hcnext, hck0, hKf]; simp [carryBit]
      refine ⟨by rw [hcn, Bool.and_false, hc1], htmp, fun _ _ _ => rfl⟩
  · rw [if_neg hkz]
    have hk_eq := hkpos (Nat.pos_of_ne_zero hkz)
    by_cases hKt : K.testBit k = true
    · rw [if_pos hKt, evalRGs_append, evalRGs_append]
      rw [computeOrBit_spec (reg + k) (carryOff + k) tmp hrc' htr' htc' st]
      set s1 : ℕ → Bool := fun w => if w = tmp then xor (st tmp) (st (reg + k) || st (carryOff + k)) else st w
      have hs1_t : s1 tmp = (st (reg + k) || st (carryOff + k)) := by
        dsimp [s1]; rw [if_pos rfl, htmp, Bool.false_xor]
      have hs1_c : s1 ctrl = st ctrl := by dsimp [s1]; exact if_neg hct
      have hs1_cnext : s1 (carryOff + (k + 1)) = false := by dsimp [s1]; rw [if_neg htc1'.symm]; exact hc1
      have hs1_rk : s1 (reg + k) = st (reg + k) := by dsimp [s1]; exact if_neg htr'
      have hs1_ck : s1 (carryOff + k) = st (carryOff + k) := by dsimp [s1]; exact if_neg htc'
      have hstep2 : evalRGs [(2, ctrl, tmp, carryOff + (k + 1))] s1 =
          fun w => if w = carryOff + (k + 1) then
            (st ctrl && (st (reg + k) || st (carryOff + k))) else s1 w := by
        ext w; simp only [evalRGs, List.foldl_cons, List.foldl_nil,
          evalRG1_ccx ctrl tmp (carryOff + (k + 1)) hct hcc1' htc1']
        by_cases hw : w = carryOff + (k + 1)
        · subst hw; rw [if_pos rfl, if_pos rfl, hs1_cnext, hs1_c, hs1_t, Bool.false_xor]
        · rw [if_neg hw, if_neg hw]
      rw [hstep2]
      set s2 : ℕ → Bool := fun w =>
        if w = carryOff + (k + 1) then st ctrl && (st (reg + k) || st (carryOff + k)) else s1 w
      rw [computeOrBit_reverse_spec (reg + k) (carryOff + k) tmp hrc' htr' htc' s2]
      refine ⟨?_, ?_, ?_⟩
      · beta_reduce; rw [if_neg htc1'.symm]; dsimp [s2]; rw [if_pos rfl, hk_eq, hcnext, hKt]
        cases st ctrl <;> cases st (reg + k) <;> cases ck <;> simp [carryBit]
      · beta_reduce; rw [if_pos rfl]; dsimp [s2]
        rw [if_neg htc1', hs1_t, if_neg hrc1', if_neg hck_ck1, hs1_rk, hs1_ck, Bool.xor_self]
      · intro w hw1 hw2
        beta_reduce; rw [if_neg hw2]; dsimp [s2]; rw [if_neg hw1]; dsimp [s1]; rw [if_neg hw2]
    · have hKf : K.testBit k = false := Bool.eq_false_iff.mpr hKt
      rw [if_neg hKt]
      simp only [evalRGs, List.foldl_cons, List.foldl_nil,
        evalRG1_ccx (reg + k) (carryOff + k) (carryOff + (k + 1)) hrc' hrc1' hck_ck1]
      refine ⟨?_, ?_, ?_⟩
      · simp [hc1, hk_eq, hcnext, hKf]
        cases st ctrl <;> cases st (reg + k) <;> cases ck <;> simp [carryBit]
      · simp [htc1', htmp]
      · intro w hw1 _; beta_reduce; rw [if_neg hw1]

lemma cAddCarriesFwd_spec {N F m ctrl reg K carryOff tmp : ℕ}
    (hd : cAddDisjoint N m ctrl reg carryOff tmp) (hmF : m ≤ F)
    (st : ℕ → Bool) (htmp : st tmp = false)
    (hcarry : ∀ k < m, st (carryOff + k) = false) :
    let st' := evalRGs (cAddCarriesFwd (List.range F) m ctrl reg K carryOff tmp) st
    st' tmp = false ∧
    (∀ k < m, st' (carryOff + k) = if k = 0 then false else st ctrl && natCarry (bitsNat st reg m) K k) ∧
    (∀ w, (∀ k < m, w ≠ carryOff + k) → w ≠ tmp → st' w = st w) := by
  have hm : 2 ≤ m := hd.1
  have hsub : m - 1 ≤ F := by omega
  have hf_list : ∀ j, j ≤ m - 1 →
      ∀ st_j : ℕ → Bool,
      let st_out := evalRGs ((List.range j).flatMap (fun k => cAddStepFwd (List.range F) ctrl reg K carryOff tmp k)) st
      st_out tmp = false ∧
      (∀ k, k ≤ j → st_out (carryOff + k) = if k = 0 then false else st ctrl && natCarry (bitsNat st reg m) K k) ∧
      (∀ k, j < k → k < m → st_out (carryOff + k) = false) ∧
      (∀ w, (∀ k < m, w ≠ carryOff + k) → w ≠ tmp → st_out w = st w) := by
    intro j hj _
    induction j with
    | zero =>
      rw [List.range_zero, List.flatMap_nil, show evalRGs [] st = st from rfl]
      refine ⟨htmp, fun k hk => ?_, fun k _ hkm => hcarry k hkm, fun _ _ _ => rfl⟩
      have : k = 0 := by omega
      subst this; exact hcarry 0 (by omega)
    | succ j ih =>
      obtain ⟨ih_tmp, ih_le, ih_gt, ih_out⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, evalRGs_append]
      set s_j := evalRGs ((List.range j).flatMap (fun k => cAddStepFwd (List.range F) ctrl reg K carryOff tmp k)) st
      have hreg_eq : bitsNat s_j reg m = bitsNat st reg m := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_range] at hb
        have h := ih_out (reg + b) (fun k hk => by rcases hd with ⟨_, _, _, _, _, hrc, _⟩; omega)
          (by rcases hd with ⟨_, _, _, _, _, _, _, _, htr, _⟩; omega)
        rw [h]
      have hctrl_eq : s_j ctrl = st ctrl :=
        ih_out ctrl (fun k hk => by rcases hd with ⟨_, _, _, _, _, _, _, hcco, _⟩; omega) hd.2.2.2.2.2.2.2.2.2.2
      have hstep := cAddStepFwd_spec hd (by omega : j ≤ F) (by omega : j < m - 1) s_j
        ih_tmp (ih_gt (j + 1) (by omega) (by omega))
        (fun h0 => by subst h0; simpa using ih_le 0 (le_refl 0))
        (fun hpos => by simpa [hpos.ne', hreg_eq, hctrl_eq] using ih_le j (le_refl j))
      rw [hreg_eq, hctrl_eq] at hstep
      refine ⟨hstep.2.1, fun k hk => ?_, fun k hk1 hk2 => ?_, fun w hw1 hw2 => ?_⟩
      · by_cases hkj : k = j + 1
        · subst hkj; simp [hstep.1]
        · rw [hstep.2.2 _ (by omega) (by rcases hd with ⟨_, _, _, _, _, _, _, _, _, htco, _⟩; omega)]
          exact ih_le k (by omega)
      · rw [hstep.2.2 _ (by omega) (by rcases hd with ⟨_, _, _, _, _, _, _, _, _, htco, _⟩; omega)]
        exact ih_gt k (by omega) hk2
      · rw [hstep.2.2 w (hw1 (j + 1) (by omega)) hw2]
        exact ih_out w hw1 hw2
  obtain ⟨ht, hle, _, hout⟩ := hf_list (m - 1) le_rfl st
  have hcar_eq : cAddCarriesFwd (List.range F) m ctrl reg K carryOff tmp =
      (List.range (m - 1)).flatMap (fun k => cAddStepFwd (List.range F) ctrl reg K carryOff tmp k) := by
    simp [cAddCarriesFwd, rangeFuel_eq hsub]
  rw [hcar_eq]
  exact ⟨ht, fun k hk => hle k (by omega), hout⟩

lemma natCarry_congr_bits (a b K l : ℕ) (h : ∀ j < l, a.testBit j = b.testBit j) :
    natCarry a K l = natCarry b K l := by
  induction l with
  | zero => simp [natCarry_zero]
  | succ l ih =>
    rw [natCarry_succ, natCarry_succ, h l (Nat.lt_succ_self l),
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

lemma cAddSumBwd_spec {N F m ctrl reg K carryOff tmp : ℕ}
    (hd : cAddDisjoint N m ctrl reg carryOff tmp) (hmF : m ≤ F)
    (st0 : ℕ → Bool) (st : ℕ → Bool)
    (htmp : st tmp = false)
    (hctrl : st ctrl = st0 ctrl)
    (hreg : ∀ k < m, st (reg + k) = st0 (reg + k))
    (hcarry : ∀ k < m, st (carryOff + k) = if k = 0 then false else st0 ctrl && natCarry (bitsNat st0 reg m) K k) :
    let st' := evalRGs (cAddSumBwd (List.range F) m ctrl reg K carryOff tmp) st
    st' tmp = false ∧
    (∀ k < m, st' (carryOff + k) = false) ∧
    (∀ k < m, st' (reg + k) = xor (st0 (reg + k)) (st0 ctrl && (xor (K.testBit k) (natCarry (bitsNat st0 reg m) K k)))) ∧
    (∀ w, (∀ k < m, w ≠ reg + k) → (∀ k < m, w ≠ carryOff + k) → w ≠ tmp → st' w = st w) := by
  have hm : 2 ≤ m := hd.1
  rcases hd with ⟨hm2, hcN, htN, hrN, hcoN, hrc, hcr, hcco, htr, htco, hct⟩
  have hd' : cAddDisjoint N m ctrl reg carryOff tmp :=
    ⟨hm2, hcN, htN, hrN, hcoN, hrc, hcr, hcco, htr, htco, hct⟩
  have hcr_all : ∀ j < m, ctrl ≠ reg + j := fun j hj => by rcases hcr with h | h <;> omega
  have hcco_all : ∀ j < m, ctrl ≠ carryOff + j := fun j hj => by rcases hcco with h | h <;> omega
  have htr_all : ∀ j < m, tmp ≠ reg + j := fun j hj => by rcases htr with h | h <;> omega
  have htco_all : ∀ j < m, tmp ≠ carryOff + j := fun j hj => by rcases htco with h | h <;> omega
  have hrc_all : ∀ j1 < m, ∀ j2 < m, reg + j1 ≠ carryOff + j2 := fun j1 hj1 j2 hj2 => by
    rcases hrc with h | h <;> omega
  clear hrc hcr hcco htr htco hcN htN hrN hcoN hm2
  have hstep_bwd : ∀ t, t ≤ m →
      let st_t := evalRGs ((List.range t).flatMap fun step =>
        let k := m - 1 - step
        (if k < m - 1 then (cAddStepFwd (List.range F) ctrl reg K carryOff tmp k).reverse else []) ++
        (if bitAt (List.range F) K k then [(1, ctrl, reg + k, 0)] else []) ++
        (if 0 < k then [(1, carryOff + k, reg + k, 0)] else [])) st
      st_t tmp = false ∧
      (∀ k < m, k < m + 1 - t → st_t (carryOff + k) = if k = 0 then false else st0 ctrl && natCarry (bitsNat st0 reg m) K k) ∧
      (∀ k < m, m + 1 - t ≤ k → st_t (carryOff + k) = false) ∧
      (∀ k < m - t, st_t (reg + k) = st0 (reg + k)) ∧
      (∀ k, m - t ≤ k → k < m → st_t (reg + k) = xor (st0 (reg + k)) (st0 ctrl && (xor (K.testBit k) (natCarry (bitsNat st0 reg m) K k)))) ∧
      (∀ w, (∀ k < m, w ≠ reg + k) → (∀ k < m, w ≠ carryOff + k) → w ≠ tmp → st_t w = st w) := by
    intro t ht
    induction t with
    | zero =>
      rw [List.range_zero, List.flatMap_nil, show evalRGs [] st = st from rfl, Nat.sub_zero]
      exact ⟨htmp, fun k hk _ => hcarry k hk, fun k hk1 hk2 => by omega, hreg,
        fun k hk1 hk2 => by omega, fun _ _ _ _ => rfl⟩
    | succ t ih =>
      obtain ⟨ih_tmp, ih_clt, ih_cge, ih_rlt, ih_rge, ih_out⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, evalRGs_append]
      set s := evalRGs ((List.range t).flatMap fun step =>
        let k := m - 1 - step
        (if k < m - 1 then (cAddStepFwd (List.range F) ctrl reg K carryOff tmp k).reverse else []) ++
        (if bitAt (List.range F) K k then [(1, ctrl, reg + k, 0)] else []) ++
        (if 0 < k then [(1, carryOff + k, reg + k, 0)] else [])) st
      set k := m - 1 - t
      have hk_lt : k < m := by omega
      have hmt : m - (t + 1) = k := by omega
      have hs_ctrl : s ctrl = st0 ctrl := by
        rw [← hctrl]; exact ih_out ctrl (fun j hj => hcr_all j hj) (fun j hj => hcco_all j hj) hct
      have hrev_spec :
          let s1 := evalRGs (if k < m - 1 then (cAddStepFwd (List.range F) ctrl reg K carryOff tmp k).reverse else []) s
          s1 tmp = false ∧
          (∀ j < m, j < m + 1 - (t + 1) → s1 (carryOff + j) = if j = 0 then false else st0 ctrl && natCarry (bitsNat st0 reg m) K j) ∧
          (∀ j < m, m + 1 - (t + 1) ≤ j → s1 (carryOff + j) = false) ∧
          (∀ j ≤ k, s1 (reg + j) = st0 (reg + j)) ∧
          (∀ j, k < j → j < m → s1 (reg + j) = xor (st0 (reg + j)) (st0 ctrl && (xor (K.testBit j) (natCarry (bitsNat st0 reg m) K j)))) ∧
          (∀ w, (∀ j < m, w ≠ reg + j) → (∀ j < m, w ≠ carryOff + j) → w ≠ tmp → s1 w = s w) := by
        dsimp only
        by_cases hkm1 : k < m - 1
        · rw [if_pos hkm1]
          have hkp1_lt : k + 1 < m + 1 - t := by omega
          have hkp1_m : k + 1 < m := by omega
          have hmt1 : m + 1 - (t + 1) = k + 1 := by omega
          let s_pre : ℕ → Bool := fun w => if w = carryOff + (k + 1) then false else s w
          have hpre_tmp : s_pre tmp = false := by
            dsimp [s_pre]; rw [if_neg (htco_all (k + 1) hkp1_m)]; exact ih_tmp
          have hpre_c1 : s_pre (carryOff + (k + 1)) = false := by dsimp [s_pre]; exact if_pos rfl
          have hpre_ctrl : s_pre ctrl = st0 ctrl := by
            dsimp [s_pre]; rw [if_neg (hcco_all (k + 1) hkp1_m)]; exact hs_ctrl
          have hpre_bits : ∀ j < k + 1, (bitsNat s_pre reg m).testBit j = (bitsNat st0 reg m).testBit j := by
            intro j hj
            rw [testBit_bitsNat _ _ _ _ (by omega), testBit_bitsNat _ _ _ _ (by omega)]
            dsimp [s_pre]; rw [if_neg (hrc_all j (by omega) (k + 1) hkp1_m)]
            exact ih_rlt j (by omega)
          have hnc_k : natCarry (bitsNat s_pre reg m) K k = natCarry (bitsNat st0 reg m) K k :=
            natCarry_congr_bits _ _ K k (fun j hj => hpre_bits j (by omega))
          have hnc_k1 : natCarry (bitsNat s_pre reg m) K (k + 1) = natCarry (bitsNat st0 reg m) K (k + 1) :=
            natCarry_congr_bits _ _ K (k + 1) hpre_bits
          have hfwd := cAddStepFwd_spec hd' (by omega : k ≤ F) hkm1 (K := K) s_pre hpre_tmp hpre_c1
            (fun hk0 => by
              dsimp [s_pre]; rw [if_neg (by omega)]
              simpa [hk0] using ih_clt k hk_lt (by omega))
            (fun hkpos => by
              have hval := ih_clt k hk_lt (by omega)
              rw [if_neg hkpos.ne'] at hval
              have hsc : s_pre (carryOff + k) = s (carryOff + k) := by dsimp [s_pre]; exact if_neg (by omega)
              rw [hsc, hpre_ctrl, hnc_k, hval])
          have hfwd_eq : evalRGs (cAddStepFwd (List.range F) ctrl reg K carryOff tmp k) s_pre = s := by
            ext w
            by_cases hw1 : w = carryOff + (k + 1)
            · subst hw1
              have hs_val := ih_clt (k + 1) hkp1_m hkp1_lt
              rw [if_neg (by omega)] at hs_val
              have hfwd1 := hfwd.1
              rw [hpre_ctrl, hnc_k1] at hfwd1
              exact hfwd1.trans hs_val.symm
            · by_cases hw2 : w = tmp
              · subst hw2; exact hfwd.2.1.trans ih_tmp.symm
              · rw [hfwd.2.2 w hw1 hw2]; dsimp [s_pre]; exact if_neg hw1
          have hs1_eq : evalRGs (cAddStepFwd (List.range F) ctrl reg K carryOff tmp k).reverse s = s_pre := by
            rw [← hfwd_eq, ← evalRGs_append, evalRGs_reverse_cancel]
          rw [hs1_eq]
          refine ⟨hpre_tmp, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_, fun j hj => ?_, fun j hj1 hj2 => ?_,
            fun w hw1 hw2 hw3 => ?_⟩
          · dsimp [s_pre]; rw [if_neg (by omega)]; exact ih_clt j hj1 (by omega)
          · by_cases hj_eq : j = k + 1
            · subst hj_eq; exact hpre_c1
            · dsimp [s_pre]; rw [if_neg (by omega)]; exact ih_cge j hj1 (by omega)
          · dsimp [s_pre]; rw [if_neg (hrc_all j (by omega) (k + 1) hkp1_m)]; exact ih_rlt j (by omega)
          · dsimp [s_pre]; rw [if_neg (hrc_all j hj2 (k + 1) hkp1_m)]; exact ih_rge j (by omega) hj2
          · dsimp [s_pre]; rw [if_neg (hw2 (k + 1) hkp1_m)]
        · rw [if_neg hkm1, evalRGs, List.foldl_nil]
          have hkm_eq : k = m - 1 := by omega
          have hmt1 : m + 1 - (t + 1) = m := by omega
          refine ⟨ih_tmp, fun j hj1 _ => ih_clt j hj1 (by omega), fun j hj1 hj2 => by omega,
            fun j hj => ih_rlt j (by omega), fun j hj1 hj2 => by omega,
            fun _ _ _ _ => rfl⟩
      rcases hrev_spec with ⟨hs1_tmp, hs1_clt, hs1_cge, hs1_rle, hs1_rgt, hs1_out⟩
      set s1 := evalRGs (if k < m - 1 then (cAddStepFwd (List.range F) ctrl reg K carryOff tmp k).reverse else []) s
      have hs1_ctrl : s1 ctrl = st0 ctrl := by
        rw [← hs_ctrl]; exact hs1_out ctrl (fun j hj => hcr_all j hj) (fun j hj => hcco_all j hj) hct
      rw [evalRGs_append, evalRGs_append]
      set g2 := if bitAt (List.range F) K k then [(1, ctrl, reg + k, 0)] else []
      set s2 := evalRGs g2 s1
      have hs2_eq : ∀ w, s2 w = if w = reg + k then xor (s1 (reg + k)) (st0 ctrl && K.testBit k) else s1 w := by
        intro w
        dsimp [s2, g2]
        rw [bitAt_eq (by omega : k ≤ F)]
        by_cases hKt : K.testBit k = true
        · rw [if_pos hKt, evalRGs, List.foldl_cons, List.foldl_nil,
            evalRG1_cnot ctrl (reg + k) (hcr_all k hk_lt)]
          by_cases hw : w = reg + k
          · subst hw; simp [hs1_ctrl, hKt, Bool.xor_comm]
          · simp [hw]
        · have hKf : K.testBit k = false := Bool.eq_false_iff.mpr hKt
          rw [if_neg hKt, evalRGs, List.foldl_nil]
          by_cases hw : w = reg + k
          · subst hw; simp [hKf]
          · rw [if_neg hw]
      set g3 := if 0 < k then [(1, carryOff + k, reg + k, 0)] else []
      set s3 := evalRGs g3 s2
      have hk_in : k < m + 1 - (t + 1) := by omega
      have hs1_ck : s1 (carryOff + k) = if k = 0 then false else st0 ctrl && natCarry (bitsNat st0 reg m) K k :=
        hs1_clt k hk_lt hk_in
      have hs3_eq : ∀ w, s3 w = if w = reg + k then xor (s2 (reg + k)) (st0 ctrl && natCarry (bitsNat st0 reg m) K k) else s2 w := by
        intro w
        dsimp [s3, g3]
        by_cases hkpos : 0 < k
        · rw [if_pos hkpos, evalRGs, List.foldl_cons, List.foldl_nil,
            evalRG1_cnot (carryOff + k) (reg + k) (hrc_all k hk_lt k hk_lt).symm]
          have hs2_ck : s2 (carryOff + k) = s1 (carryOff + k) := by
            rw [hs2_eq, if_neg (hrc_all k hk_lt k hk_lt).symm]
          rw [hs2_ck, hs1_ck, if_neg hkpos.ne']
          by_cases hw : w = reg + k
          · subst hw; simp [Bool.xor_comm]
          · simp [hw]
        · have hkz : k = 0 := by omega
          rw [if_neg hkpos, evalRGs, List.foldl_nil]
          by_cases hw : w = reg + k
          · subst hw; simp [hkz, natCarry_zero]
          · rw [if_neg hw]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs3_eq, if_neg (htr_all k hk_lt), hs2_eq, if_neg (htr_all k hk_lt)]; exact hs1_tmp
      · intro j hj1 hj2
        rw [hs3_eq, if_neg (hrc_all k hk_lt j hj1).symm, hs2_eq, if_neg (hrc_all k hk_lt j hj1).symm]; exact hs1_clt j hj1 hj2
      · intro j hj1 hj2
        rw [hs3_eq, if_neg (hrc_all k hk_lt j hj1).symm, hs2_eq, if_neg (hrc_all k hk_lt j hj1).symm]; exact hs1_cge j hj1 hj2
      · intro j hj
        rw [hs3_eq, if_neg (by omega), hs2_eq, if_neg (by omega)]; exact hs1_rle j (by omega)
      · intro j hj1 hj2
        by_cases hjk : j = k
        · subst hjk
          rw [hs3_eq, if_pos rfl, hs2_eq, if_pos rfl, hs1_rle k (le_refl k)]
          cases st0 (reg + k) <;> cases st0 ctrl <;> cases K.testBit k <;>
            cases natCarry (bitsNat st0 reg m) K k <;> rfl
        · rw [hs3_eq, if_neg (by omega), hs2_eq, if_neg (by omega)]
          exact hs1_rgt j (by omega) hj2
      · intro w hw1 hw2 hw3
        rw [hs3_eq, if_neg (hw1 k hk_lt), hs2_eq, if_neg (hw1 k hk_lt)]
        exact (hs1_out w hw1 hw2 hw3).trans (ih_out w hw1 hw2 hw3)
  obtain ⟨htmp', hclt', hcge', _, hrge', hout'⟩ := hstep_bwd m le_rfl
  have hbwd_eq : cAddSumBwd (List.range F) m ctrl reg K carryOff tmp =
      (List.range m).flatMap fun step =>
        let k := m - 1 - step
        (if k < m - 1 then (cAddStepFwd (List.range F) ctrl reg K carryOff tmp k).reverse else []) ++
        (if bitAt (List.range F) K k then [(1, ctrl, reg + k, 0)] else []) ++
        (if 0 < k then [(1, carryOff + k, reg + k, 0)] else []) := by
    simp [cAddSumBwd, rangeFuel_eq hmF]
  rw [hbwd_eq]
  refine ⟨htmp', fun k hk => ?_, fun k hk => hrge' k (by omega) hk, hout'⟩
  by_cases hk0 : k = 0
  · subst hk0; simpa using hclt' 0 hk (by omega)
  · exact hcge' k hk (by omega)

lemma cAddConst_spec {N F m ctrl reg K carryOff tmp : ℕ}
    (hd : cAddDisjoint N m ctrl reg carryOff tmp) (hmF : m ≤ F)
    (st : ℕ → Bool) (htmp : st tmp = false) (hcarry : ∀ k < m, st (carryOff + k) = false) :
    let st' := evalRGs (cAddConst (List.range F) m ctrl reg K carryOff tmp) st
    st' tmp = false ∧
    (∀ k < m, st' (carryOff + k) = false) ∧
    bitsNat st' reg m = (if st ctrl then (bitsNat st reg m + K) % 2 ^ m else bitsNat st reg m) ∧
    (∀ w, (∀ k < m, w ≠ reg + k) → (∀ k < m, w ≠ carryOff + k) → w ≠ tmp → st' w = st w) := by
  dsimp only [cAddConst]
  rw [evalRGs_append]
  have hfwd := cAddCarriesFwd_spec hd hmF (K := K) st htmp hcarry
  set s1 := evalRGs (cAddCarriesFwd (List.range F) m ctrl reg K carryOff tmp) st
  have hm : 2 ≤ m := hd.1
  rcases hd with ⟨hm2, hcN, htN, hrN, hcoN, hrc, hcr, hcco, htr, htco, hct⟩
  have hd' : cAddDisjoint N m ctrl reg carryOff tmp :=
    ⟨hm2, hcN, htN, hrN, hcoN, hrc, hcr, hcco, htr, htco, hct⟩
  have hcr_all : ∀ j < m, ctrl ≠ reg + j := fun j hj => by rcases hcr with h | h <;> omega
  have hcco_all : ∀ j < m, ctrl ≠ carryOff + j := fun j hj => by rcases hcco with h | h <;> omega
  have htr_all : ∀ j < m, tmp ≠ reg + j := fun j hj => by rcases htr with h | h <;> omega
  have htco_all : ∀ j < m, tmp ≠ carryOff + j := fun j hj => by rcases htco with h | h <;> omega
  have hrc_all : ∀ j1 < m, ∀ j2 < m, reg + j1 ≠ carryOff + j2 := fun j1 hj1 j2 hj2 => by
    rcases hrc with h | h <;> omega
  clear hrc hcr hcco htr htco hcN htN hrN hcoN hm2
  have hs1_ctrl : s1 ctrl = st ctrl :=
    hfwd.2.2 ctrl (fun k hk => hcco_all k hk) hct
  have hs1_reg : ∀ k < m, s1 (reg + k) = st (reg + k) :=
    fun k hk => hfwd.2.2 (reg + k) (fun j hj => hrc_all k hk j hj) (htr_all k hk).symm
  have hbwd := cAddSumBwd_spec hd' hmF st s1 hfwd.1 hs1_ctrl hs1_reg hfwd.2.1
  refine ⟨hbwd.1, hbwd.2.1, ?_, fun w hw1 hw2 hw3 => ?_⟩
  · by_cases hct_b : st ctrl = true
    · rw [if_pos hct_b]
      apply bitsNat_eq_of_testBit _ _ _ _ (Nat.mod_lt _ (by positivity))
      intro k hk
      rw [hbwd.2.2.1 k hk, hct_b, Bool.true_and, Nat.testBit_mod_two_pow, decide_eq_true hk,
        Bool.true_and, testBit_add, testBit_bitsNat st reg m k hk, Bool.xor_assoc]
    · have hcf : st ctrl = false := Bool.eq_false_iff.mpr hct_b
      rw [if_neg hct_b]
      apply bitsNat_eq_of_testBit _ _ _ _ (bitsNat_lt st reg m)
      intro k hk
      rw [hbwd.2.2.1 k hk, hcf, Bool.false_and, Bool.xor_false, testBit_bitsNat st reg m k hk]
  · rw [hbwd.2.2.2 w hw1 hw2 hw3, hfwd.2.2 w hw2 hw3]

-- Uncomputation & comparison helpers (`touchesRG`, `copyRGs`, `cmpGeConst`, `cAddModConst`)
def touchesRG (w : ℕ) (g : RG) : Prop :=
  g.2.1 = w ∨ (1 ≤ g.1 ∧ g.2.2.1 = w) ∨ (g.1 = 2 ∧ g.2.2.2 = w)

lemma evalRG1_override (g : RG) (P : ℕ → Prop) [DecidablePred P]
    (hw : ∀ w, P w → ¬ touchesRG w g) (x f : ℕ → Bool) :
    evalRG1 g (fun u => if P u then f u else x u) =
      fun u => if P u then f u else evalRG1 g x u := by
  ext u
  by_cases hPu : P u
  · have hnt := hw u hPu
    dsimp only [touchesRG] at hnt
    by_cases h0 : g.1 = 0
    · simp only [evalRG1_of_0 h0]
      by_cases hu : u = g.2.1
      · exfalso; exact hnt (Or.inl hu.symm)
      · simp [hu, hPu]
    · by_cases h1 : g.1 = 1
      · simp only [evalRG1_of_1 h1]
        by_cases h1eq : g.2.1 = g.2.2.1
        · simp [h1eq, hPu]
        · by_cases hu : u = g.2.2.1
          · exfalso; exact hnt (Or.inr (Or.inl ⟨by omega, hu.symm⟩))
          · simp [h1eq, hu, hPu]
      · by_cases h2 : g.1 = 2
        · simp only [evalRG1_of_2 h2]
          by_cases h2eq : g.2.1 = g.2.2.1 ∨ g.2.1 = g.2.2.2 ∨ g.2.2.1 = g.2.2.2
          · simp [h2eq, hPu]
          · by_cases hu : u = g.2.2.2
            · exfalso; exact hnt (Or.inr (Or.inr ⟨h2, hu.symm⟩))
            · simp [h2eq, hu, hPu]
        · rw [evalRG1_of_else h0 h1 h2, evalRG1_of_else h0 h1 h2, if_pos hPu]
  · have h21 : ¬ P g.2.1 := fun h => hw g.2.1 h (Or.inl rfl)
    by_cases h0 : g.1 = 0
    · simp only [evalRG1_of_0 h0, hPu, Bool.false_eq_true, ↓reduceIte]
    · by_cases h1 : g.1 = 1
      · simp only [evalRG1_of_1 h1]
        by_cases h1eq : g.2.1 = g.2.2.1
        · simp [h1eq, hPu]
        · have h221 : ¬ P g.2.2.1 := fun h => hw g.2.2.1 h (Or.inr (Or.inl ⟨by omega, rfl⟩))
          simp only [h1eq, ↓reduceIte, hPu, Bool.false_eq_true]
          by_cases hu : u = g.2.2.1
          · subst hu; simp [hPu, h21]
          · simp [hu, hPu]
      · by_cases h2 : g.1 = 2
        · simp only [evalRG1_of_2 h2]
          by_cases h2eq : g.2.1 = g.2.2.1 ∨ g.2.1 = g.2.2.2 ∨ g.2.2.1 = g.2.2.2
          · simp [h2eq, hPu]
          · have h221 : ¬ P g.2.2.1 := fun h => hw g.2.2.1 h (Or.inr (Or.inl ⟨by omega, rfl⟩))
            simp only [h2eq, ↓reduceIte, hPu, Bool.false_eq_true]
            by_cases hu : u = g.2.2.2
            · subst hu; simp [hPu, h21, h221]
            · simp [hu, hPu]
        · rw [evalRG1_of_else h0 h1 h2, evalRG1_of_else h0 h1 h2, if_neg hPu]

lemma evalRGs_override (gs : List RG) (P : ℕ → Prop) [DecidablePred P]
    (hw : ∀ g ∈ gs, ∀ w, P w → ¬ touchesRG w g) (x f : ℕ → Bool) :
    evalRGs gs (fun u => if P u then f u else x u) =
      fun u => if P u then f u else evalRGs gs x u := by
  induction gs generalizing x with
  | nil => rfl
  | cons g tl ih =>
    simp only [evalRGs, List.foldl_cons]
    rw [evalRG1_override g P (hw g List.mem_cons_self) x f]
    exact ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')) (evalRG1 g x)

def copyRGs (fuel : List ℕ) (src dst n : ℕ) : List RG :=
  (rangeFuel fuel n).map (fun b => (1, src + b, dst + b, 0))

@[fun_prop] lemma poly_copyRGs_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {src dst n : α → ℕ}
    (hf : Automatic.Poly fuel) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hn : Automatic.Poly n) :
    Automatic.Poly (fun x => copyRGs (fuel x) (src x) (dst x) (n x)) := by
  have hs1 := hs.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hd1 := hd.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hb : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have z : Automatic.Poly (fun _ : α × ℕ => (0 : ℕ)) := Automatic.Poly.const 0
  have hfRG : Automatic.Poly (fun q : α × ℕ => (1, src q.1 + q.2, dst q.1 + q.2, 0)) :=
    (Automatic.Poly.const 1).pair ((poly_add_comp hs1 hb).pair ((poly_add_comp hd1 hb).pair z))
  exact poly_map_comp hfRG (poly_rangeFuel_comp hf hn)

lemma copyRGs_valid {N F src dst n : ℕ} (hs : src + n ≤ N) (hd : dst + n ≤ N)
    (hdisj : ∀ b < n, ∀ b' < n, src + b ≠ dst + b') :
    ∀ g ∈ copyRGs (List.range F) src dst n, validRG N g := by
  intro g hg
  simp only [copyRGs, rangeFuel, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hg
  rcases hg with ⟨b, ⟨_, hbn⟩, rfl⟩
  have h1 : src + b < N := by omega
  have h2 : dst + b < N := by omega
  exact Or.inr (Or.inl ⟨rfl, h1, h2, hdisj b hbn b hbn⟩)

lemma copyRGs_spec {F src dst n : ℕ} (hnF : n ≤ F)
    (hdisj : ∀ b < n, ∀ b' < n, src + b ≠ dst + b') (s : ℕ → Bool) :
    evalRGs (copyRGs (List.range F) src dst n) s =
      fun w => if dst ≤ w ∧ w < dst + n then xor (s (src + (w - dst))) (s w) else s w := by
  rw [copyRGs, rangeFuel_eq hnF]
  have hgen : ∀ k ≤ n,
      evalRGs ((List.range k).map (fun b => (1, src + b, dst + b, 0))) s =
        fun w => if dst ≤ w ∧ w < dst + k then xor (s (src + (w - dst))) (s w) else s w := by
    intro k hk
    induction k with
    | zero =>
      ext w
      have hnil : evalRGs ((List.range 0).map (fun b => (1, src + b, dst + b, 0))) s = s := rfl
      rw [hnil, if_neg (by omega)]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, evalRGs_append,
        ih (by omega)]
      simp only [evalRGs, List.foldl_cons, List.foldl_nil,
        evalRG1_cnot (src + k) (dst + k) (hdisj k (by omega) k (by omega))]
      ext w
      have hsrc : ¬ (dst ≤ src + k ∧ src + k < dst + k) := by
        rintro ⟨h1, h2⟩
        exact hdisj k (by omega) (src + k - dst) (by omega) (by omega)
      rw [if_neg hsrc]
      by_cases hwk : w = dst + k
      · subst hwk
        have hnot : ¬ (dst ≤ dst + k ∧ dst + k < dst + k) := by omega
        have hyes : dst ≤ dst + k ∧ dst + k < dst + (k + 1) := by omega
        rw [if_pos rfl, if_neg hnot, if_pos hyes]
        simp
      · by_cases hlt : dst ≤ w ∧ w < dst + k
        · have hlt' : dst ≤ w ∧ w < dst + (k + 1) := by omega
          rw [if_neg hwk, if_pos hlt, if_pos hlt']
        · have hlt' : ¬ (dst ≤ w ∧ w < dst + (k + 1)) := by omega
          rw [if_neg hwk, if_neg hlt, if_neg hlt']
  exact hgen n le_rfl

lemma evalRGs_conjCopy_spec {F src dst n : ℕ} (hnF : n ≤ F)
    (hdisj : ∀ b < n, ∀ b' < n, src + b ≠ dst + b')
    (gs : List RG) (hw : ∀ g ∈ gs, ∀ b < n, ¬ touchesRG (dst + b) g)
    (s : ℕ → Bool) :
    evalRGs (gs ++ copyRGs (List.range F) src dst n ++ gs.reverse) s =
      fun w => if dst ≤ w ∧ w < dst + n then xor (evalRGs gs s (src + (w - dst))) (s w) else s w := by
  let P : ℕ → Prop := fun w => dst ≤ w ∧ w < dst + n
  have hwP : ∀ g ∈ gs, ∀ w, P w → ¬ touchesRG w g := by
    intro g hg w ⟨h1, h2⟩
    have hbw : dst + (w - dst) = w := by omega
    rw [← hbw]
    exact hw g hg (w - dst) (by omega)
  have hwPrev : ∀ g ∈ gs.reverse, ∀ w, P w → ¬ touchesRG w g :=
    fun g hg => hwP g (List.mem_reverse.mp hg)
  have hs_id : s = fun u => if P u then s u else s u := by ext u; split_ifs <;> rfl
  have hs1_dst : ∀ w, P w → evalRGs gs s w = s w := by
    intro w hPw
    conv_lhs => rw [hs_id]
    rw [evalRGs_override gs P hwP s s]
    dsimp only; rw [if_pos hPw]
  rw [evalRGs_append, evalRGs_append, copyRGs_spec hnF hdisj]
  set s1 := evalRGs gs s
  have hf_eq : (fun w => if dst ≤ w ∧ w < dst + n then xor (s1 (src + (w - dst))) (s1 w) else s1 w) =
      fun w => if P w then xor (s1 (src + (w - dst))) (s w) else s1 w := by
    ext w
    by_cases hPw : P w
    · simp only [P] at hPw ⊢; rw [if_pos hPw, if_pos hPw, hs1_dst w hPw]
    · simp only [P] at hPw ⊢; rw [if_neg hPw, if_neg hPw]
  rw [hf_eq, evalRGs_override gs.reverse P hwPrev s1 (fun w => xor (s1 (src + (w - dst))) (s w))]
  have hcancel : evalRGs gs.reverse s1 = s := by
    dsimp [s1]; rw [← evalRGs_append, evalRGs_reverse_cancel]
  rw [hcancel]

def cmpGeFwd (fuel : List ℕ) (m oneBit reg C carryOff tmp : ℕ) : List RG :=
  [(0, oneBit, 0, 0)] ++
    cAddCarriesFwd fuel (m + 1) oneBit reg (pow2Fuel fuel m - C) carryOff tmp

def cmpGeConst (fuel : List ℕ) (m oneBit reg C carryOff tmp out : ℕ) : List RG :=
  if C = 0 then [(0, out, 0, 0)]
  else
    let fwd := cmpGeFwd fuel m oneBit reg C carryOff tmp
    fwd ++ copyRGs fuel (carryOff + m) out 1 ++ fwd.reverse

@[fun_prop] lemma poly_cmpGeConst_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {m oneBit reg C carryOff tmp out : α → ℕ}
    (hf : Automatic.Poly fuel) (hm : Automatic.Poly m) (ho : Automatic.Poly oneBit)
    (hr : Automatic.Poly reg) (hC : Automatic.Poly C) (hco : Automatic.Poly carryOff)
    (ht : Automatic.Poly tmp) (hout : Automatic.Poly out) :
    Automatic.Poly (fun x => cmpGeConst (fuel x) (m x) (oneBit x) (reg x) (C x) (carryOff x) (tmp x) (out x)) := by
  have z : Automatic.Poly (fun _ : α => (0 : ℕ)) := Automatic.Poly.const 0
  have xone : Automatic.Poly (fun x => [(0, oneBit x, 0, 0)]) :=
    poly_cons_comp ((Automatic.Poly.const 0).pair (ho.pair (z.pair z))) (Automatic.Poly.const [])
  have hK := poly_sub_comp (poly_pow2Fuel_comp hf hm) hC
  have h1 := ho.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hf1 := hf.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hK1 := hK.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hco1 := hco.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have ht1 := ht.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hk : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hstep := poly_cAddStepFwd_comp hf1 h1 hr1 hK1 hco1 ht1 hk
  have hcar := poly_flatMap_comp hstep (poly_rangeFuel_comp hf hm)
  have hcar' : Automatic.Poly (fun x => cAddCarriesFwd (fuel x) (m x + 1) (oneBit x) (reg x)
      (pow2Fuel (fuel x) (m x) - C x) (carryOff x) (tmp x)) := by
    convert hcar using 1
    ext x; simp [cAddCarriesFwd]
  have hfwd := poly_append_comp xone hcar'
  have hcopy := poly_copyRGs_comp hf (poly_add_comp hco hm) hout (Automatic.Poly.const 1)
  have hbrF := poly_append_comp (poly_append_comp hfwd hcopy) (poly_listReverse_comp hfwd)
  have hbrT : Automatic.Poly (fun x => [(0, out x, 0, 0)]) :=
    poly_cons_comp ((Automatic.Poly.const 0).pair (hout.pair (z.pair z))) (Automatic.Poly.const [])
  exact poly_ite_of_bool (fun x => C x = 0) (poly_eq_comp hC z) hbrT hbrF (fun _ => by simp)

lemma cmpGeFwd_valid {N F m oneBit reg C carryOff tmp : ℕ}
    (hd : cAddDisjoint N (m + 1) oneBit reg carryOff tmp) :
    ∀ g ∈ cmpGeFwd (List.range F) m oneBit reg C carryOff tmp, validRG N g := by
  intro g hg
  rcases hd with ⟨hm1, hoN, htN, hrN, hcoN, hrc, hor, hoco, htr, htco, hot⟩
  have hd' : cAddDisjoint N (m + 1) oneBit reg carryOff tmp :=
    ⟨hm1, hoN, htN, hrN, hcoN, hrc, hor, hoco, htr, htco, hot⟩
  simp only [cmpGeFwd, cAddCarriesFwd, rangeFuel, List.mem_append, List.mem_singleton,
    List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq] at hg
  rcases hg with rfl | ⟨k, ⟨_, hkl⟩, hg⟩
  · exact Or.inl ⟨rfl, hoN⟩
  · exact cAddStepFwd_valid hd' (by omega) g hg

lemma cmpGeFwd_not_touches_out {N F m oneBit reg C carryOff tmp out : ℕ}
    (hd : cAddDisjoint N (m + 1) oneBit reg carryOff tmp)
    (hout1 : out ≠ oneBit) (hout2 : out ≠ tmp)
    (hout3 : out < reg ∨ reg + m ≤ out) (hout4 : out < carryOff ∨ carryOff + (m + 1) ≤ out) :
    ∀ g ∈ cmpGeFwd (List.range F) m oneBit reg C carryOff tmp, ¬ touchesRG out g := by
  clear hd
  intro g hg
  simp only [cmpGeFwd, cAddCarriesFwd, rangeFuel, List.mem_append, List.mem_singleton,
    List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq] at hg
  rcases hg with rfl | ⟨k, ⟨_, hkl⟩, hg⟩
  · simp [touchesRG, hout1.symm]
  · have hkl' : k < m := by clear hout1 hout2 hout3 hout4; omega
    have hrk : out ≠ reg + k := by rcases hout3 with h | h <;> omega
    have hck : out ≠ carryOff + k := by rcases hout4 with h | h <;> omega
    have hck1 : out ≠ carryOff + (k + 1) := by rcases hout4 with h | h <;> omega
    clear hkl hkl' hout3 hout4
    dsimp only [cAddStepFwd] at hg
    split_ifs at hg with hk0 hck_b
    · simp only [List.mem_singleton] at hg; subst hg
      have hrk0 : out ≠ reg := by simpa [hk0] using hrk
      have hck10 : out ≠ carryOff + 1 := by simpa [hk0] using hck1
      simp [touchesRG, hout1.symm, hrk0.symm, hck10.symm]
    · simp at hg
    · simp only [computeOrBit, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil,
        or_false] at hg
      rcases hg with ((h | h | h | h | h | h) | h) | (h | h | h | h | h | h) <;> subst h <;>
        simp [touchesRG, hrk.symm, hck.symm, hck1.symm, hout2.symm, hout1.symm]
    · simp only [List.mem_singleton] at hg; subst hg
      simp [touchesRG, hrk.symm, hck.symm, hck1.symm]

lemma cmpGeConst_valid {N F m oneBit reg C carryOff tmp out : ℕ}
    (hd : cAddDisjoint N (m + 1) oneBit reg carryOff tmp)
    (hout : out < N) (hout_c : out ≠ carryOff + m) :
    ∀ g ∈ cmpGeConst (List.range F) m oneBit reg C carryOff tmp out, validRG N g := by
  intro g hg
  dsimp only [cmpGeConst] at hg
  split_ifs at hg
  · simp only [List.mem_singleton] at hg; subst hg; exact Or.inl ⟨rfl, hout⟩
  · simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact cmpGeFwd_valid hd g hg
    · apply copyRGs_valid (by rcases hd with ⟨_, _, _, _, hcoN, _⟩; omega) (by omega)
        (fun b hb b' hb' => by
          have hb0 : b = 0 := by omega
          have hb0' : b' = 0 := by omega
          rw [hb0, hb0']; simpa using hout_c.symm) g hg
    · rw [List.mem_reverse] at hg; exact cmpGeFwd_valid hd g hg

lemma cmpGeConst_spec {N F m oneBit reg C carryOff tmp out : ℕ}
    (hd : cAddDisjoint N (m + 1) oneBit reg carryOff tmp) (hmF : m + 1 ≤ F) (hCF : m ≤ F)
    (hCN : C < 2 ^ m)
    (hout : out < N ∧ out ≠ oneBit ∧ out ≠ tmp ∧
      (out < reg ∨ reg + m ≤ out) ∧ (out < carryOff ∨ carryOff + (m + 1) ≤ out))
    (s : ℕ → Bool) (ho : s oneBit = false) (ht : s tmp = false)
    (hcar : ∀ k < m + 1, s (carryOff + k) = false) :
    evalRGs (cmpGeConst (List.range F) m oneBit reg C carryOff tmp out) s =
      fun w => if w = out then xor (decide (C ≤ bitsNat s reg m)) (s out) else s w := by
  dsimp only [cmpGeConst]
  by_cases hC0 : C = 0
  · subst hC0; rw [if_pos rfl, evalRGs, List.foldl_cons, List.foldl_nil, evalRG1_x]
    ext w; by_cases hw : w = out <;> simp [hw]
  · rw [if_neg hC0]
    have hm1 : 1 ≤ F := by omega
    have hdisj : ∀ b < 1, ∀ b' < 1, carryOff + m + b ≠ out + b' := by
      intro b hb b' hb'
      have hb0 : b = 0 := by omega
      have hb0' : b' = 0 := by omega
      rw [hb0, hb0']; omega
    have hnt : ∀ g ∈ cmpGeFwd (List.range F) m oneBit reg C carryOff tmp,
        ∀ b < 1, ¬ touchesRG (out + b) g := fun g hg b hb => by
      rw [show out + b = out by omega]
      exact cmpGeFwd_not_touches_out hd hout.2.1 hout.2.2.1 hout.2.2.2.1 hout.2.2.2.2 g hg
    rw [evalRGs_conjCopy_spec hm1 hdisj _ hnt s]
    have hf_val : evalRGs (cmpGeFwd (List.range F) m oneBit reg C carryOff tmp) s (carryOff + m) =
        decide (C ≤ bitsNat s reg m) := by
      rcases hd with ⟨hm2, hoN, htN, hrN, hcoN, hrc, hor, hoco, htr, htco, hot⟩
      have hd' : cAddDisjoint N (m + 1) oneBit reg carryOff tmp :=
        ⟨hm2, hoN, htN, hrN, hcoN, hrc, hor, hoco, htr, htco, hot⟩
      dsimp only [cmpGeFwd]
      have hs0_def : evalRGs [(0, oneBit, 0, 0)] s = fun w => if w = oneBit then !(s w) else s w := by
        ext w; simp [evalRGs, evalRG1_x]
      rw [evalRGs_append, hs0_def]
      set s0 : ℕ → Bool := fun w => if w = oneBit then !(s w) else s w
      have hs0_one : s0 oneBit = true := by dsimp [s0]; rw [if_pos rfl, ho]; rfl
      have hs0_tmp : s0 tmp = false := by dsimp [s0]; rw [if_neg hot.symm]; exact ht
      have hs0_car : ∀ k < m + 1, s0 (carryOff + k) = false := fun k hk => by
        dsimp [s0]; rw [if_neg (by omega)]; exact hcar k hk
      have hcarfwd := cAddCarriesFwd_spec hd' hmF (K := pow2Fuel (List.range F) m - C) s0 hs0_tmp hs0_car
      have hm_lt : m < m + 1 := Nat.lt_succ_self m
      have hm_ne : m ≠ 0 := by omega
      have hres := hcarfwd.2.1 m hm_lt
      rw [if_neg hm_ne, hs0_one, Bool.true_and, pow2Fuel_eq hCF] at hres
      rw [pow2Fuel_eq hCF, hres]
      have hbits : ∀ j < m, (bitsNat s0 reg (m + 1)).testBit j = (bitsNat s reg m).testBit j := by
        intro j hj
        rw [testBit_bitsNat _ _ _ _ (by omega), testBit_bitsNat _ _ _ _ hj]
        dsimp [s0]; rw [if_neg (by omega)]
      rw [natCarry_congr_bits _ _ (2 ^ m - C) m hbits]
      unfold natCarry
      have ha_lt : bitsNat s reg m < 2 ^ m := bitsNat_lt s reg m
      have hC_pos : 0 < C := Nat.pos_of_ne_zero hC0
      have hK_lt : 2 ^ m - C < 2 ^ m := by omega
      rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hK_lt]
      congr 1; apply propext; omega
    ext w
    by_cases hw : w = out
    · subst hw; simp [hf_val]
    · rw [if_neg (by omega), if_neg hw]

def cAddModConst (fuel : List ℕ) (m p K pow2m ctrl acc carryOff tmp oneBit ov tmpCmp : ℕ) : List RG :=
  if K = 0 then []
  else
    cAddConst fuel m ctrl acc K carryOff tmp ++
    cmpGeConst fuel m oneBit acc p carryOff tmp ov ++
    cAddConst fuel m ov acc (pow2m - p) carryOff tmp ++
    cmpGeConst fuel m oneBit acc K carryOff tmp tmpCmp ++
    [(0, tmpCmp, 0, 0), (2, ctrl, tmpCmp, ov), (0, tmpCmp, 0, 0)] ++
    cmpGeConst fuel m oneBit acc K carryOff tmp tmpCmp

@[fun_prop] lemma poly_cAddModConst_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {m p K pow2m ctrl acc carryOff tmp oneBit ov tmpCmp : α → ℕ}
    (hf : Automatic.Poly fuel) (hm : Automatic.Poly m) (hp : Automatic.Poly p)
    (hK : Automatic.Poly K) (hp2 : Automatic.Poly pow2m) (hc : Automatic.Poly ctrl)
    (ha : Automatic.Poly acc) (hco : Automatic.Poly carryOff) (ht : Automatic.Poly tmp)
    (ho : Automatic.Poly oneBit) (hov : Automatic.Poly ov) (htc : Automatic.Poly tmpCmp) :
    Automatic.Poly (fun x => cAddModConst (fuel x) (m x) (p x) (K x) (pow2m x)
      (ctrl x) (acc x) (carryOff x) (tmp x) (oneBit x) (ov x) (tmpCmp x)) := by
  have z : Automatic.Poly (fun _ : α => (0 : ℕ)) := Automatic.Poly.const 0
  have g1 := poly_cAddConst_comp hf hm hc ha hK hco ht
  have g2 := poly_cmpGeConst_comp hf hm ho ha hp hco ht hov
  have g3 := poly_cAddConst_comp hf hm hov ha (poly_sub_comp hp2 hp) hco ht
  have g4 := poly_cmpGeConst_comp hf hm ho ha hK hco ht htc
  have xtc : Automatic.Poly (fun x => (0, tmpCmp x, 0, 0)) :=
    (Automatic.Poly.const 0).pair (htc.pair (z.pair z))
  have ccx : Automatic.Poly (fun x => (2, ctrl x, tmpCmp x, ov x)) :=
    (Automatic.Poly.const 2).pair (hc.pair (htc.pair hov))
  have g5 : Automatic.Poly (fun x => [(0, tmpCmp x, 0, 0), (2, ctrl x, tmpCmp x, ov x), (0, tmpCmp x, 0, 0)]) :=
    poly_cons_comp xtc (poly_cons_comp ccx (poly_cons_comp xtc (Automatic.Poly.const [])))
  have hbody := poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp
    (poly_append_comp g1 g2) g3) g4) g5) g4
  exact poly_ite_of_bool (fun x => K x = 0) (poly_eq_comp hK z) (Automatic.Poly.const []) hbody
    (fun _ => by simp)

def cAddModDisjoint (N m ctrl acc carryOff tmp oneBit ov tmpCmp : ℕ) : Prop :=
  cAddDisjoint N (m + 1) oneBit acc carryOff tmp ∧
  cAddDisjoint N m ctrl acc carryOff tmp ∧
  (ctrl < acc ∨ acc + (m + 1) ≤ ctrl) ∧ (ctrl < carryOff ∨ carryOff + (m + 1) ≤ ctrl) ∧
  ov < N ∧ tmpCmp < N ∧ ctrl ≠ oneBit ∧
  (ov < acc ∨ acc + (m + 1) ≤ ov) ∧ (ov < carryOff ∨ carryOff + (m + 1) ≤ ov) ∧
  ov ≠ tmp ∧ ov ≠ oneBit ∧ ov ≠ ctrl ∧ ov ≠ tmpCmp ∧
  (tmpCmp < acc ∨ acc + (m + 1) ≤ tmpCmp) ∧ (tmpCmp < carryOff ∨ carryOff + (m + 1) ≤ tmpCmp) ∧
  tmpCmp ≠ tmp ∧ tmpCmp ≠ oneBit ∧ tmpCmp ≠ ctrl

lemma cAddModDisjoint_ov {N m ctrl acc carryOff tmp oneBit ov tmpCmp : ℕ}
    (hd : cAddModDisjoint N m ctrl acc carryOff tmp oneBit ov tmpCmp) :
    cAddDisjoint N m ov acc carryOff tmp := by
  rcases hd with ⟨_, hd2, _, _, hovN, _, _, hova, hovc, hovt, _⟩
  rcases hd2 with ⟨hm2, _, htN, haN, hcoN, hac, _, _, hta, htco, _⟩
  exact ⟨hm2, hovN, htN, haN, hcoN, hac,
    hova.imp id (fun h => Nat.le_trans (Nat.add_le_add_left (Nat.le_succ m) acc) h),
    hovc.imp id (fun h => Nat.le_trans (Nat.add_le_add_left (Nat.le_succ m) carryOff) h),
    hta, htco, hovt⟩

lemma cAddModConst_valid {N F m p K pow2m ctrl acc carryOff tmp oneBit ov tmpCmp : ℕ}
    (hd : cAddModDisjoint N m ctrl acc carryOff tmp oneBit ov tmpCmp) :
    ∀ g ∈ cAddModConst (List.range F) m p K pow2m ctrl acc carryOff tmp oneBit ov tmpCmp, validRG N g := by
  intro g hg
  have hd_ov := cAddModDisjoint_ov hd
  rcases hd with ⟨hd1, hd2, _, _, hovN, htcN, hco, hova, hovc, hovt, hovo, hovctrl, hovtc,
    htca, htcc, htct, htco1, htcctrl⟩
  dsimp only [cAddModConst] at hg
  split_ifs at hg
  · simp at hg
  · simp only [List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · exact cAddConst_valid hd2 g hg
    · exact cmpGeConst_valid hd1 hovN (by omega) g hg
    · exact cAddConst_valid hd_ov g hg
    · exact cmpGeConst_valid hd1 htcN (by omega) g hg
    · rcases hd2 with ⟨_, hcN, _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, htcN⟩
      · exact Or.inr (Or.inr ⟨rfl, hcN, htcN, hovN, htcctrl.symm, hovctrl.symm, hovtc.symm⟩)
      · exact Or.inl ⟨rfl, htcN⟩
    · exact cmpGeConst_valid hd1 htcN (by omega) g hg

lemma cAddModConst_spec {N F m p K ctrl acc carryOff tmp oneBit ov tmpCmp : ℕ}
    (hd : cAddModDisjoint N m ctrl acc carryOff tmp oneBit ov tmpCmp) (hmF : m + 1 ≤ F)
    (hp : 0 < p) (h2p : 2 * p ≤ 2 ^ m) (hK : K < p)
    (s : ℕ → Bool) (hacc : bitsNat s acc m < p)
    (ht : s tmp = false) (ho : s oneBit = false) (hov : s ov = false) (htc : s tmpCmp = false)
    (hcar : ∀ k < m + 1, s (carryOff + k) = false) :
    let s' := evalRGs (cAddModConst (List.range F) m p K (2 ^ m) ctrl acc carryOff tmp oneBit ov tmpCmp) s
    s' tmp = false ∧ s' oneBit = false ∧ s' ov = false ∧ s' tmpCmp = false ∧
    (∀ k < m + 1, s' (carryOff + k) = false) ∧
    bitsNat s' acc m = (if s ctrl then (bitsNat s acc m + K) % p else bitsNat s acc m) ∧
    (∀ w, (∀ k < m, w ≠ acc + k) → (∀ k < m + 1, w ≠ carryOff + k) →
      w ≠ tmp → w ≠ oneBit → w ≠ ov → w ≠ tmpCmp → s' w = s w) := by
  dsimp only [cAddModConst]
  by_cases hK0 : K = 0
  · subst hK0; rw [if_pos rfl, show evalRGs [] s = s from rfl]
    refine ⟨ht, ho, hov, htc, hcar, ?_, fun _ _ _ _ _ _ _ => rfl⟩
    by_cases hs : s ctrl <;> simp [hs, Nat.mod_eq_of_lt hacc]
  · rw [if_neg hK0]
    have hm_le : m ≤ F := by omega
    have hp_lt : p < 2 ^ m := by omega
    have hK_lt : K < 2 ^ m := by omega
    have hd_ov := cAddModDisjoint_ov hd
    rcases hd with ⟨hd1, hd2, hca1, hcco1, hovN, htcN, hco, hova, hovc, hovt, hovo, hovctrl, hovtc,
      htca, htcc, htct, htco1, htcctrl⟩
    have hc_not_acc : ∀ k < m, ctrl ≠ acc + k := fun k hk => by rcases hca1 with h | h <;> omega
    have hc_not_car : ∀ k < m + 1, ctrl ≠ carryOff + k := fun k hk => by rcases hcco1 with h | h <;> omega
    have ho_not_acc : ∀ k < m, oneBit ≠ acc + k := fun k hk => by rcases hd1.2.2.2.2.2.2.1 with h | h <;> omega
    have ho_not_car : ∀ k < m + 1, oneBit ≠ carryOff + k := fun k hk => by rcases hd1.2.2.2.2.2.2.2.1 with h | h <;> omega
    have hov_not_acc : ∀ k < m, ov ≠ acc + k := fun k hk => by rcases hova with h | h <;> omega
    have hov_not_car : ∀ k < m + 1, ov ≠ carryOff + k := fun k hk => by rcases hovc with h | h <;> omega
    have htc_not_acc : ∀ k < m, tmpCmp ≠ acc + k := fun k hk => by rcases htca with h | h <;> omega
    have htc_not_car : ∀ k < m + 1, tmpCmp ≠ carryOff + k := fun k hk => by rcases htcc with h | h <;> omega
    have hout_ov : ov < N ∧ ov ≠ oneBit ∧ ov ≠ tmp ∧
        (ov < acc ∨ acc + m ≤ ov) ∧ (ov < carryOff ∨ carryOff + (m + 1) ≤ ov) :=
      ⟨hovN, hovo, hovt, hova.imp id (fun h => by omega), hovc⟩
    have hout_tc : tmpCmp < N ∧ tmpCmp ≠ oneBit ∧ tmpCmp ≠ tmp ∧
        (tmpCmp < acc ∨ acc + m ≤ tmpCmp) ∧ (tmpCmp < carryOff ∨ carryOff + (m + 1) ≤ tmpCmp) :=
      ⟨htcN, htco1, htct, htca.imp id (fun h => by omega), htcc⟩
    have hd1' : cAddDisjoint N (m + 1) oneBit acc carryOff tmp := hd1
    have hd2' : cAddDisjoint N m ctrl acc carryOff tmp := hd2
    have hct : ctrl ≠ tmp := hd2.2.2.2.2.2.2.2.2.2.2
    have hot1 : oneBit ≠ tmp := hd1.2.2.2.2.2.2.2.2.2.2
    have hm_not_car : ∀ j < m, carryOff + m ≠ carryOff + j := fun j hj => Nat.ne_of_gt (by omega)
    have hm_not_acc : ∀ j < m, carryOff + m ≠ acc + j := fun j hj => by
      rcases hd1.2.2.2.2.2.1 with h | h <;> omega
    have hm_not_tmp : carryOff + m ≠ tmp := by
      rcases hd1.2.2.2.2.2.2.2.2.2.1 with h | h <;> omega
    clear hca1 hcco1 hova hovc htca htcc hd1 hd2
    have hbits_congr : ∀ (x y : ℕ → Bool), (∀ k < m, x (acc + k) = y (acc + k)) →
        bitsNat x acc m = bitsNat y acc m := fun x y hxy =>
      Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; rw [hxy k hk]
    rw [evalRGs_append, evalRGs_append, evalRGs_append, evalRGs_append, evalRGs_append]
    -- Use opaque state variables via generalize to prevent exponential isDefEq blowup
    have hstep1 := cAddConst_spec hd2' hm_le (K := K) s ht (fun k hk => hcar k (by omega))
    generalize evalRGs (cAddConst (List.range F) m ctrl acc K carryOff tmp) s = s1 at hstep1 ⊢
    have hs1_car : ∀ k < m + 1, s1 (carryOff + k) = false := fun k hk => by
      by_cases hkm : k < m
      · exact hstep1.2.1 k hkm
      · have hk_eq : k = m := by omega
        rw [hk_eq, hstep1.2.2.2 (carryOff + m) hm_not_acc hm_not_car hm_not_tmp]
        exact hcar m (by omega)
    have hs1_ctrl : s1 ctrl = s ctrl :=
      hstep1.2.2.2 ctrl hc_not_acc (fun j hj => hc_not_car j (by omega)) hct
    have hs1_one : s1 oneBit = false := by
      rw [hstep1.2.2.2 oneBit ho_not_acc (fun j hj => ho_not_car j (by omega)) hot1, ho]
    have hs1_ov : s1 ov = false := by
      rw [hstep1.2.2.2 ov hov_not_acc (fun j hj => hov_not_car j (by omega)) hovt, hov]
    have hs1_tc : s1 tmpCmp = false := by
      rw [hstep1.2.2.2 tmpCmp htc_not_acc (fun j hj => htc_not_car j (by omega)) htct, htc]
    have hs1_acc_lt : bitsNat s1 acc m < 2 * p := by
      rw [hstep1.2.2.1]; split_ifs
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
    have hstep2 := cmpGeConst_spec hd1' hmF hm_le hp_lt hout_ov s1 hs1_one hstep1.1 hs1_car
    generalize evalRGs (cmpGeConst (List.range F) m oneBit acc p carryOff tmp ov) s1 = s2 at hstep2 ⊢
    have hs2_eq : ∀ w, s2 w = if w = ov then xor (decide (p ≤ bitsNat s1 acc m)) (s1 ov) else s1 w :=
      fun w => congrFun hstep2 w
    have hs2_ov : s2 ov = decide (p ≤ bitsNat s1 acc m) := by
      rw [hs2_eq, if_pos rfl, hs1_ov, Bool.xor_false]
    have hs2_acc : bitsNat s2 acc m = bitsNat s1 acc m :=
      hbits_congr s2 s1 fun k hk => by rw [hs2_eq, if_neg (hov_not_acc k hk).symm]
    have hs2_car : ∀ k < m + 1, s2 (carryOff + k) = false := fun k hk => by
      rw [hs2_eq, if_neg (hov_not_car k hk).symm, hs1_car k hk]
    have hs2_tmp : s2 tmp = false := by rw [hs2_eq, if_neg hovt.symm, hstep1.1]
    have hs2_one : s2 oneBit = false := by rw [hs2_eq, if_neg hovo.symm, hs1_one]
    have hs2_tc : s2 tmpCmp = false := by rw [hs2_eq, if_neg hovtc.symm, hs1_tc]
    have hs2_ctrl : s2 ctrl = s ctrl := by rw [hs2_eq, if_neg hovctrl.symm, hs1_ctrl]
    have hstep3 := cAddConst_spec hd_ov hm_le (K := 2 ^ m - p) s2 hs2_tmp (fun k hk => hs2_car k (by omega))
    generalize evalRGs (cAddConst (List.range F) m ov acc (2 ^ m - p) carryOff tmp) s2 = s3 at hstep3 ⊢
    have hs3_car : ∀ k < m + 1, s3 (carryOff + k) = false := fun k hk => by
      by_cases hkm : k < m
      · exact hstep3.2.1 k hkm
      · have hk_eq : k = m := by omega
        rw [hk_eq, hstep3.2.2.2 (carryOff + m) hm_not_acc hm_not_car hm_not_tmp]
        exact hs2_car m (by omega)
    have hs3_one : s3 oneBit = false := by
      rw [hstep3.2.2.2 oneBit ho_not_acc (fun j hj => ho_not_car j (by omega)) hot1, hs2_one]
    have hs3_ov : s3 ov = s2 ov := by
      rw [hstep3.2.2.2 ov hov_not_acc (fun j hj => hov_not_car j (by omega)) hovt]
    have hs3_tc : s3 tmpCmp = false := by
      rw [hstep3.2.2.2 tmpCmp htc_not_acc (fun j hj => htc_not_car j (by omega)) htct, hs2_tc]
    have hs3_ctrl : s3 ctrl = s ctrl := by
      rw [hstep3.2.2.2 ctrl hc_not_acc (fun j hj => hc_not_car j (by omega)) hct, hs2_ctrl]
    have hs3_acc : bitsNat s3 acc m =
        (if s ctrl then (bitsNat s acc m + K) % p else bitsNat s acc m) := by
      rw [hstep3.2.2.1, hs2_ov, hs2_acc, hstep1.2.2.1]
      by_cases hct_b : s ctrl = true
      · rw [if_pos hct_b, if_pos hct_b, Nat.mod_eq_of_lt (by omega)]
        by_cases hge : p ≤ bitsNat s acc m + K
        · rw [if_pos (decide_eq_true hge)]
          have hsub : bitsNat s acc m + K + (2 ^ m - p) = 2 ^ m + (bitsNat s acc m + K - p) := by omega
          have hmodp : (bitsNat s acc m + K) % p = bitsNat s acc m + K - p := by
            rw [show bitsNat s acc m + K = p + (bitsNat s acc m + K - p) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hmodp]
        · rw [if_neg (by simpa using hge), Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hct_b, if_neg hct_b, if_neg (by simpa using (not_le_of_gt hacc))]
    have hs3_ov_eq : s3 ov = (s ctrl && !decide (K ≤ bitsNat s3 acc m)) := by
      rw [hs3_ov, hs2_ov, hs3_acc, hstep1.2.2.1]
      by_cases hct_b : s ctrl = true
      · rw [if_pos hct_b, if_pos hct_b, hct_b, Bool.true_and, Nat.mod_eq_of_lt (by omega)]
        by_cases hge : p ≤ bitsNat s acc m + K
        · have hlt_mod : (bitsNat s acc m + K) % p < K := by
            rw [show bitsNat s acc m + K = p + (bitsNat s acc m + K - p) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega
          simp [hge, not_le_of_gt hlt_mod]
        · have hge_mod : K ≤ (bitsNat s acc m + K) % p := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp [hge, hge_mod]
      · have hcf : s ctrl = false := Bool.eq_false_iff.mpr hct_b
        simp [hcf, not_le_of_gt hacc]
    have hstep4 := cmpGeConst_spec hd1' hmF hm_le hK_lt hout_tc s3 hs3_one hstep3.1 hs3_car
    generalize evalRGs (cmpGeConst (List.range F) m oneBit acc K carryOff tmp tmpCmp) s3 = s4 at hstep4 ⊢
    have hs4_eq : ∀ w, s4 w = if w = tmpCmp then xor (decide (K ≤ bitsNat s3 acc m)) (s3 tmpCmp) else s3 w :=
      fun w => congrFun hstep4 w
    have hs4_tc : s4 tmpCmp = decide (K ≤ bitsNat s3 acc m) := by
      rw [hs4_eq, if_pos rfl, hs3_tc, Bool.xor_false]
    have hs4_ov : s4 ov = s3 ov := by rw [hs4_eq, if_neg hovtc]
    have hs4_ctrl : s4 ctrl = s ctrl := by rw [hs4_eq, if_neg htcctrl.symm, hs3_ctrl]
    have hs5_def : evalRGs [(0, tmpCmp, 0, 0), (2, ctrl, tmpCmp, ov), (0, tmpCmp, 0, 0)] s4 =
        fun w => if w = ov then xor (s4 ov) (s4 ctrl && !(s4 tmpCmp)) else s4 w := by
      ext w
      simp only [evalRGs, List.foldl_cons, List.foldl_nil,
        evalRG1_x tmpCmp, evalRG1_ccx ctrl tmpCmp ov htcctrl.symm hovctrl.symm hovtc.symm]
      by_cases hw : w = ov
      · subst hw; simp [hovtc, hovtc.symm, htcctrl, htcctrl.symm]
      · by_cases hwtc : w = tmpCmp <;> simp [hw, hwtc, hovtc, hovtc.symm]
    generalize evalRGs [(0, tmpCmp, 0, 0), (2, ctrl, tmpCmp, ov), (0, tmpCmp, 0, 0)] s4 = s5 at hs5_def ⊢
    have hs5_eq : ∀ w, s5 w = if w = ov then xor (s4 ov) (s4 ctrl && !(s4 tmpCmp)) else s4 w :=
      fun w => congrFun hs5_def w
    have hs5_ov : s5 ov = false := by
      rw [hs5_eq, if_pos rfl, hs4_ov, hs4_ctrl, hs4_tc, hs3_ov_eq, Bool.xor_self]
    have hs5_acc : bitsNat s5 acc m = bitsNat s3 acc m :=
      hbits_congr s5 s3 fun k hk => by
        rw [hs5_eq, if_neg (hov_not_acc k hk).symm, hs4_eq, if_neg (htc_not_acc k hk).symm]
    have hs5_car : ∀ k < m + 1, s5 (carryOff + k) = false := fun k hk => by
      rw [hs5_eq, if_neg (hov_not_car k hk).symm, hs4_eq, if_neg (htc_not_car k hk).symm, hs3_car k hk]
    have hs5_tmp : s5 tmp = false := by
      rw [hs5_eq, if_neg hovt.symm, hs4_eq, if_neg htct.symm, hstep3.1]
    have hs5_one : s5 oneBit = false := by
      rw [hs5_eq, if_neg hovo.symm, hs4_eq, if_neg htco1.symm, hs3_one]
    have hs5_tc : s5 tmpCmp = decide (K ≤ bitsNat s3 acc m) := by
      rw [hs5_eq, if_neg hovtc.symm, hs4_tc]
    have hstep6 := cmpGeConst_spec hd1' hmF hm_le hK_lt hout_tc s5 hs5_one hs5_tmp hs5_car
    generalize evalRGs (cmpGeConst (List.range F) m oneBit acc K carryOff tmp tmpCmp) s5 = s6 at hstep6 ⊢
    have hs6_eq : ∀ w, s6 w = if w = tmpCmp then xor (decide (K ≤ bitsNat s5 acc m)) (s5 tmpCmp) else s5 w :=
      fun w => congrFun hstep6 w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs6_eq, if_neg htct.symm, hs5_tmp]
    · rw [hs6_eq, if_neg htco1.symm, hs5_one]
    · rw [hs6_eq, if_neg hovtc, hs5_ov]
    · rw [hs6_eq, if_pos rfl, hs5_acc, hs5_tc, Bool.xor_self]
    · intro k hk; rw [hs6_eq, if_neg (htc_not_car k hk).symm, hs5_car k hk]
    · rw [← hs3_acc, ← hs5_acc]
      exact hbits_congr s6 s5 fun k hk => by rw [hs6_eq, if_neg (htc_not_acc k hk).symm]
    · intro w hw1 hw2 hw3 hw4 hw5 hw6
      have hw_car_m : ∀ k < m, w ≠ carryOff + k := fun k hk => hw2 k (by omega)
      have hs1_w : s1 w = s w := hstep1.2.2.2 w hw1 hw_car_m hw3
      have hs2_w : s2 w = s1 w := by rw [hs2_eq, if_neg hw5]
      have hs3_w : s3 w = s2 w := hstep3.2.2.2 w hw1 hw_car_m hw3
      have hs4_w : s4 w = s3 w := by rw [hs4_eq, if_neg hw6]
      have hs5_w : s5 w = s4 w := by rw [hs5_eq, if_neg hw5]
      have hs6_w : s6 w = s5 w := by rw [hs6_eq, if_neg hw6]
      rw [hs6_w, hs5_w, hs4_w, hs3_w, hs2_w, hs1_w]

-- 4.5 Modular matrix-vector multiply, register swap, `permLinRGs`, and `Lperm_uniform`

def matVecRowAcc (fuel : List ℕ) (p r W srcOff i : ℕ) (M : List ℕ)
    (acc carryOff tmp oneBit ov tmpCmp : ℕ) : List RG :=
  let pow2m := pow2Fuel fuel (W + 1)
  (rangeFuel fuel r).flatMap fun j =>
    let entry := M[i * r + j]?.getD 0
    (rangeFuel fuel W).flatMap fun b =>
      cAddModConst fuel (W + 1) p ((entry * pow2Fuel fuel b) % p) pow2m
        (srcOff + j * W + b) acc carryOff tmp oneBit ov tmpCmp

def matVecRow (fuel : List ℕ) (p r W srcOff dstOff i : ℕ) (M : List ℕ)
    (acc carryOff tmp oneBit ov tmpCmp : ℕ) : List RG :=
  let fwd := matVecRowAcc fuel p r W srcOff i M acc carryOff tmp oneBit ov tmpCmp
  fwd ++ copyRGs fuel acc (dstOff + i * W) W ++ fwd.reverse

def matVecXorMod (fuel : List ℕ) (p r W srcOff dstOff : ℕ) (M : List ℕ)
    (acc carryOff tmp oneBit ov tmpCmp : ℕ) : List RG :=
  (rangeFuel fuel r).flatMap fun i =>
    matVecRow fuel p r W srcOff dstOff i M acc carryOff tmp oneBit ov tmpCmp

def swapRegs (fuel : List ℕ) (len off1 off2 : ℕ) : List RG :=
  (rangeFuel fuel len).flatMap fun k =>
    [(1, off1 + k, off2 + k, 0), (1, off2 + k, off1 + k, 0), (1, off1 + k, off2 + k, 0)]


def permLinN (r W : ℕ) : ℕ := (2 * r + 3) * W + 8

def fCoeffsRaw (fuel : List ℕ) (r : ℕ) (bins : List ℕ) : List ℕ :=
  (rangeFuel fuel r).map (fun j => bins[2 + j]?.getD 0)


@[fun_prop] lemma poly_matVecRowAcc_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {p r W srcOff i : α → ℕ} {M : α → List ℕ}
    {acc carryOff tmp oneBit ov tmpCmp : α → ℕ}
    (hf : Automatic.Poly fuel) (hp : Automatic.Poly p) (hr : Automatic.Poly r)
    (hW : Automatic.Poly W) (hs : Automatic.Poly srcOff) (hi : Automatic.Poly i)
    (hM : Automatic.Poly M) (ha : Automatic.Poly acc) (hco : Automatic.Poly carryOff)
    (ht : Automatic.Poly tmp) (ho : Automatic.Poly oneBit) (hov : Automatic.Poly ov)
    (htc : Automatic.Poly tmpCmp) :
    Automatic.Poly (fun x => matVecRowAcc (fuel x) (p x) (r x) (W x) (srcOff x) (i x) (M x)
      (acc x) (carryOff x) (tmp x) (oneBit x) (ov x) (tmpCmp x)) := by
  let f1 := fun q : α × ℕ => q.1
  have hf1 := hf.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have hW1 := hW.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have hs1 := hs.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have hi1 := hi.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have hM1 := hM.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have ha1 := ha.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have hco1 := hco.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have ht1 := ht.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have ho1 := ho.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have hov1 := hov.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have htc1 := htc.comp (Automatic.Poly.fst : Automatic.Poly f1)
  have hj : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hentry := poly_getD_comp 0 hM1 (poly_add_comp (poly_mul_comp hi1 hr1) hj)
  let f2 := fun q : (α × ℕ) × ℕ => q.1
  have hf2 := hf1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have hp2 := hp1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have hW2 := hW1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have hs2 := hs1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have ha2 := ha1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have hco2 := hco1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have ht2 := ht1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have ho2 := ho1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have hov2 := hov1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have htc2 := htc1.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have hj2 := hj.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have hentry2 := hentry.comp (Automatic.Poly.fst : Automatic.Poly f2)
  have hb : Automatic.Poly (fun q : (α × ℕ) × ℕ => q.2) := Automatic.Poly.snd
  have hm2 := poly_add_comp hW2 (Automatic.Poly.const 1)
  have hpow2m := poly_pow2Fuel_comp hf2 hm2
  have hK := poly_mod_comp (poly_mul_comp hentry2 (poly_pow2Fuel_comp hf2 hb)) hp2
  have hctrl := poly_add_comp (poly_add_comp hs2 (poly_mul_comp hj2 hW2)) hb
  have hinner := poly_cAddModConst_comp hf2 hm2 hp2 hK hpow2m hctrl ha2 hco2 ht2 ho2 hov2 htc2
  have hmid := poly_flatMap_comp hinner (poly_rangeFuel_comp hf1 hW1)
  exact poly_flatMap_comp hmid (poly_rangeFuel_comp hf hr)

@[fun_prop] lemma poly_fCoeffsRaw_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {r : α → ℕ} {bins : α → List ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hb : Automatic.Poly bins) :
    Automatic.Poly (fun x => fCoeffsRaw (fuel x) (r x) (bins x)) := by
  have hb1 := hb.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hj : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  exact poly_map_comp (poly_getD_comp 0 hb1 (poly_add_comp (Automatic.Poly.const 2) hj))
    (poly_rangeFuel_comp hf hr)

@[fun_prop] lemma poly_matVecXorMod_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {p r W srcOff dstOff : α → ℕ} {M : α → List ℕ}
    {acc carryOff tmp oneBit ov tmpCmp : α → ℕ}
    (hf : Automatic.Poly fuel) (hp : Automatic.Poly p) (hr : Automatic.Poly r)
    (hW : Automatic.Poly W) (hs : Automatic.Poly srcOff) (hd : Automatic.Poly dstOff)
    (hM : Automatic.Poly M) (ha : Automatic.Poly acc) (hco : Automatic.Poly carryOff)
    (ht : Automatic.Poly tmp) (ho : Automatic.Poly oneBit) (hov : Automatic.Poly ov)
    (htc : Automatic.Poly tmpCmp) :
    Automatic.Poly (fun x => matVecXorMod (fuel x) (p x) (r x) (W x) (srcOff x) (dstOff x) (M x)
      (acc x) (carryOff x) (tmp x) (oneBit x) (ov x) (tmpCmp x)) := by
  have hf1 := hf.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hp1 := hp.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hW1 := hW.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hs1 := hs.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hd1 := hd.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hM1 := hM.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have ha1 := ha.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hco1 := hco.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have ht1 := ht.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have ho1 := ho.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hov1 := hov.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have htc1 := htc.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hi : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have hfwd := poly_matVecRowAcc_comp hf1 hp1 hr1 hW1 hs1 hi hM1 ha1 hco1 ht1 ho1 hov1 htc1
  have hcopy := poly_copyRGs_comp hf1 ha1 (poly_add_comp hd1 (poly_mul_comp hi hW1)) hW1
  have hrow := poly_append_comp (poly_append_comp hfwd hcopy) (poly_listReverse_comp hfwd)
  exact poly_flatMap_comp hrow (poly_rangeFuel_comp hf hr)

@[fun_prop] lemma poly_swapRegs_comp {α : Type} [Automatic.Coding α]
    {fuel : α → List ℕ} {len off1 off2 : α → ℕ}
    (hf : Automatic.Poly fuel) (hl : Automatic.Poly len)
    (h1 : Automatic.Poly off1) (h2 : Automatic.Poly off2) :
    Automatic.Poly (fun x => swapRegs (fuel x) (len x) (off1 x) (off2 x)) := by
  have z0 : Automatic.Poly (fun _ : α × ℕ => (0 : ℕ)) := Automatic.Poly.const 0
  have mk (a b : α × ℕ → ℕ) (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
      Automatic.Poly (fun q : α × ℕ => (1, a q, b q, 0)) :=
    (Automatic.Poly.const 1).pair (ha.pair (hb.pair z0))
  have h1' := h1.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have h2' := h2.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hk : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  have ha := poly_add_comp h1' hk
  have hb := poly_add_comp h2' hk
  have htrip := poly_cons_comp (mk _ _ ha hb)
    (poly_cons_comp (mk _ _ hb ha) (poly_cons_comp (mk _ _ ha hb) (Automatic.Poly.const [])))
  exact poly_flatMap_comp htrip (poly_rangeFuel_comp hf hl)


lemma cAddStepFwd_not_touches {F ctrl reg K carryOff tmp k w : ℕ}
    (hwc : w ≠ ctrl) (hwt : w ≠ tmp) (hwr : w ≠ reg + k)
    (hwc1 : w ≠ carryOff + k) (hwc2 : w ≠ carryOff + (k + 1)) :
    ∀ g ∈ cAddStepFwd (List.range F) ctrl reg K carryOff tmp k, ¬ touchesRG w g := by
  intro g hg
  dsimp only [cAddStepFwd] at hg
  split_ifs at hg
  · simp only [List.mem_singleton] at hg; subst hg; simp [touchesRG, hwc.symm, hwr.symm, hwc2.symm]; omega
  · simp at hg
  · simp only [computeOrBit, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((h | h | h | h | h | h) | h) | (h | h | h | h | h | h) <;> subst h <;>
      simp [touchesRG, hwc.symm, hwt.symm, hwr.symm, hwc1.symm, hwc2.symm]
  · simp only [List.mem_singleton] at hg; subst hg; simp [touchesRG, hwr.symm, hwc1.symm, hwc2.symm]

lemma cAddModConst_not_touches {F m p K pow2m ctrl acc carryOff tmp oneBit ov tmpCmp w : ℕ}
    (hwc : w ≠ ctrl) (hwa : ∀ k < m, w ≠ acc + k) (hwco : ∀ k < m + 1, w ≠ carryOff + k)
    (hwt : w ≠ tmp) (hwo : w ≠ oneBit) (hwov : w ≠ ov) (hwtc : w ≠ tmpCmp) :
    ∀ g ∈ cAddModConst (List.range F) m p K pow2m ctrl acc carryOff tmp oneBit ov tmpCmp, ¬ touchesRG w g := by
  have hadd_nt : ∀ c K', w ≠ c → ∀ g ∈ cAddConst (List.range F) m c acc K' carryOff tmp, ¬ touchesRG w g := by
    intro c K' hwc' g hg
    dsimp only [cAddConst, cAddCarriesFwd, cAddSumBwd, rangeFuel] at hg
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq] at hg
    rcases hg with ⟨k, ⟨_, hkl⟩, hg⟩ | ⟨step, ⟨_, hstep⟩, hg⟩
    · exact cAddStepFwd_not_touches hwc' hwt (hwa k (by omega)) (hwco k (by omega)) (hwco (k + 1) (by omega)) g hg
    · have hwa1 : w ≠ acc + (m - 1 - step) := hwa (m - 1 - step) (by omega)
      have hwco1 : w ≠ carryOff + (m - 1 - step) := hwco (m - 1 - step) (by omega)
      rcases hg with (hg | hg) | hg
      · split_ifs at hg with hlt
        · rw [List.mem_reverse] at hg
          exact cAddStepFwd_not_touches hwc' hwt hwa1 hwco1 (hwco (m - 1 - step + 1) (by omega)) g hg
        · simp at hg
      · split_ifs at hg with hbit
        · simp only [List.mem_singleton] at hg; subst hg; simp [touchesRG, hwc'.symm, hwa1.symm]
        · simp at hg
      · split_ifs at hg with hpos
        · simp only [List.mem_singleton] at hg; subst hg; simp [touchesRG, hwco1.symm, hwa1.symm]
        · simp at hg
  intro g hg
  have hcmp_nt : ∀ C out', w ≠ out' → ∀ g ∈ cmpGeConst (List.range F) m oneBit acc C carryOff tmp out', ¬ touchesRG w g := by
    intro C out' hwout g hg'
    dsimp only [cmpGeConst] at hg'
    split_ifs at hg'
    · simp only [List.mem_singleton] at hg'; subst hg'; simp [touchesRG, hwout.symm]
    · simp only [List.mem_append] at hg'
      have hfwd_nt : ∀ g ∈ cmpGeFwd (List.range F) m oneBit acc C carryOff tmp, ¬ touchesRG w g := by
        intro g1 hg1
        simp only [cmpGeFwd, cAddCarriesFwd, rangeFuel, List.mem_append, List.mem_singleton,
          List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq] at hg1
        rcases hg1 with rfl | ⟨k, ⟨_, hkl⟩, hg1⟩
        · simp [touchesRG, hwo.symm]
        · exact cAddStepFwd_not_touches hwo hwt (hwa k (by omega)) (hwco k (by omega)) (hwco (k + 1) (by omega)) g1 hg1
      rcases hg' with (hg' | hg') | hg'
      · exact hfwd_nt g hg'
      · simp only [copyRGs, rangeFuel, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hg'
        rcases hg' with ⟨b, ⟨_, hb⟩, rfl⟩
        have hb0 : b = 0 := by omega
        subst hb0; simp [touchesRG, (hwco m (by omega)).symm, hwout.symm]
      · rw [List.mem_reverse] at hg'; exact hfwd_nt g hg'
  dsimp only [cAddModConst] at hg
  split_ifs at hg
  · simp at hg
  · simp only [List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · exact hadd_nt ctrl K hwc g hg
    · exact hcmp_nt p ov hwov g hg
    · exact hadd_nt ov (pow2m - p) hwov g hg
    · exact hcmp_nt K tmpCmp hwtc g hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [touchesRG, hwtc.symm, hwc.symm, hwov.symm]
    · exact hcmp_nt K tmpCmp hwtc g hg

lemma cAddModDisjoint_layout {r W srcOff j b : ℕ} (hW : 1 ≤ W) (hj : j < r) (hb : b < W)
    (hsrc : srcOff + r * W ≤ (2 * r + 1) * W) :
    cAddModDisjoint (permLinN r W) (W + 1) (srcOff + j * W + b)
      ((2 * r + 1) * W) ((2 * r + 2) * W + 2)
      ((2 * r + 3) * W + 4) ((2 * r + 3) * W + 5) ((2 * r + 3) * W + 6) ((2 * r + 3) * W + 7) := by
  have hjb : j * W + b < r * W := by
    calc j * W + b < j * W + W := by omega
      _ = (j + 1) * W := by ring
      _ ≤ r * W := Nat.mul_le_mul_right W hj
  have hctrl_lt : srcOff + j * W + b < (2 * r + 1) * W := by omega
  have ha1 : (2 * r + 1) * W + (W + 2) = (2 * r + 2) * W + 2 := by ring
  have hc1 : (2 * r + 2) * W + 2 + (W + 2) = (2 * r + 3) * W + 4 := by ring
  have hN : permLinN r W = (2 * r + 3) * W + 8 := rfl
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, Or.inl (by omega), Or.inr (by omega),
      Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, Or.inl (by omega), Or.inl (by omega),
      Or.inl (by omega), Or.inr (by omega), Or.inr (by omega), by omega⟩,
    Or.inl (by omega), Or.inl (by omega), by omega, by omega, by omega,
    Or.inr (by omega), Or.inr (by omega), by omega, by omega, by omega, by omega,
    Or.inr (by omega), Or.inr (by omega), by omega, by omega, by omega⟩


lemma matVecRowAcc_valid {F p r W srcOff i : ℕ} {M : List ℕ} (hW : 1 ≤ W)
    (hsrc : srcOff + r * W ≤ (2 * r + 1) * W) :
    ∀ g ∈ matVecRowAcc (List.range F) p r W srcOff i M ((2 * r + 1) * W) ((2 * r + 2) * W + 2)
      ((2 * r + 3) * W + 4) ((2 * r + 3) * W + 5) ((2 * r + 3) * W + 6) ((2 * r + 3) * W + 7),
      validRG (permLinN r W) g := by
  intro g hg
  simp only [matVecRowAcc, rangeFuel, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hg
  rcases hg with ⟨j, ⟨_, hj⟩, b, ⟨_, hb⟩, hg⟩
  exact cAddModConst_valid (cAddModDisjoint_layout hW hj hb hsrc) g hg

lemma matVecRowAcc_not_touches_lt {F p r W srcOff i : ℕ} {M : List ℕ} (w : ℕ)
    (hw_lt : w < (2 * r + 1) * W) (hw_src : ∀ j < r, ∀ b < W, w ≠ srcOff + j * W + b) :
    ∀ g ∈ matVecRowAcc (List.range F) p r W srcOff i M ((2 * r + 1) * W) ((2 * r + 2) * W + 2)
      ((2 * r + 3) * W + 4) ((2 * r + 3) * W + 5) ((2 * r + 3) * W + 6) ((2 * r + 3) * W + 7),
      ¬ touchesRG w g := by
  intro g hg
  have h21_22 : (2 * r + 2) * W = (2 * r + 1) * W + W := by ring
  have h21_23 : (2 * r + 3) * W = (2 * r + 1) * W + 2 * W := by ring
  simp only [matVecRowAcc, rangeFuel, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hg
  rcases hg with ⟨j, ⟨_, hj⟩, b, ⟨_, hb⟩, hg⟩
  exact cAddModConst_not_touches (hw_src j hj b hb)
    (fun k hk => by omega) (fun k hk => by omega)
    (by omega) (by omega) (by omega) (by omega) g hg

lemma matVecRowAcc_spec {F p r W srcOff i : ℕ} {M : List ℕ}
    (hF : (2 * r + 3) * W + 8 ≤ F) (hr : 1 ≤ r) (hW : 1 ≤ W)
    (hp : 0 < p) (hpW : p < 2 ^ W) (hsrc : srcOff + r * W ≤ (2 * r + 1) * W)
    (s : ℕ → Bool)
    (hanc : (∀ k < W + 1, s ((2 * r + 1) * W + k) = false) ∧
      (∀ k < W + 2, s ((2 * r + 2) * W + 2 + k) = false) ∧
      s ((2 * r + 3) * W + 4) = false ∧ s ((2 * r + 3) * W + 5) = false ∧
      s ((2 * r + 3) * W + 6) = false ∧ s ((2 * r + 3) * W + 7) = false) :
    let acc := (2 * r + 1) * W
    let carryOff := (2 * r + 2) * W + 2
    let tmp := (2 * r + 3) * W + 4
    let oneBit := (2 * r + 3) * W + 5
    let ov := (2 * r + 3) * W + 6
    let tmpCmp := (2 * r + 3) * W + 7
    let s' := evalRGs (matVecRowAcc (List.range F) p r W srcOff i M acc carryOff tmp oneBit ov tmpCmp) s
    bitsNat s' acc (W + 1) =
      (∑ j ∈ Finset.range r, (M[i * r + j]?.getD 0) * bitsNat s (srcOff + j * W) W) % p := by
  intro acc carryOff tmp oneBit ov tmpCmp s'
  have h21_22 : (2 * r + 2) * W = (2 * r + 1) * W + W := by ring
  have h21_23 : (2 * r + 3) * W = (2 * r + 1) * W + 2 * W := by ring
  have hrF : r ≤ F := by nlinarith only [hF, hr, hW]
  have hWF : W ≤ F := by nlinarith only [hF, hr, hW]
  have hmF : W + 2 ≤ F := by nlinarith only [hF, hr, hW]
  have h2p : 2 * p ≤ 2 ^ (W + 1) := by rw [pow_succ']; omega
  have hpow2W1 : pow2Fuel (List.range F) (W + 1) = 2 ^ (W + 1) := pow2Fuel_eq (by omega)
  have hloop_j : ∀ j' ≤ r,
      let st_j := evalRGs ((List.range j').flatMap fun j =>
        (List.range W).flatMap fun b =>
          cAddModConst (List.range F) (W + 1) p (((M[i * r + j]?.getD 0) * pow2Fuel (List.range F) b) % p)
            (pow2Fuel (List.range F) (W + 1)) (srcOff + j * W + b) acc carryOff tmp oneBit ov tmpCmp) s
      st_j tmp = false ∧ st_j oneBit = false ∧ st_j ov = false ∧ st_j tmpCmp = false ∧
      (∀ k < W + 2, st_j (carryOff + k) = false) ∧
      bitsNat st_j acc (W + 1) < p ∧
      bitsNat st_j acc (W + 1) =
        (∑ j ∈ Finset.range j', (M[i * r + j]?.getD 0) * bitsNat s (srcOff + j * W) W) % p ∧
      (∀ j0 < r, ∀ b0 < W, st_j (srcOff + j0 * W + b0) = s (srcOff + j0 * W + b0)) := by
    intro j' hj'
    induction j' with
    | zero =>
      rw [show evalRGs ((List.range 0).flatMap fun j =>
        (List.range W).flatMap fun b =>
          cAddModConst (List.range F) (W + 1) p (((M[i * r + j]?.getD 0) * pow2Fuel (List.range F) b) % p)
            (pow2Fuel (List.range F) (W + 1)) (srcOff + j * W + b) acc carryOff tmp oneBit ov tmpCmp) s = s from rfl]
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
      have hacc0 : bitsNat s acc (W + 1) = 0 := by
        unfold bitsNat; exact Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_range] at hk
          have hz : s (acc + k) = false := hanc.1 k hk
          simp [hz]
      exact ⟨hanc.2.2.1, hanc.2.2.2.1, hanc.2.2.2.2.1, hanc.2.2.2.2.2, hanc.2.1, hacc0 ▸ hp, hacc0,
        fun _ _ _ _ => trivial⟩
    | succ j' ih =>
      obtain ⟨ih_t, ih_o, ih_ov, ih_tc, ih_car, ih_acc_lt, ih_acc_eq, ih_src⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        evalRGs_append]
      set st0 := evalRGs ((List.range j').flatMap fun j =>
        (List.range W).flatMap fun b =>
          cAddModConst (List.range F) (W + 1) p (((M[i * r + j]?.getD 0) * pow2Fuel (List.range F) b) % p)
            (pow2Fuel (List.range F) (W + 1)) (srcOff + j * W + b) acc carryOff tmp oneBit ov tmpCmp) s
      have hj'_lt : j' < r := by omega
      have hloop_b : ∀ b' ≤ W,
          let st_b := evalRGs ((List.range b').flatMap fun b =>
            cAddModConst (List.range F) (W + 1) p (((M[i * r + j']?.getD 0) * pow2Fuel (List.range F) b) % p)
              (pow2Fuel (List.range F) (W + 1)) (srcOff + j' * W + b) acc carryOff tmp oneBit ov tmpCmp) st0
          st_b tmp = false ∧ st_b oneBit = false ∧ st_b ov = false ∧ st_b tmpCmp = false ∧
          (∀ k < W + 2, st_b (carryOff + k) = false) ∧
          bitsNat st_b acc (W + 1) < p ∧
          bitsNat st_b acc (W + 1) =
            ((∑ j ∈ Finset.range j', (M[i * r + j]?.getD 0) * bitsNat s (srcOff + j * W) W) +
              (M[i * r + j']?.getD 0) * bitsNat s (srcOff + j' * W) b') % p ∧
          (∀ j0 < r, ∀ b0 < W, st_b (srcOff + j0 * W + b0) = s (srcOff + j0 * W + b0)) := by
        intro b' hb'
        induction b' with
        | zero =>
          rw [show evalRGs ((List.range 0).flatMap fun b =>
            cAddModConst (List.range F) (W + 1) p (((M[i * r + j']?.getD 0) * pow2Fuel (List.range F) b) % p)
              (pow2Fuel (List.range F) (W + 1)) (srcOff + j' * W + b) acc carryOff tmp oneBit ov tmpCmp) st0 = st0 from rfl]
          simp only [bitsNat, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
          exact ⟨ih_t, ih_o, ih_ov, ih_tc, ih_car, ih_acc_lt, ih_acc_eq, ih_src⟩
        | succ b' ihb =>
          obtain ⟨bt, bo, bov, btc, bcar, bacc_lt, bacc_eq, bsrc⟩ := ihb (by omega)
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            evalRGs_append]
          set stb := evalRGs ((List.range b').flatMap fun b =>
            cAddModConst (List.range F) (W + 1) p (((M[i * r + j']?.getD 0) * pow2Fuel (List.range F) b) % p)
              (pow2Fuel (List.range F) (W + 1)) (srcOff + j' * W + b) acc carryOff tmp oneBit ov tmpCmp) st0
          have hb'_lt : b' < W := by omega
          have hd_lay := cAddModDisjoint_layout hW hj'_lt hb'_lt hsrc
          have hpowb : pow2Fuel (List.range F) b' = 2 ^ b' := pow2Fuel_eq (by omega)
          set entry := M[i * r + j']?.getD 0
          set K := (entry * pow2Fuel (List.range F) b') % p
          have hK_lt : K < p := Nat.mod_lt _ hp
          have hstep := cAddModConst_spec hd_lay hmF hp h2p hK_lt stb bacc_lt bt bo bov btc bcar
          rw [hpow2W1]
          refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, ?_, ?_, ?_⟩
          · rw [hstep.2.2.2.2.2.1]; split_ifs <;> [exact Nat.mod_lt _ hp; exact bacc_lt]
          · rw [hstep.2.2.2.2.2.1, bsrc j' hj'_lt b' hb'_lt, bacc_eq]
            have hbit_rew : bitsNat s (srcOff + j' * W) (b' + 1) =
                bitsNat s (srcOff + j' * W) b' + (if s (srcOff + j' * W + b') then 2 ^ b' else 0) :=
              Finset.sum_range_succ _ _
            rw [hbit_rew]
            by_cases hsbit : s (srcOff + j' * W + b') = true
            · rw [if_pos hsbit, if_pos hsbit]
              dsimp only [K]; rw [hpowb]
              have hexp : ∑ j ∈ Finset.range j', M[i * r + j]?.getD 0 * bitsNat s (srcOff + j * W) W +
                  entry * (bitsNat s (srcOff + j' * W) b' + 2 ^ b') =
                  (∑ j ∈ Finset.range j', M[i * r + j]?.getD 0 * bitsNat s (srcOff + j * W) W +
                  entry * bitsNat s (srcOff + j' * W) b') + entry * 2 ^ b' := by ring
              rw [hexp]
              simp only [Nat.add_mod, Nat.mod_mod]
            · have hsf : s (srcOff + j' * W + b') = false := Bool.eq_false_iff.mpr hsbit
              rw [if_neg hsbit, hsf]; simp
          · intro j0 hj0 b0 hb0
            have hj0b0 : j0 * W + b0 < r * W := by
              calc j0 * W + b0 < j0 * W + W := by omega
                _ = (j0 + 1) * W := by ring
                _ ≤ r * W := Nat.mul_le_mul_right W hj0
            have hw_lt : srcOff + j0 * W + b0 < acc := by omega
            rw [hstep.2.2.2.2.2.2 _ (fun k hk => by omega) (fun k hk => by omega)
              (by omega) (by omega) (by omega) (by omega), bsrc j0 hj0 b0 hb0]
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hloop_b W le_rfl
      rw [Finset.sum_range_succ]
      exact ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
  obtain ⟨_, _, _, _, _, _, hres, _⟩ := hloop_j r le_rfl
  simpa [s', matVecRowAcc, rangeFuel_eq hrF, rangeFuel_eq hWF] using hres

lemma matVecXorMod_spec {F p r W srcOff dstOff : ℕ} {M : List ℕ}
    (hF : (2 * r + 3) * W + 8 ≤ F) (hr : 1 ≤ r) (hW : 1 ≤ W)
    (hp : 0 < p) (hpW : p < 2 ^ W)
    (hsrc : srcOff + r * W ≤ (2 * r + 1) * W) (hdst : dstOff + r * W ≤ (2 * r + 1) * W)
    (hsd : srcOff + r * W ≤ dstOff ∨ dstOff + r * W ≤ srcOff)
    (s : ℕ → Bool)
    (hanc : (∀ k < W + 1, s ((2 * r + 1) * W + k) = false) ∧
      (∀ k < W + 2, s ((2 * r + 2) * W + 2 + k) = false) ∧
      s ((2 * r + 3) * W + 4) = false ∧ s ((2 * r + 3) * W + 5) = false ∧
      s ((2 * r + 3) * W + 6) = false ∧ s ((2 * r + 3) * W + 7) = false) :
    let acc := (2 * r + 1) * W
    let carryOff := (2 * r + 2) * W + 2
    let tmp := (2 * r + 3) * W + 4
    let oneBit := (2 * r + 3) * W + 5
    let ov := (2 * r + 3) * W + 6
    let tmpCmp := (2 * r + 3) * W + 7
    let s' := evalRGs (matVecXorMod (List.range F) p r W srcOff dstOff M acc carryOff tmp oneBit ov tmpCmp) s
    (∀ i < r, ∀ b < W, s' (dstOff + i * W + b) =
      xor (Nat.testBit ((∑ j ∈ Finset.range r, (M[i * r + j]?.getD 0) * bitsNat s (srcOff + j * W) W) % p) b)
        (s (dstOff + i * W + b))) ∧
    (∀ w, (∀ i < r, ∀ b < W, w ≠ dstOff + i * W + b) → s' w = s w) := by
  intro acc carryOff tmp oneBit ov tmpCmp s'
  have h21_22 : (2 * r + 2) * W = (2 * r + 1) * W + W := by ring
  have h21_23 : (2 * r + 3) * W = (2 * r + 1) * W + 2 * W := by ring
  have hrF : r ≤ F := by nlinarith only [hF, hr, hW]
  have hWF : W ≤ F := by nlinarith only [hF, hr, hW]
  have hrow_spec : ∀ i < r, ∀ st : ℕ → Bool,
      ((∀ k < W + 1, st (acc + k) = false) ∧
       (∀ k < W + 2, st (carryOff + k) = false) ∧
       st tmp = false ∧ st oneBit = false ∧ st ov = false ∧ st tmpCmp = false) →
      (evalRGs (matVecRow (List.range F) p r W srcOff dstOff i M acc carryOff tmp oneBit ov tmpCmp) st) =
        fun w => if dstOff + i * W ≤ w ∧ w < dstOff + i * W + W then
          xor (Nat.testBit ((∑ j ∈ Finset.range r, (M[i * r + j]?.getD 0) * bitsNat st (srcOff + j * W) W) % p) (w - (dstOff + i * W)))
            (st w) else st w := by
    intro i hi st hst_anc
    dsimp only [matVecRow]
    have hdisj : ∀ b < W, ∀ b' < W, acc + b ≠ dstOff + i * W + b' := by
      intro b hb b' hb'
      have : i * W + b' < r * W := by
        calc i * W + b' < i * W + W := by omega
          _ = (i + 1) * W := by ring
          _ ≤ r * W := Nat.mul_le_mul_right W hi
      omega
    have hnt : ∀ g ∈ matVecRowAcc (List.range F) p r W srcOff i M acc carryOff tmp oneBit ov tmpCmp,
        ∀ b < W, ¬ touchesRG (dstOff + i * W + b) g := fun g hg b hb => by
      have hib : i * W + b < r * W := by
        calc i * W + b < i * W + W := by omega
          _ = (i + 1) * W := by ring
          _ ≤ r * W := Nat.mul_le_mul_right W hi
      apply matVecRowAcc_not_touches_lt (dstOff + i * W + b) (by omega) (fun j hj b0 hb0 => ?_) g hg
      have hjb0 : j * W + b0 < r * W := by
        calc j * W + b0 < j * W + W := by omega
          _ = (j + 1) * W := by ring
          _ ≤ r * W := Nat.mul_le_mul_right W hj
      rcases hsd with hsd1 | hsd2 <;> omega
    rw [evalRGs_conjCopy_spec hWF hdisj _ hnt st]
    have hacc_val := matVecRowAcc_spec (i := i) (M := M) hF hr hW hp hpW hsrc st hst_anc
    ext w
    by_cases hw : dstOff + i * W ≤ w ∧ w < dstOff + i * W + W
    · rw [if_pos hw, if_pos hw]
      have hsub_lt : w - (dstOff + i * W) < W + 1 := by omega
      have hbit := testBit_bitsNat (evalRGs (matVecRowAcc (List.range F) p r W srcOff i M acc carryOff tmp oneBit ov tmpCmp) st)
        acc (W + 1) (w - (dstOff + i * W)) hsub_lt
      dsimp only [acc, carryOff, tmp, oneBit, ov, tmpCmp] at hacc_val hbit ⊢
      rw [← hacc_val, ← hbit]
    · rw [if_neg hw, if_neg hw]
  have hloop : ∀ k ≤ r,
      let st_k := evalRGs ((List.range k).flatMap fun i =>
        matVecRow (List.range F) p r W srcOff dstOff i M acc carryOff tmp oneBit ov tmpCmp) s
      (∀ i < k, ∀ b < W, st_k (dstOff + i * W + b) =
        xor (Nat.testBit ((∑ j ∈ Finset.range r, (M[i * r + j]?.getD 0) * bitsNat s (srcOff + j * W) W) % p) b)
          (s (dstOff + i * W + b))) ∧
      (∀ i, k ≤ i → i < r → ∀ b < W, st_k (dstOff + i * W + b) = s (dstOff + i * W + b)) ∧
      (∀ w, (∀ i < r, ∀ b < W, w ≠ dstOff + i * W + b) → st_k w = s w) := by
    intro k hk
    induction k with
    | zero =>
      rw [show evalRGs ((List.range 0).flatMap fun i =>
        matVecRow (List.range F) p r W srcOff dstOff i M acc carryOff tmp oneBit ov tmpCmp) s = s from rfl]
      exact ⟨fun i hi => by omega, fun i _ _ b _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨ih_lt, ih_ge, ih_out⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        evalRGs_append]
      set stk := evalRGs ((List.range k).flatMap fun i =>
        matVecRow (List.range F) p r W srcOff dstOff i M acc carryOff tmp oneBit ov tmpCmp) s
      have hstk_anc : (∀ b < W + 1, stk (acc + b) = false) ∧
          (∀ b < W + 2, stk (carryOff + b) = false) ∧
          stk tmp = false ∧ stk oneBit = false ∧ stk ov = false ∧ stk tmpCmp = false := by
        have hout : ∀ w, (2 * r + 1) * W ≤ w → stk w = s w := fun w hw =>
          ih_out w fun i hi b hb => by
            have hib : i * W + b < r * W := by
              calc i * W + b < i * W + W := by omega
                _ = (i + 1) * W := by ring
                _ ≤ r * W := Nat.mul_le_mul_right W hi
            omega
        exact ⟨fun b hb => by rw [hout _ (by omega), hanc.1 b hb],
          fun b hb => by rw [hout _ (by omega), hanc.2.1 b hb],
          by rw [hout _ (by omega), hanc.2.2.1],
          by rw [hout _ (by omega), hanc.2.2.2.1],
          by rw [hout _ (by omega), hanc.2.2.2.2.1],
          by rw [hout _ (by omega), hanc.2.2.2.2.2]⟩
      have hrow := hrow_spec k (by omega) stk hstk_anc
      have hsrc_eq : ∀ j < r, bitsNat stk (srcOff + j * W) W = bitsNat s (srcOff + j * W) W := by
        intro j hj
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.mem_range] at hb
        have hnot : ∀ i < r, ∀ b0 < W, srcOff + j * W + b ≠ dstOff + i * W + b0 := fun i hi b0 hb0 => by
          have h1 : j * W + b < r * W := by
            calc j * W + b < j * W + W := by omega
              _ = (j + 1) * W := by ring
              _ ≤ r * W := Nat.mul_le_mul_right W hj
          have h2 : i * W + b0 < r * W := by
            calc i * W + b0 < i * W + W := by omega
              _ = (i + 1) * W := by ring
              _ ≤ r * W := Nat.mul_le_mul_right W hi
          rcases hsd with hsd1 | hsd2 <;> omega
        rw [ih_out _ hnot]
      rw [hrow]; dsimp only
      refine ⟨fun i hi b hb => ?_, fun i hi1 hi2 b hb => ?_, fun w hw => ?_⟩
      · by_cases hik : i = k
        · subst hik
          have hin : dstOff + i * W ≤ dstOff + i * W + b ∧ dstOff + i * W + b < dstOff + i * W + W := by omega
          rw [if_pos hin, show dstOff + i * W + b - (dstOff + i * W) = b by omega, ih_ge i le_rfl (by omega) b hb]
          congr 2; congr 1; refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj; rw [hsrc_eq j hj]
        · have hnot : ¬ (dstOff + k * W ≤ dstOff + i * W + b ∧ dstOff + i * W + b < dstOff + k * W + W) := by
            rintro ⟨h1, h2⟩
            have : i < k := by omega
            have hmul : (i + 1) * W ≤ k * W := Nat.mul_le_mul_right W this
            nlinarith only [h1, h2, hmul, hb]
          rw [if_neg hnot]; exact ih_lt i (by omega) b hb
      · have hnot : ¬ (dstOff + k * W ≤ dstOff + i * W + b ∧ dstOff + i * W + b < dstOff + k * W + W) := by
          rintro ⟨h1, h2⟩
          have : k < i := by omega
          have hmul : (k + 1) * W ≤ i * W := Nat.mul_le_mul_right W this
          nlinarith only [h1, h2, hmul, hb]
        rw [if_neg hnot]; exact ih_ge i (by omega) hi2 b hb
      · have hnot : ¬ (dstOff + k * W ≤ w ∧ w < dstOff + k * W + W) := fun ⟨h1, h2⟩ =>
          hw k (by omega) (w - (dstOff + k * W)) (by omega) (by omega)
        rw [if_neg hnot]; exact ih_out w hw
  obtain ⟨h1, _, h2⟩ := hloop r le_rfl
  simpa [s', matVecXorMod, rangeFuel_eq hrF] using And.intro h1 h2

lemma swapPair_spec {a b : ℕ} (hab : a ≠ b) (s : ℕ → Bool) :
    evalRGs [(1, a, b, 0), (1, b, a, 0), (1, a, b, 0)] s =
      fun w => if w = a then s b else if w = b then s a else s w := by
  ext w
  simp only [evalRGs, List.foldl_cons, List.foldl_nil,
    evalRG1_cnot a b hab, evalRG1_cnot b a hab.symm]
  by_cases hwa : w = a
  · subst hwa; simp [hab]; cases s w <;> cases s b <;> rfl
  · by_cases hwb : w = b
    · subst hwb
      have hwa' : a ≠ w := fun h => hwa h.symm
      simp [hwa, hwa']
    · simp [hwa, hwb]

lemma swapRegs_valid {N F len off1 off2 : ℕ} (h1 : off1 + len ≤ N) (h2 : off2 + len ≤ N)
    (h12 : off1 + len ≤ off2 ∨ off2 + len ≤ off1) :
    ∀ g ∈ swapRegs (List.range F) len off1 off2, validRG N g := by
  intro g hg
  simp only [swapRegs, rangeFuel, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ⟨k, ⟨_, hk⟩, rfl | rfl | rfl⟩
  · exact validRG_cnot (by omega) (by omega) (by rcases h12 with h | h <;> omega)
  · exact validRG_cnot (by omega) (by omega) (by rcases h12 with h | h <;> omega)
  · exact validRG_cnot (by omega) (by omega) (by rcases h12 with h | h <;> omega)

lemma swapRegs_spec {F len off1 off2 : ℕ} (hlenF : len ≤ F)
    (h12 : off1 + len ≤ off2 ∨ off2 + len ≤ off1) (s : ℕ → Bool) :
    evalRGs (swapRegs (List.range F) len off1 off2) s =
      fun w => if off1 ≤ w ∧ w < off1 + len then s (off2 + (w - off1))
               else if off2 ≤ w ∧ w < off2 + len then s (off1 + (w - off2))
               else s w := by
  rw [swapRegs, rangeFuel_eq hlenF]
  have hgen : ∀ k ≤ len,
      evalRGs ((List.range k).flatMap fun j =>
        [(1, off1 + j, off2 + j, 0), (1, off2 + j, off1 + j, 0), (1, off1 + j, off2 + j, 0)]) s =
        fun w => if off1 ≤ w ∧ w < off1 + k then s (off2 + (w - off1))
                 else if off2 ≤ w ∧ w < off2 + k then s (off1 + (w - off2))
                 else s w := by
    intro k hk
    induction k with
    | zero =>
      ext w
      have hnil : evalRGs ((List.range 0).flatMap fun j =>
        [(1, off1 + j, off2 + j, 0), (1, off2 + j, off1 + j, 0), (1, off1 + j, off2 + j, 0)]) s = s := rfl
      rw [hnil, if_neg (by omega), if_neg (by omega)]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        evalRGs_append, ih (by omega), swapPair_spec (by rcases h12 with h | h <;> omega)]
      ext w
      have hnot1 : ¬ (off1 ≤ off1 + k ∧ off1 + k < off1 + k) := by omega
      have hnot2 : ¬ (off2 ≤ off1 + k ∧ off1 + k < off2 + k) := by rcases h12 with h | h <;> omega
      have hnot3 : ¬ (off1 ≤ off2 + k ∧ off2 + k < off1 + k) := by rcases h12 with h | h <;> omega
      have hnot4 : ¬ (off2 ≤ off2 + k ∧ off2 + k < off2 + k) := by omega
      by_cases hw1 : w = off1 + k
      · subst hw1
        have hw_in1 : off1 ≤ off1 + k ∧ off1 + k < off1 + (k + 1) := by omega
        rw [if_pos rfl, if_neg hnot3, if_neg hnot4, if_pos hw_in1]; congr 1; omega
      · by_cases hw2 : w = off2 + k
        · subst hw2
          have hw_in1' : ¬ (off1 ≤ off2 + k ∧ off2 + k < off1 + (k + 1)) := by rcases h12 with h | h <;> omega
          have hw_in2 : off2 ≤ off2 + k ∧ off2 + k < off2 + (k + 1) := by omega
          rw [if_neg hw1, if_pos rfl, if_neg hnot1, if_neg hnot2, if_neg hw_in1', if_pos hw_in2]; congr 1; omega
        · by_cases hlt1 : off1 ≤ w ∧ w < off1 + k
          · have hlt1' : off1 ≤ w ∧ w < off1 + (k + 1) := by omega
            rw [if_neg hw1, if_neg hw2, if_pos hlt1, if_pos hlt1']
          · by_cases hlt2 : off2 ≤ w ∧ w < off2 + k
            · have hlt1' : ¬ (off1 ≤ w ∧ w < off1 + (k + 1)) := by omega
              have hlt2' : off2 ≤ w ∧ w < off2 + (k + 1) := by omega
              rw [if_neg hw1, if_neg hw2, if_neg hlt1, if_pos hlt2, if_neg hlt1', if_pos hlt2']
            · have hlt1' : ¬ (off1 ≤ w ∧ w < off1 + (k + 1)) := by omega
              have hlt2' : ¬ (off2 ≤ w ∧ w < off2 + (k + 1)) := by omega
              rw [if_neg hw1, if_neg hw2, if_neg hlt1, if_neg hlt2, if_neg hlt1', if_neg hlt2']
  exact hgen len le_rfl


lemma list_flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ a, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [Nat.add_mul, one_mul]; have := hf a; omega

lemma rangeFuel_length_le (F n : ℕ) : (rangeFuel (List.range F) n).length ≤ n := by
  by_cases hn : n ≤ F
  · rw [rangeFuel_eq hn, List.length_range]
  · calc (rangeFuel (List.range F) n).length ≤ (List.range F).length := List.length_filter_le _ _
      _ = F := List.length_range
      _ ≤ n := by omega

lemma cAddStepFwd_length_le (fuel : List ℕ) (ctrl reg K carryOff tmp k : ℕ) :
    (cAddStepFwd fuel ctrl reg K carryOff tmp k).length ≤ 13 := by
  dsimp only [cAddStepFwd]
  split_ifs <;> simp [computeOrBit]


lemma implements_of_permMat {N : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (G : Qubits N → Qubits N) (Φ : X → Y) (cin : X → Qubits N) (cout : Y → Qubits N)
    (hmap : ∀ x, G (cin x) = cout (Φ x)) {ε : ℝ} (hε : 0 ≤ ε) :
    Implements (permMat G) cin cout (permMat Φ) ε := by
  intro ψ
  have heq : act (permMat G) (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat Φ).mulVec (WithLp.ofLp ψ))) := by
    ext q
    simp only [act, embedVec, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    have hL : (∑ z : Qubits N, (if q = G z then (1 : ℂ) else 0) *
        ∑ x : X, if cin x = z then ψ x else 0) = ∑ x : X, if q = cout (Φ x) then ψ x else 0 := by
      simp_rw [Finset.mul_sum, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hswap : (∑ z : Qubits N, if q = G z then (if cin x = z then ψ x else 0) else 0) =
          ∑ z : Qubits N, if cin x = z then (if q = G z then ψ x else 0) else 0 :=
        Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
      rw [hswap, Finset.sum_eq_single (cin x) (fun z _ hz => if_neg (Ne.symm hz))
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, hmap x]
    have hR : (∑ y : Y, if cout y = q then ∑ x : X, (if y = Φ x then (1 : ℂ) else 0) * ψ x else 0) =
        ∑ x : X, if q = cout (Φ x) then ψ x else 0 := by
      have hmv : ∀ y : Y, (if cout y = q then ∑ x : X, (if y = Φ x then (1 : ℂ) else 0) * ψ x else 0) =
          ∑ x : X, if y = Φ x then (if cout y = q then ψ x else 0) else 0 := fun y => by
        by_cases hq : cout y = q <;> simp [hq]
      simp_rw [hmv]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (Φ x) (fun y _ hy => if_neg hy)
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      by_cases hq : cout (Φ x) = q
      · rw [if_pos hq, if_pos hq.symm]
      · have hq' : q ≠ cout (Φ x) := fun h => hq h.symm
        rw [if_neg hq, if_neg hq']
    exact hL.trans hR.symm
  rw [heq, sub_self, norm_zero]
  exact mul_nonneg hε (norm_nonneg ψ)




def permLin2RGs (fuel : List ℕ) (p n W : ℕ) (L_raw T_raw : List ℕ) : List RG :=
  matVecXorMod fuel p n W 0 (n * W) L_raw ((2 * n + 1) * W) ((2 * n + 2) * W + 2) ((2 * n + 3) * W + 4)
    ((2 * n + 3) * W + 5) ((2 * n + 3) * W + 6) ((2 * n + 3) * W + 7) ++
  matVecXorMod fuel p n W (n * W) 0 T_raw ((2 * n + 1) * W) ((2 * n + 2) * W + 2) ((2 * n + 3) * W + 4)
    ((2 * n + 3) * W + 5) ((2 * n + 3) * W + 6) ((2 * n + 3) * W + 7) ++
  swapRegs fuel (n * W) 0 (n * W)

def F0CoeffsRaw (fuel : List ℕ) (r : ℕ) (bins : List ℕ) : List ℕ :=
  (rangeFuel fuel r).map fun l => bins[3 + r + l]?.getD 0

def F1CoeffsRaw (fuel : List ℕ) (r : ℕ) (bins : List ℕ) : List ℕ :=
  (rangeFuel fuel r).map fun l => bins[3 + 2 * r + l]?.getD 0

@[fun_prop] lemma poly_F0CoeffsRaw_comp {α : Type} [Automatic.Coding α]
    {fuel bins : α → List ℕ} {r : α → ℕ}
    (hfuel : Automatic.Poly fuel) (hr : Automatic.Poly r) (hbins : Automatic.Poly bins) :
    Automatic.Poly (fun x => F0CoeffsRaw (fuel x) (r x) (bins x)) := by
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hbins1 := hbins.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hl : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  exact poly_map_comp
    (poly_getD_comp 0 hbins1 (poly_add_comp (poly_add_comp (Automatic.Poly.const 3) hr1) hl))
    (poly_rangeFuel_comp hfuel hr)

@[fun_prop] lemma poly_F1CoeffsRaw_comp {α : Type} [Automatic.Coding α]
    {fuel bins : α → List ℕ} {r : α → ℕ}
    (hfuel : Automatic.Poly fuel) (hr : Automatic.Poly r) (hbins : Automatic.Poly bins) :
    Automatic.Poly (fun x => F1CoeffsRaw (fuel x) (r x) (bins x)) := by
  have hr1 := hr.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hbins1 := hbins.comp (Automatic.Poly.fst : Automatic.Poly (fun q : α × ℕ => q.1))
  have hl : Automatic.Poly (fun q : α × ℕ => q.2) := Automatic.Poly.snd
  exact poly_map_comp
    (poly_getD_comp 0 hbins1 (poly_add_comp (poly_add_comp (Automatic.Poly.const 3)
      (poly_mul_comp (Automatic.Poly.const 2) hr1)) hl))
    (poly_rangeFuel_comp hfuel hr)

@[fun_prop] lemma poly_permLin2RGs_comp {α : Type} [Automatic.Coding α]
    {fuel L_raw T_raw : α → List ℕ} {p n W : α → ℕ}
    (hfuel : Automatic.Poly fuel) (hp : Automatic.Poly p) (hn : Automatic.Poly n) (hW : Automatic.Poly W)
    (hL : Automatic.Poly L_raw) (hT : Automatic.Poly T_raw) :
    Automatic.Poly (fun x => permLin2RGs (fuel x) (p x) (n x) (W x) (L_raw x) (T_raw x)) := by
  have h2n := poly_mul_comp (Automatic.Poly.const 2) hn
  have hnW := poly_mul_comp hn hW
  have hacc := poly_mul_comp (poly_add_comp h2n (Automatic.Poly.const 1)) hW
  have hcar := poly_add_comp (poly_mul_comp (poly_add_comp h2n (Automatic.Poly.const 2)) hW)
    (Automatic.Poly.const 2)
  have h2n3W := poly_mul_comp (poly_add_comp h2n (Automatic.Poly.const 3)) hW
  have htmp := poly_add_comp h2n3W (Automatic.Poly.const 4)
  have hone := poly_add_comp h2n3W (Automatic.Poly.const 5)
  have hov := poly_add_comp h2n3W (Automatic.Poly.const 6)
  have htc := poly_add_comp h2n3W (Automatic.Poly.const 7)
  have hs1 := poly_matVecXorMod_comp hfuel hp hn hW (Automatic.Poly.const 0) hnW hL hacc hcar htmp hone hov htc
  have hs2 := poly_matVecXorMod_comp hfuel hp hn hW hnW (Automatic.Poly.const 0) hT hacc hcar htmp hone hov htc
  have hsw := poly_swapRegs_comp hfuel hnW (Automatic.Poly.const 0) hnW
  exact poly_append_comp (poly_append_comp hs1 hs2) hsw

def permLin2Str (xs : Str) : Str :=
  let fuel := fuelBigIdx xs
  let bins := parseAllBins xs
  let p := bins[0]?.getD 0
  let r := bins[1]?.getD 0
  let n := 2 * r
  let W := labWRaw xs
  let fcs := fCoeffsRaw fuel r bins
  let F0s := F0CoeffsRaw fuel r bins
  let F1s := F1CoeffsRaw fuel r bins
  let G_raw := G2Raw fuel p r fcs F0s F1s
  let L_raw := gaussJordanInv fuel p n G_raw
  let rgs := permLin2RGs fuel p n W L_raw G_raw
  let raw := rgs.flatMap compileRG1ToRaw
  encNatFuel fuel (permLinN n W) ++ encRawLayerFuel fuel raw

@[fun_prop] lemma poly_permLin2Str : Automatic.Poly permLin2Str := by
  have hfuel : Automatic.Poly fuelBigIdx := poly_fuelBigIdx
  have hbins : Automatic.Poly parseAllBins := poly_parseAllBins
  have hp : Automatic.Poly (fun xs => (parseAllBins xs)[0]?.getD 0) :=
    poly_getD_comp 0 hbins (Automatic.Poly.const 0)
  have hr : Automatic.Poly (fun xs => (parseAllBins xs)[1]?.getD 0) :=
    poly_getD_comp 0 hbins (Automatic.Poly.const 1)
  have hn : Automatic.Poly (fun xs => 2 * (parseAllBins xs)[1]?.getD 0) :=
    poly_mul_comp (Automatic.Poly.const 2) hr
  have hW : Automatic.Poly labWRaw := poly_labWRaw
  have hfcs := poly_fCoeffsRaw_comp hfuel hr hbins
  have hF0s := poly_F0CoeffsRaw_comp hfuel hr hbins
  have hF1s := poly_F1CoeffsRaw_comp hfuel hr hbins
  have hG := poly_G2Raw_comp hfuel hp hr hfcs hF0s hF1s
  have hL := poly_gaussJordanInv_comp hfuel hp hn hG
  have hrgs := poly_permLin2RGs_comp hfuel hp hn hW hL hG
  have hraw := poly_flatMap_comp
    (poly_compileRG1ToRaw.comp (Automatic.Poly.snd : Automatic.Poly (fun q : Str × RG => q.2))) hrgs
  have hN : Automatic.Poly (fun xs => permLinN (2 * (parseAllBins xs)[1]?.getD 0) (labWRaw xs)) := by
    unfold permLinN
    exact poly_add_comp (poly_mul_comp (poly_add_comp (poly_mul_comp (Automatic.Poly.const 2) hn)
      (Automatic.Poly.const 3)) hW) (Automatic.Poly.const 8)
  exact poly_append_comp (poly_encNatFuel_comp hfuel hN) (poly_encRawLayerFuel_comp hfuel hraw)

lemma permLin2RGs_valid (D : FieldData) (F : ℕ) (L_raw T_raw : List ℕ) :
    ∀ g ∈ permLin2RGs (List.range F) D.p (2 * D.r) D.labW L_raw T_raw,
      validRG (permLinN (2 * D.r) D.labW) g := by
  set n := 2 * D.r
  have hW := labW_pos D
  have hN1 : ∀ srcOff, srcOff + n * D.labW ≤ (2 * n + 1) * D.labW →
      ∀ dstOff, dstOff + n * D.labW ≤ (2 * n + 1) * D.labW →
      ∀ i, i < n →
        ∀ g ∈ matVecRow (List.range F) D.p n D.labW srcOff dstOff i
          (if srcOff = 0 then L_raw else T_raw) ((2 * n + 1) * D.labW) ((2 * n + 2) * D.labW + 2)
          ((2 * n + 3) * D.labW + 4) ((2 * n + 3) * D.labW + 5) ((2 * n + 3) * D.labW + 6)
          ((2 * n + 3) * D.labW + 7),
          validRG (permLinN n D.labW) g := by
    intro srcOff hsrc dstOff hdst i hi g hg
    dsimp only [matVecRow] at hg
    rw [List.mem_append] at hg
    have hacc_valid : ∀ g' ∈ matVecRowAcc (List.range F) D.p n D.labW srcOff i
          (if srcOff = 0 then L_raw else T_raw) ((2 * n + 1) * D.labW) ((2 * n + 2) * D.labW + 2)
          ((2 * n + 3) * D.labW + 4) ((2 * n + 3) * D.labW + 5) ((2 * n + 3) * D.labW + 6)
          ((2 * n + 3) * D.labW + 7),
        validRG (permLinN n D.labW) g' :=
      matVecRowAcc_valid hW hsrc
    rcases hg with hg | hg
    · rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hacc_valid g hg
      · simp only [copyRGs, rangeFuel, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hg
        rcases hg with ⟨b, ⟨_, hb'⟩, rfl⟩
        have hdst_lt : dstOff + i * D.labW + b < permLinN n D.labW := by
          simp [permLinN]; nlinarith
        have hacc_lt : (2 * n + 1) * D.labW + b < permLinN n D.labW := by
          simp [permLinN]; nlinarith
        have hne : (2 * n + 1) * D.labW + b ≠ dstOff + i * D.labW + b := by
          have hiW : i * D.labW + D.labW ≤ n * D.labW := by nlinarith
          nlinarith
        exact validRG_cnot hacc_lt hdst_lt hne
    · exact hacc_valid g (List.mem_reverse.mp hg)
  intro g hg
  simp only [permLin2RGs, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · simp only [matVecXorMod, rangeFuel, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hg
    rcases hg with ⟨i, ⟨_, hi'⟩, hg⟩
    have h0 := hN1 0 (by nlinarith) (n * D.labW) (by nlinarith) i hi' g
    simpa using h0 hg
  · simp only [matVecXorMod, rangeFuel, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hg
    rcases hg with ⟨i, ⟨_, hi'⟩, hg⟩
    have hnW0 : n * D.labW ≠ 0 := by have := D.hr; nlinarith [hW]
    have h1 := hN1 (n * D.labW) (by nlinarith) 0 (by nlinarith) i hi' g
    rw [if_neg hnW0] at h1
    exact h1 hg
  · exact swapRegs_valid (by simp [permLinN]; nlinarith [D.hr, hW])
      (by simp [permLinN]; nlinarith [D.hr, hW]) (Or.inl (Nat.zero_add _).le) g hg

lemma permLin2RGs_spec (D : FieldData) {F : ℕ} (hF : permLinN (2 * D.r) D.labW ≤ F)
    {L_raw G_raw : List ℕ}
    (hL : ∀ i j : Fin (2 * D.r), ((L_raw[i.val * (2 * D.r) + j.val]?.getD 0 : ℕ) : ZMod D.p) = invG2 D i j)
    (hG : ∀ i j : Fin (2 * D.r), ((G_raw[i.val * (2 * D.r) + j.val]?.getD 0 : ℕ) : ZMod D.p) = G2 D i j)
    (v : Fin (2 * D.r) → ZMod D.p) :
    let n := 2 * D.r
    let N := permLinN n D.labW
    let x0 : ℕ → Bool := fun m =>
      if hm : m < N then padTo N (packNat n D.labW fun i => (v i).val) ⟨m, hm⟩ else false
    (fun i : Fin N =>
      evalRGs (permLin2RGs (List.range F) D.p n D.labW L_raw G_raw) x0 i.val) =
      padTo N (packNat n D.labW fun i => (L2 D v i).val) := by
  have : NeZero D.p := ⟨D.hp.ne_zero⟩
  have hW := labW_pos D
  have hplt := p_lt_two_pow_labW D
  let n := 2 * D.r
  let N := permLinN n D.labW
  let W := D.labW
  have hn0 : 0 < n := by have := D.hr; omega
  have h2n1_eq : (2 * n + 1) * W = 2 * (n * W) + W := by ring
  have h2n2_eq : (2 * n + 2) * W = (2 * n + 1) * W + W := by ring
  have h2n3_eq : (2 * n + 3) * W = (2 * n + 1) * W + 2 * W := by ring
  have h2nw_eq : 2 * n * W = n * W + n * W := by ring
  have hnW_le : n * W ≤ N := by simp [N, permLinN]; nlinarith
  have hF_acc : (2 * n + 3) * W + 8 ≤ F := hF
  have hFW : W + 1 ≤ F := by simp [N, permLinN] at hF; nlinarith
  have hFn : n ≤ F := by
    have : n ≤ n * W := Nat.le_mul_of_pos_right n hW
    omega
  have hFnW : n * W ≤ F := le_trans hnW_le hF
  let x0 : ℕ → Bool := fun m =>
    if hm : m < N then padTo N (packNat n W fun i => (v i).val) ⟨m, hm⟩ else false
  have hx0_src : ∀ j : Fin n, bitsNat x0 (0 + j.val * W) W = (v j).val := fun j => by
    apply bitsNat_eq_of_testBit _ _ _ _ (lt_trans (ZMod.val_lt _) hplt)
    intro b hb
    have hj1 : j.val + 1 ≤ n := j.isLt
    have hjW : 0 + j.val * W + b < n * W := by nlinarith
    have hm : 0 + j.val * W + b < N := lt_of_lt_of_le hjW hnW_le
    simp only [x0, dif_pos hm, padTo, dif_pos hjW, packNat]
    have hdiv : (j.val * W + b) / W = j.val := by
      rw [Nat.mul_comm j.val W, Nat.mul_add_div hW, Nat.div_eq_of_lt hb, add_zero]
    have hmod : b % W = b := Nat.mod_eq_of_lt hb
    simp [hdiv, hmod]
  have hx0_zero : ∀ w, n * W ≤ w → x0 w = false := fun w hw => by
    by_cases hm : w < N
    · simp only [x0, dif_pos hm, padTo]
      rw [dif_neg (by omega)]
    · simp [x0, hm]
  have hanc0 : (∀ k < W + 1, x0 ((2 * n + 1) * W + k) = false) ∧
      (∀ k < W + 2, x0 ((2 * n + 2) * W + 2 + k) = false) ∧
      x0 ((2 * n + 3) * W + 4) = false ∧ x0 ((2 * n + 3) * W + 5) = false ∧
      x0 ((2 * n + 3) * W + 6) = false ∧ x0 ((2 * n + 3) * W + 7) = false :=
    ⟨fun k _ => hx0_zero _ (by omega), fun k _ => hx0_zero _ (by omega),
      hx0_zero _ (by omega), hx0_zero _ (by omega), hx0_zero _ (by omega), hx0_zero _ (by omega)⟩
  let x1 := evalRGs (matVecXorMod (List.range F) D.p n W 0 (n * W) L_raw ((2 * n + 1) * W)
    ((2 * n + 2) * W + 2) ((2 * n + 3) * W + 4) ((2 * n + 3) * W + 5)
    ((2 * n + 3) * W + 6) ((2 * n + 3) * W + 7)) x0
  have hstep1 := matVecXorMod_spec hF_acc hn0 hW D.hp.pos hplt
    (srcOff := 0) (dstOff := n * W) (M := L_raw) (by omega) (by nlinarith)
    (Or.inl (by omega)) x0 hanc0
  have hx1_frame : ∀ w, (∀ i < n, ∀ b < W, w ≠ n * W + i * W + b) → x1 w = x0 w := hstep1.2
  have hx1_src : ∀ j : Fin n, ∀ b < W, x1 (0 + j.val * W + b) = x0 (0 + j.val * W + b) := fun j b hb => by
    apply hx1_frame
    intro i hi b' hb' heq
    have hjb : j.val * W + b < n * W := by
      have hj1 : j.val + 1 ≤ n := j.isLt
      nlinarith
    omega
  have hx1_outer : ∀ w, 2 * n * W ≤ w → x1 w = false := fun w hw => by
    have hnt : ∀ i < n, ∀ b < W, w ≠ n * W + i * W + b := fun i hi b hb heq => by
      have hib : i * W + b < n * W := by nlinarith
      omega
    rw [hx1_frame w hnt]
    exact hx0_zero w (by omega)
  have hx1_scratch : (∀ k < W + 1, x1 ((2 * n + 1) * W + k) = false) ∧
      (∀ k < W + 2, x1 ((2 * n + 2) * W + 2 + k) = false) ∧
      x1 ((2 * n + 3) * W + 4) = false ∧ x1 ((2 * n + 3) * W + 5) = false ∧
      x1 ((2 * n + 3) * W + 6) = false ∧ x1 ((2 * n + 3) * W + 7) = false :=
    ⟨fun k _ => hx1_outer _ (by rw [h2n1_eq, h2nw_eq]; omega),
      fun k _ => hx1_outer _ (by rw [h2n2_eq, h2n1_eq, h2nw_eq]; omega),
      hx1_outer _ (by rw [h2n3_eq, h2n1_eq, h2nw_eq]; omega),
      hx1_outer _ (by rw [h2n3_eq, h2n1_eq, h2nw_eq]; omega),
      hx1_outer _ (by rw [h2n3_eq, h2n1_eq, h2nw_eq]; omega),
      hx1_outer _ (by rw [h2n3_eq, h2n1_eq, h2nw_eq]; omega)⟩
  have hx1_dst_bits : ∀ i : Fin n, ∀ b < W, x1 (n * W + i.val * W + b) = (L2 D v i).val.testBit b := fun i b hb => by
    have h1 := hstep1.1 i.val i.isLt b hb
    have hx0_d : x0 (n * W + i.val * W + b) = false := hx0_zero _ (by omega)
    rw [hx0_d, Bool.xor_false] at h1
    have hsum_eq : (∑ j ∈ Finset.range n, (L_raw[i.val * n + j]?.getD 0) * bitsNat x0 (0 + j * W) W) % D.p =
        (L2 D v i).val := by
      rw [← ZMod.val_natCast (n := D.p)]
      congr 1
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
      simp only [L2, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul, hL i j, hx0_src j, ZMod.natCast_zmod_val]
    rw [hsum_eq] at h1
    exact h1
  let x2 := evalRGs (matVecXorMod (List.range F) D.p n W (n * W) 0 G_raw ((2 * n + 1) * W)
    ((2 * n + 2) * W + 2) ((2 * n + 3) * W + 4) ((2 * n + 3) * W + 5)
    ((2 * n + 3) * W + 6) ((2 * n + 3) * W + 7)) x1
  have hstep2 := matVecXorMod_spec hF_acc hn0 hW D.hp.pos hplt
    (srcOff := n * W) (dstOff := 0) (M := G_raw) (by nlinarith) (by omega)
    (Or.inr (by omega)) x1 hx1_scratch
  have hx2_frame : ∀ w, (∀ i < n, ∀ b < W, w ≠ 0 + i * W + b) → x2 w = x1 w := hstep2.2
  have hx2_dst : ∀ i : Fin n, ∀ b < W, x2 (n * W + i.val * W + b) = (L2 D v i).val.testBit b := fun i b hb => by
    have hnt : ∀ i0 < n, ∀ b0 < W, n * W + i.val * W + b ≠ 0 + i0 * W + b0 := fun i0 hi0 b0 hb0 heq => by
      have hib0 : i0 * W + b0 < n * W := by nlinarith
      omega
    rw [hx2_frame _ hnt]
    exact hx1_dst_bits i b hb
  have hx2_ge : ∀ w, 2 * n * W ≤ w → x2 w = false := fun w hw => by
    have hnt : ∀ i0 < n, ∀ b0 < W, w ≠ 0 + i0 * W + b0 := fun i0 hi0 b0 hb0 heq => by
      have hib0 : i0 * W + b0 < n * W := by nlinarith
      omega
    rw [hx2_frame w hnt]
    exact hx1_outer w hw
  have hx2_src_bits : ∀ i : Fin n, ∀ b < W, x2 (i.val * W + b) = false := fun i b hb => by
    have h1 := hstep2.1 i.val i.isLt b hb
    have hsum_eq : (∑ j ∈ Finset.range n, (G_raw[i.val * n + j]?.getD 0) * bitsNat x1 (n * W + j * W) W) % D.p =
        (v i).val := by
      have hbits1 : ∀ j : Fin n, bitsNat x1 (n * W + j.val * W) W = (L2 D v j).val := fun j =>
        bitsNat_eq_of_testBit x1 (n * W + j.val * W) W (L2 D v j).val (lt_trans (ZMod.val_lt _) hplt)
          (fun b' hb' => hx1_dst_bits j b' hb')
      rw [← ZMod.val_natCast (n := D.p)]
      congr 1
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
      have hmv : (∑ j : Fin n, ((G_raw[i.val * n + j.val]?.getD 0 : ℕ) : ZMod D.p) * L2 D v j) = v i := by
        have hmul : (∑ j : Fin n, ((G_raw[i.val * n + j.val]?.getD 0 : ℕ) : ZMod D.p) * L2 D v j) =
            ((G2 D).mulVec (L2 D v)) i := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ => by rw [hG i j]
        rw [hmul]
        simp only [L2, Matrix.mulVec_mulVec, G2_mul_inv, Matrix.one_mulVec]
      rw [← hmv]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul, hbits1 j, ZMod.natCast_zmod_val]
    have hx1_bit : x1 (0 + i.val * W + b) = (v i).val.testBit b := by
      rw [hx1_src i b hb]
      have h2 := testBit_bitsNat x0 (0 + i.val * W) W b hb
      rw [hx0_src i] at h2
      exact h2.symm
    rw [hsum_eq, hx1_bit, Bool.xor_self] at h1
    simpa [zero_add] using h1
  let x3 := evalRGs (swapRegs (List.range F) (n * W) 0 (n * W)) x2
  have hstep3 := swapRegs_spec hFnW (off1 := 0) (off2 := n * W) (Or.inl (Nat.zero_add _).le) x2
  have hx3_val : ∀ m, evalRGs (permLin2RGs (List.range F) D.p n W L_raw G_raw) x0 m = x3 m := fun m => by
    simp only [permLin2RGs, evalRGs_append]; rfl
  dsimp only
  funext m
  refine Eq.trans (hx3_val m.val) ?_
  change x3 m.val = _
  rw [show x3 = evalRGs (swapRegs (List.range F) (n * W) 0 (n * W)) x2 from rfl, hstep3]
  dsimp only
  by_cases hm1 : m.val < 2 * D.r * D.labW
  · have hm1' : m.val < n * W := hm1
    rw [if_pos ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
    have hdiv : m.val / W < n := Nat.div_lt_of_lt_mul (by nlinarith)
    have hmod : m.val % W < W := Nat.mod_lt _ hW
    have hidx_eq : n * W + (m.val / W) * W + m.val % W = n * W + m.val := by
      have hdm : (m.val / W) * W + m.val % W = m.val := by rw [Nat.mul_comm, Nat.div_add_mod]
      omega
    have hx2v := hx2_dst ⟨m.val / W, hdiv⟩ (m.val % W) hmod
    rw [hidx_eq] at hx2v
    simp only [padTo, dif_pos hm1, packNat]
    exact hx2v
  · have hm1' : ¬ m.val < n * W := hm1
    by_cases hm2 : m.val < 2 * n * W
    · rw [h2nw_eq] at hm2
      rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, zero_add]
      have hsub_lt : m.val - n * W < n * W := by omega
      have hdiv : (m.val - n * W) / W < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm W n]; exact hsub_lt)
      have hmod : (m.val - n * W) % W < W := Nat.mod_lt _ hW
      have hidx_eq : (m.val - n * W) / W * W + (m.val - n * W) % W = m.val - n * W := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hx2z := hx2_src_bits ⟨(m.val - n * W) / W, hdiv⟩ ((m.val - n * W) % W) hmod
      rw [hidx_eq] at hx2z
      rw [hx2z]
      simp [padTo, dif_neg hm1]
    · have hm2' : ¬ m.val < n * W + n * W := by rw [← h2nw_eq]; exact hm2
      rw [if_neg (by omega), if_neg (by omega), hx2_ge m.val (by omega)]
      simp [padTo, dif_neg hm1]

lemma matVecXorMod_length_le (F p r W srcOff dstOff : ℕ) (M : List ℕ)
    (acc carryOff tmp oneBit ov tmpCmp : ℕ) :
    (matVecXorMod (List.range F) p r W srcOff dstOff M acc carryOff tmp oneBit ov tmpCmp).length ≤
      300 * r * r * W * (W + 1) := by
  have hcFwd : ∀ ctrl reg K cof t,
      (cAddCarriesFwd (List.range F) (W + 1) ctrl reg K cof t).length ≤ 13 * (W + 1) := fun ctrl reg K cof t => by
    unfold cAddCarriesFwd
    refine (list_flatMap_length_le _ _ 13 fun _ => cAddStepFwd_length_le _ _ _ _ _ _ _).trans ?_
    have h1 := rangeFuel_length_le F ((W + 1) - 1)
    omega
  have hcBwd : ∀ ctrl reg K cof t,
      (cAddSumBwd (List.range F) (W + 1) ctrl reg K cof t).length ≤ 15 * (W + 1) := fun ctrl reg K cof t => by
    unfold cAddSumBwd
    refine (list_flatMap_length_le _ _ 15 fun step => ?_).trans ?_
    · rw [List.length_append, List.length_append]
      have hs : (cAddStepFwd (List.range F) ctrl reg K cof t (W + 1 - 1 - step)).length ≤ 13 :=
        cAddStepFwd_length_le _ _ _ _ _ _ _
      have hrev : ((cAddStepFwd (List.range F) ctrl reg K cof t (W + 1 - 1 - step)).reverse).length ≤ 13 := by
        rw [List.length_reverse]; exact hs
      have h1 : (if (W + 1 - 1 - step < W + 1 - 1) then
          (cAddStepFwd (List.range F) ctrl reg K cof t (W + 1 - 1 - step)).reverse else []).length ≤ 13 := by
        split_ifs
        · rw [List.length_reverse]; exact cAddStepFwd_length_le _ _ _ _ _ _ _
        · simp
      have h2 : (if bitAt (List.range F) K (W + 1 - 1 - step) = true then
          [(1, ctrl, reg + (W + 1 - 1 - step), 0)] else []).length ≤ 1 := by
        split_ifs <;> simp
      have h3 : (if 0 < W + 1 - 1 - step then
          [(1, cof + (W + 1 - 1 - step), reg + (W + 1 - 1 - step), 0)] else []).length ≤ 1 := by
        split_ifs <;> simp
      omega
    · exact (Nat.mul_le_mul_right 15 (rangeFuel_length_le F (W + 1))).trans_eq (by ring)
  have hcAdd : ∀ ctrl reg K cof t,
      (cAddConst (List.range F) (W + 1) ctrl reg K cof t).length ≤ 28 * (W + 1) := fun ctrl reg K cof t => by
    unfold cAddConst
    rw [List.length_append]
    have hf := hcFwd ctrl reg K cof t
    have hb := hcBwd ctrl reg K cof t
    omega
  have hcopy : ∀ s d l, (copyRGs (List.range F) s d l).length ≤ l := fun s d l => by
    unfold copyRGs
    rw [List.length_map]
    exact rangeFuel_length_le F l
  have hcmp : ∀ ob reg C cof t out,
      (cmpGeConst (List.range F) (W + 1) ob reg C cof t out).length ≤ 26 * (W + 1) + 4 := fun ob reg C cof t out => by
    unfold cmpGeConst cmpGeFwd
    split_ifs
    · simp
    · simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
      have hfl : (cAddCarriesFwd (List.range F) (W + 1 + 1) ob reg
          (pow2Fuel (List.range F) (W + 1) - C) cof t).length ≤ 13 * (W + 1) := by
        unfold cAddCarriesFwd
        refine (list_flatMap_length_le _ _ 13 fun _ => cAddStepFwd_length_le _ _ _ _ _ _ _).trans ?_
        have h1 := rangeFuel_length_le F ((W + 1 + 1) - 1)
        omega
      have hcp := hcopy (cof + (W + 1)) out 1
      omega
  have hcMod : ∀ K pow2m ctrl,
      (cAddModConst (List.range F) (W + 1) p K pow2m ctrl acc carryOff tmp oneBit ov tmpCmp).length ≤
        149 * (W + 1) := fun K pow2m ctrl => by
    unfold cAddModConst
    split_ifs
    · simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have ha1 := hcAdd ctrl acc K carryOff tmp
      have ha2 := hcAdd ov acc (pow2m - p) carryOff tmp
      have hcm1 := hcmp oneBit acc p carryOff tmp ov
      have hcm2 := hcmp oneBit acc K carryOff tmp tmpCmp
      set C := W + 1
      omega
  have hacc : ∀ i,
      (matVecRowAcc (List.range F) p r W srcOff i M acc carryOff tmp oneBit ov tmpCmp).length ≤
        149 * r * W * (W + 1) := fun i => by
    unfold matVecRowAcc
    refine (list_flatMap_length_le _ _ (149 * W * (W + 1)) fun j => ?_).trans ?_
    · refine (list_flatMap_length_le _ _ (149 * (W + 1)) fun b => hcMod _ _ _).trans ?_
      exact (Nat.mul_le_mul_right (149 * (W + 1)) (rangeFuel_length_le F W)).trans_eq (by ring)
    · exact (Nat.mul_le_mul_right (149 * W * (W + 1)) (rangeFuel_length_le F r)).trans_eq (by ring)
  have hrow : 1 ≤ r → ∀ i,
      (matVecRow (List.range F) p r W srcOff dstOff i M acc carryOff tmp oneBit ov tmpCmp).length ≤
        300 * r * W * (W + 1) := fun hr1 i => by
    dsimp only [matVecRow]
    rw [List.length_append, List.length_append, List.length_reverse]
    have ha := hacc i
    have hcp : (copyRGs (List.range F) acc (dstOff + i * W) W).length ≤ W := hcopy _ _ _
    set B := r * W * (W + 1)
    have hW_le : W ≤ B := by
      have : 1 ≤ r * (W + 1) := by nlinarith
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (r * (W + 1)) * W := Nat.mul_le_mul_right W this
        _ = B := by ring
    have ha' : (matVecRowAcc (List.range F) p r W srcOff i M acc carryOff tmp oneBit ov tmpCmp).length ≤ 149 * B := by
      calc _ ≤ 149 * r * W * (W + 1) := ha
        _ = 149 * B := by ring
    calc _ ≤ 149 * B + W + 149 * B := by omega
      _ ≤ 149 * B + B + 149 * B := by omega
      _ ≤ 300 * B := by omega
      _ = 300 * r * W * (W + 1) := by ring
  by_cases hr0 : r = 0
  · subst hr0; simp [matVecXorMod, rangeFuel]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    unfold matVecXorMod
    refine (list_flatMap_length_le _ _ (300 * r * W * (W + 1)) fun i => hrow hr1 i).trans ?_
    exact (Nat.mul_le_mul_right (300 * r * W * (W + 1)) (rangeFuel_length_le F r)).trans_eq (by ring)

lemma permLin2RGs_length_le (F p n W : ℕ) (hW : 1 ≤ W) (L_raw T_raw : List ℕ) :
    (permLin2RGs (List.range F) p n W L_raw T_raw).length ≤ 603 * n * n * W * (W + 1) := by
  unfold permLin2RGs
  simp only [List.length_append]
  have hx1 := matVecXorMod_length_le F p n W 0 (n * W) L_raw ((2 * n + 1) * W) ((2 * n + 2) * W + 2)
    ((2 * n + 3) * W + 4) ((2 * n + 3) * W + 5) ((2 * n + 3) * W + 6) ((2 * n + 3) * W + 7)
  have hx2 := matVecXorMod_length_le F p n W (n * W) 0 T_raw ((2 * n + 1) * W) ((2 * n + 2) * W + 2)
    ((2 * n + 3) * W + 4) ((2 * n + 3) * W + 5) ((2 * n + 3) * W + 6) ((2 * n + 3) * W + 7)
  have hsw : (swapRegs (List.range F) (n * W) 0 (n * W)).length ≤ 3 * (n * W) := by
    unfold swapRegs
    refine (list_flatMap_length_le _ _ 3 fun _ => by simp).trans ?_
    exact (Nat.mul_le_mul_right 3 (rangeFuel_length_le F (n * W))).trans_eq (by ring)
  by_cases hn0 : n = 0
  · subst hn0; simp only [zero_mul, mul_zero, add_zero] at hx1 hx2 hsw ⊢; omega
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hsw' : 3 * (n * W) ≤ 3 * (n * n * W * (W + 1)) := by
      have hnw1 : 1 ≤ n * (W + 1) := by nlinarith
      calc 3 * (n * W) = 3 * (n * W) * 1 := by ring
        _ ≤ 3 * (n * W) * (n * (W + 1)) := Nat.mul_le_mul_left _ hnw1
        _ = 3 * (n * n * W * (W + 1)) := by ring
    calc _ ≤ 300 * n * n * W * (W + 1) + 300 * n * n * W * (W + 1) + 3 * (n * W) := by omega
      _ ≤ 300 * n * n * W * (W + 1) + 300 * n * n * W * (W + 1) + 3 * (n * n * W * (W + 1)) := by omega
      _ = 603 * n * n * W * (W + 1) := by ring

def permLin2FuelNat (D : FieldData) (k : ℕ) : ℕ := ((D.encData ++ encNat k).length + 2) ^ 12 * 2048
def permLin2Bins (D : FieldData) (k : ℕ) : List ℕ := parseAllBins (D.encData ++ encNat k)
def permLin2Fcs (D : FieldData) (k : ℕ) : List ℕ :=
  fCoeffsRaw (List.range (permLin2FuelNat D k)) D.r (permLin2Bins D k)
def permLin2F0s (D : FieldData) (k : ℕ) : List ℕ :=
  F0CoeffsRaw (List.range (permLin2FuelNat D k)) D.r (permLin2Bins D k)
def permLin2F1s (D : FieldData) (k : ℕ) : List ℕ :=
  F1CoeffsRaw (List.range (permLin2FuelNat D k)) D.r (permLin2Bins D k)
def permLin2GRaw (D : FieldData) (k : ℕ) : List ℕ :=
  G2Raw (List.range (permLin2FuelNat D k)) D.p D.r (permLin2Fcs D k) (permLin2F0s D k) (permLin2F1s D k)
def permLin2LRaw (D : FieldData) (k : ℕ) : List ℕ :=
  gaussJordanInv (List.range (permLin2FuelNat D k)) D.p (2 * D.r) (permLin2GRaw D k)
def permLin2Circ (D : FieldData) (k : ℕ) : List (Instr (permLinN (2 * D.r) D.labW)) :=
  compileRGs (permLinN (2 * D.r) D.labW)
    (permLin2RGs (List.range (permLin2FuelNat D k)) D.p (2 * D.r) D.labW (permLin2LRaw D k) (permLin2GRaw D k))
    (permLin2RGs_valid D (permLin2FuelNat D k) (permLin2LRaw D k) (permLin2GRaw D k))

lemma L2_code_fq2EquivVec (D : FieldData) (z : D.Fq2) :
    (packNat (2 * D.r) D.labW fun i => (fq2EquivVec D z i).val) = fq2Code D z := by
  funext i
  simp only [fq2Code, packNat]
  set j : Fin (2 * D.r) := ⟨i.val / D.labW, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩
  by_cases hj : j.val < D.r
  · rw [if_pos hj]
    have hval := val_fqBasis_repr D ((AdjoinRoot.modByMonicHom D.F_monic z).coeff 0) ⟨j.val, hj⟩
    have heqv : (fq2EquivVec D z j).val = D.digit ((AdjoinRoot.modByMonicHom D.F_monic z).coeff 0) j.val := by
      simp only [fq2EquivVec, Equiv.coe_fn_mk, hj, ↓reduceDIte]
      exact hval
    rw [heqv]
  · rw [if_neg hj]
    have hj_sub : j.val - D.r < D.r := by omega
    have hval := val_fqBasis_repr D ((AdjoinRoot.modByMonicHom D.F_monic z).coeff 1) ⟨j.val - D.r, hj_sub⟩
    have heqv : (fq2EquivVec D z j).val = D.digit ((AdjoinRoot.modByMonicHom D.F_monic z).coeff 1) (j.val - D.r) := by
      simp only [fq2EquivVec, Equiv.coe_fn_mk, hj, ↓reduceDIte]
      exact hval
    rw [heqv]

lemma L2_uniform :
    UniformlyImplementsOn (fun _ => True) (fun D => fq2Code D) (fun D => fq2Code D)
      (fun D => permMat (L2_fq2 D)) := by
  let wires : FieldData → ℕ → ℕ := fun D _ => permLinN (2 * D.r) D.labW
  refine ⟨wires, permLin2Circ, permLin2Str, 20, polyTime_of_automatic_str poly_permLin2Str, ?_, ?_, ?_⟩
  · intro D _ k
    set M := (D.encData ++ encNat k).length + 2
    have hM2 : 2 ≤ M := by omega
    have hFpow : ∀ d ≤ 12, M ^ d ≤ M ^ 12 := fun d hd => Nat.pow_le_pow_right (by omega) hd
    have hr_le : D.r ≤ M := le_trans (encData_length_ge_r D) (by simp [M, List.length_append]; omega)
    have hW_le : D.labW ≤ 2 * M ^ 2 := by
      have hw1 := labW_le_two_encData_sq D
      have hw2 : D.encData.length ≤ M := by simp [M, List.length_append]; omega
      nlinarith
    have hperm_le : permLinN (2 * D.r) D.labW ≤ permLin2FuelNat D k := by
      unfold permLinN permLin2FuelNat
      have hrr : 2 * (2 * D.r) + 3 ≤ 7 * M := by omega
      have h1 : (2 * (2 * D.r) + 3) * D.labW ≤ 14 * M ^ 3 := by
        calc (2 * (2 * D.r) + 3) * D.labW ≤ (7 * M) * (2 * M ^ 2) := Nat.mul_le_mul hrr hW_le
          _ = 14 * M ^ 3 := by ring
      have hp3 : M ^ 3 ≤ M ^ 12 := hFpow 3 (by omega)
      have hm12 : 1 ≤ M ^ 12 := Nat.one_le_pow _ _ (by omega)
      change (2 * (2 * D.r) + 3) * D.labW + 8 ≤ M ^ 12 * 2048
      omega
    have hlen_c : (permLin2Circ D k).length ≤ permLin2FuelNat D k := by
      have h1 := compileRGs_length (permLin2RGs (List.range (permLin2FuelNat D k)) D.p (2 * D.r) D.labW
        (permLin2LRaw D k) (permLin2GRaw D k)) (permLin2RGs_valid D _ _ _)
      have h2 := permLin2RGs_length_le (permLin2FuelNat D k) D.p (2 * D.r) D.labW (labW_pos D)
        (permLin2LRaw D k) (permLin2GRaw D k)
      have hr2 : D.r * D.r ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr_le hr_le
      have hw1 : D.labW + 1 ≤ 3 * M ^ 2 := by
        have : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      have hM3_ge : 3 ≤ M := by
        have : 1 ≤ (D.encData ++ encNat k).length := by
          have h1 := encData_length_ge_r D
          have h2 := D.hr
          simp only [List.length_append]
          omega
        change 3 ≤ (D.encData ++ encNat k).length + 2
        omega
      have hpow6 : M ^ 6 ≤ M ^ 12 := hFpow 6 (by omega)
      have hM6_ge : 729 ≤ M ^ 6 := by
        calc 729 = 3 ^ 6 := by decide
          _ ≤ M ^ 6 := Nat.pow_le_pow_left hM3_ge 6
      have hprod : 24 * (603 * (2 * D.r) * (2 * D.r) * D.labW * (D.labW + 1)) ≤ permLin2FuelNat D k := by
        change _ ≤ M ^ 12 * 2048
        calc 24 * (603 * (2 * D.r) * (2 * D.r) * D.labW * (D.labW + 1))
            = 57888 * (D.r * D.r) * D.labW * (D.labW + 1) := by ring
          _ ≤ 57888 * M ^ 2 * (2 * M ^ 2) * (3 * M ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr2) hW_le) hw1
          _ = 347328 * M ^ 6 := by ring
          _ ≤ (729 * 2048) * M ^ 6 := Nat.mul_le_mul_right _ (by decide)
          _ ≤ (M ^ 6 * 2048) * M ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM6_ge)
          _ = (M ^ 6 * M ^ 6) * 2048 := by ring
          _ = M ^ 12 * 2048 := by rw [← pow_add]
      change (compileRGs _ _ _).length ≤ permLin2FuelNat D k
      omega
    have h4F : 4 ≤ permLin2FuelNat D k := by
      unfold permLin2FuelNat
      have : 1 ≤ M ^ 12 := Nat.one_le_pow _ _ (by omega)
      change 4 ≤ M ^ 12 * 2048
      omega
    have hbin0 : (permLin2Bins D k)[0]?.getD 0 = D.p := by simp [permLin2Bins, parseAllBins_p]
    have hbin1 : (permLin2Bins D k)[1]?.getD 0 = D.r := by simp [permLin2Bins, parseAllBins_r]
    have hW_eq : labWRaw (D.encData ++ encNat k) = D.labW := labWRaw_encData D (encNat k)
    dsimp only [permLin2Str]
    rw [fuelBigIdx_eq]
    rw [show parseAllBins (D.encData ++ encNat k) = permLin2Bins D k from rfl]
    rw [hbin0, hbin1, hW_eq]
    change encNatFuel (List.range (permLin2FuelNat D k)) (permLinN (2 * D.r) D.labW) ++
      encRawLayerFuel (List.range (permLin2FuelNat D k))
        (List.flatMap compileRG1ToRaw (permLin2RGs (List.range (permLin2FuelNat D k)) D.p (2 * D.r) D.labW
          (permLin2LRaw D k) (permLin2GRaw D k))) = _
    rw [encNatFuel_eq hperm_le, List.append_right_inj]
    have hraw_eq : List.flatMap compileRG1ToRaw
        (permLin2RGs (List.range (permLin2FuelNat D k)) D.p (2 * D.r) D.labW
          (permLin2LRaw D k) (permLin2GRaw D k)) = (permLin2Circ D k).map toRawInstr :=
      (compileRGs_map_toRaw _ (permLin2RGs_valid D _ _ _)).symm
    rw [hraw_eq]
    exact encRawLayerFuel_eq h4F hperm_le (permLin2Circ D k) hlen_c
  · intro D _ k
    have hlen1 := compileRGs_length (permLin2RGs (List.range (permLin2FuelNat D k)) D.p (2 * D.r) D.labW
      (permLin2LRaw D k) (permLin2GRaw D k)) (permLin2RGs_valid D _ _ _)
    have hlen2 := permLin2RGs_length_le (permLin2FuelNat D k) D.p (2 * D.r) D.labW (labW_pos D)
      (permLin2LRaw D k) (permLin2GRaw D k)
    have hr_le : D.r ≤ Nat.log 2 D.q + k + 2 := by
      have hp2 : 2 ≤ D.p := D.hp.two_le
      have h2r_q : 2 ^ D.r ≤ D.q := by
        calc 2 ^ D.r ≤ D.p ^ D.r := Nat.pow_le_pow_left hp2 D.r
          _ = D.q := rfl
      have hq_pos : 0 < D.q := by have := D.one_lt_q; omega
      have hr_log : D.r ≤ Nat.log 2 D.q := (Nat.le_log_iff_pow_le (by norm_num) hq_pos.ne').mpr h2r_q
      omega
    have hW_le : D.labW ≤ 2 * (Nat.log 2 D.q + k + 2) := by
      have hw := labW_le_two_log2_q_add_two D
      omega
    have hlog2 : 2 ≤ Nat.log 2 D.q + k + 2 := by omega
    have hr2 : D.r * D.r ≤ (Nat.log 2 D.q + k + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hr_le hr_le
    have hw1 : D.labW + 1 ≤ 3 * (Nat.log 2 D.q + k + 2) := by omega
    have h2_16 : 65536 ≤ (Nat.log 2 D.q + k + 2) ^ 16 := by
      calc 65536 = 2 ^ 16 := by decide
        _ ≤ (Nat.log 2 D.q + k + 2) ^ 16 := Nat.pow_le_pow_left hlog2 16
    change (compileRGs _ _ _).length ≤ _
    calc (compileRGs _ _ _).length
        ≤ 24 * (603 * (2 * D.r) * (2 * D.r) * D.labW * (D.labW + 1)) := by omega
      _ = 57888 * (D.r * D.r) * D.labW * (D.labW + 1) := by ring
      _ ≤ 57888 * (Nat.log 2 D.q + k + 2) ^ 2 * (2 * (Nat.log 2 D.q + k + 2)) *
          (3 * (Nat.log 2 D.q + k + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr2) hW_le) hw1
      _ = 347328 * (Nat.log 2 D.q + k + 2) ^ 4 := by ring
      _ ≤ (20 * 65536) * (Nat.log 2 D.q + k + 2) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 20 * (Nat.log 2 D.q + k + 2) ^ 16 * (Nat.log 2 D.q + k + 2) ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 h2_16)
      _ = 20 * (Nat.log 2 D.q + k + 2) ^ 20 := by
          rw [mul_assoc, ← pow_add]
  · intro D _ k
    have h2rw_le : 2 * D.r * D.labW ≤ permLinN (2 * D.r) D.labW := by
      simp [permLinN]; nlinarith [D.hr, labW_pos D]
    refine ⟨h2rw_le, h2rw_le, ?_⟩
    dsimp only [permLin2Circ]
    rw [compileRGs_unitary]
    set M := (D.encData ++ encNat k).length + 2
    have hM2 : 2 ≤ M := by omega
    have hr_le : D.r ≤ M := le_trans (encData_length_ge_r D) (by simp [M, List.length_append]; omega)
    have hW_le : D.labW ≤ 2 * M ^ 2 := by
      have hw1 := labW_le_two_encData_sq D
      have hw2 : D.encData.length ≤ M := by simp [M, List.length_append]; omega
      nlinarith
    have hFpow : ∀ d ≤ 12, M ^ d ≤ M ^ 12 := fun d hd => Nat.pow_le_pow_right (by omega) hd
    have hF_8r2 : 8 * D.r * D.r ≤ permLin2FuelNat D k := by
      have hr2 : D.r * D.r ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr_le hr_le
      have hpow := hFpow 2 (by omega)
      unfold permLin2FuelNat; change 8 * D.r * D.r ≤ M ^ 12 * 2048; nlinarith
    have hF_4r2 : 4 * D.r * D.r ≤ permLin2FuelNat D k := by nlinarith [hF_8r2]
    have hF_r : D.r ≤ permLin2FuelNat D k := by nlinarith [D.hr]
    have hF_perm : permLinN (2 * D.r) D.labW ≤ permLin2FuelNat D k := by
      unfold permLinN permLin2FuelNat
      have hrr : 2 * (2 * D.r) + 3 ≤ 7 * M := by omega
      have h1 : (2 * (2 * D.r) + 3) * D.labW ≤ 14 * M ^ 3 := by
        calc (2 * (2 * D.r) + 3) * D.labW ≤ (7 * M) * (2 * M ^ 2) := Nat.mul_le_mul hrr hW_le
          _ = 14 * M ^ 3 := by ring
      have hp3 := hFpow 3 (by omega)
      have hm12 : 1 ≤ M ^ 12 := Nat.one_le_pow _ _ (by omega)
      change (2 * (2 * D.r) + 3) * D.labW + 8 ≤ M ^ 12 * 2048
      nlinarith
    have hF_bits : (D.p - 2).bits.length ≤ permLin2FuelNat D k := by
      have hp2 : 2 ≤ D.p := D.hp.two_le
      have h1 : D.p ≤ 2 ^ D.labW := (p_lt_two_pow_labW D).le
      have h2 : (D.p - 2).bits.length ≤ D.labW :=
        natBits_length_le_iff.mpr (lt_of_lt_of_le (by omega) h1)
      have hp2w := hFpow 2 (by omega)
      have hm12 : 1 ≤ M ^ 12 := Nat.one_le_pow _ _ (by omega)
      unfold permLin2FuelNat; change (D.p - 2).bits.length ≤ M ^ 12 * 2048; nlinarith
    have hfcs_len : (permLin2Fcs D k).length = D.r := by
      simp [permLin2Fcs, fCoeffsRaw, rangeFuel_eq hF_r]
    have hfcs : ∀ j : Fin D.r, (permLin2Fcs D k)[j.val]? = some (D.f.coeff j.val).val := fun j => by
      dsimp only [permLin2Fcs, fCoeffsRaw]
      rw [rangeFuel_eq hF_r, List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_map, List.getElem_range]
      change some ((permLin2Bins D k)[2 + j.val]?.getD 0) = some (D.f.coeff j.val).val
      rw [permLin2Bins, parseAllBins_fCoeff D (encNat k) (by omega)]; rfl
    have hF0s : ∀ l : Fin D.r, (permLin2F0s D k)[l.val]? = some (D.digit (D.F.coeff 0) l.val) := fun l => by
      dsimp only [permLin2F0s, F0CoeffsRaw]
      rw [rangeFuel_eq hF_r, List.getElem?_eq_getElem (by simp [l.isLt]), List.getElem_map, List.getElem_range]
      change some ((permLin2Bins D k)[3 + D.r + l.val]?.getD 0) = some (D.digit (D.F.coeff 0) l.val)
      rw [permLin2Bins, parseAllBins_F0 D (encNat k) l.isLt]; rfl
    have hF1s : ∀ l : Fin D.r, (permLin2F1s D k)[l.val]? = some (D.digit (D.F.coeff 1) l.val) := fun l => by
      dsimp only [permLin2F1s, F1CoeffsRaw]
      rw [rangeFuel_eq hF_r, List.getElem?_eq_getElem (by simp [l.isLt]), List.getElem_map, List.getElem_range]
      change some ((permLin2Bins D k)[3 + 2 * D.r + l.val]?.getD 0) = some (D.digit (D.F.coeff 1) l.val)
      rw [permLin2Bins, parseAllBins_F1 D (encNat k) l.isLt]; rfl
    have hG : ∀ i j : Fin (2 * D.r),
        ((((permLin2GRaw D k)[i.val * (2 * D.r) + j.val]?.getD 0 : ℕ) : ZMod D.p)) = G2 D i j :=
      (G2Raw_correct D hF_4r2 (permLin2Fcs D k) (permLin2F0s D k) (permLin2F1s D k) hfcs_len hfcs hF0s hF1s).2
    have hL : ∀ i j : Fin (2 * D.r),
        ((((permLin2LRaw D k)[i.val * (2 * D.r) + j.val]?.getD 0 : ℕ) : ZMod D.p)) = invG2 D i j :=
      (G2Raw_inv_correct D hF_8r2 hF_bits (permLin2Fcs D k) (permLin2F0s D k) (permLin2F1s D k)
        hfcs_len hfcs hF0s hF1s).2.2
    have hmap : ∀ z : D.Fq2,
        (fun x : Qubits (permLinN (2 * D.r) D.labW) => fun i : Fin (permLinN (2 * D.r) D.labW) =>
          evalRGs (permLin2RGs (List.range (permLin2FuelNat D k)) D.p (2 * D.r) D.labW
            (permLin2LRaw D k) (permLin2GRaw D k))
            (fun m => if hm : m < permLinN (2 * D.r) D.labW then x ⟨m, hm⟩ else false) i.val)
          (padTo (permLinN (2 * D.r) D.labW) (fq2Code D z)) =
        padTo (permLinN (2 * D.r) D.labW) (fq2Code D (L2_fq2 D z)) := fun z => by
      dsimp only
      have hspec := permLin2RGs_spec D hF_perm hL hG (fq2EquivVec D z)
      dsimp only at hspec
      rw [L2_code_fq2EquivVec, show L2 D (fq2EquivVec D z) = fq2EquivVec D (L2_fq2 D z) by
        simp [L2_fq2], L2_code_fq2EquivVec] at hspec
      exact hspec
    have himp := implements_of_permMat
      (fun x : Qubits (permLinN (2 * D.r) D.labW) => fun i : Fin (permLinN (2 * D.r) D.labW) =>
        evalRGs (permLin2RGs (List.range (permLin2FuelNat D k)) D.p (2 * D.r) D.labW
          (permLin2LRaw D k) (permLin2GRaw D k))
          (fun m => if hm : m < permLinN (2 * D.r) D.labW then x ⟨m, hm⟩ else false) i.val)
      (L2_fq2 D)
      (fun z => padTo (permLinN (2 * D.r) D.labW) (fq2Code D z))
      (fun z => padTo (permLinN (2 * D.r) D.labW) (fq2Code D z))
      hmap (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)
    exact himp

end ReversiblePermCirc

end GL2QFT_Fq2Fplus_Aux

open GL2QFT_Fq2Fplus_Aux in
theorem solution :
    UniformlyImplementsOn (fun _ => True) (fun D => fq2Code D) (fun D => fq2Code D)
      (fun D => Matrix.of fun (y x : D.Fq2) => FieldData.isqrt (D.q ^ 2) * D.psi (D.tr (x * y))) := by
  have hseq := GL2QFT.Circuits.uniformlyImplementsOn_seq H_fq2_pair L2_uniform
    (fun D _ ψ => norm_mulVec_le_of_iso _ (phiFplusPair_submatrix_unitary D) ψ)
  exact GL2QFT.Circuits.uniformlyImplementsOn_eq hseq fun D _ => (phiFq2_eq_perm_mul D).symm
