-- Prove2me | solution 1 for FermiLeeYang.table_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:27:36.428641+00:00
-- url     : https://prove2.me/submissions/7cb83b92-0adf-4872-81a1-e8db64d7068e

import Definitions.hex_c6.hex_99.Def_FermiLeeYang_SpinEncoding

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.longLine false

noncomputable section

open Matrix
open scoped ComplexOrder

open FermiLeeYang

open FermiCap.Gaussian (pauliString pauliX pauliY pauliZ majorana Qubits)

namespace A8Eq3

private abbrev Site := Matrix (Fin 2) (Fin 2) ℂ

variable {n : ℕ}

private lemma string_mul (P Q : Fin n → Site) :
    pauliString P * pauliString Q = pauliString (fun k => P k * Q k) := by
  ext x y
  simp only [pauliString, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Fin 2)
    (fun k b => P k (x k) b * Q k b (y k))).symm

private lemma string_one :
    pauliString (fun _ : Fin n => 1) = (1 : Op n) := by
  ext x y
  simp only [pauliString, Matrix.one_apply, Fintype.prod_boole]
  split_ifs with h h' h'
  · rfl
  · exact (h' (funext h)).elim
  · exact (h (congrFun h')).elim
  · rfl

private lemma string_entry (P : Fin n → Site) (i : Fin n) (x y : Qubits n) :
    pauliString P x y = P i (x i) (y i) *
      ∏ k ∈ Finset.univ.erase i, P k (x k) (y k) :=
  (Finset.mul_prod_erase _ (fun k => P k (x k) (y k)) (Finset.mem_univ i)).symm

private def siteAt (i : Fin n) (P : Site) (k : Fin n) : Site :=
  if k < i then pauliZ else if k = i then P else 1

private def jw (i : Fin n) (P : Site) : Op n := pauliString (siteAt i P)

private def lower : Site := !![0, 1; 0, 0]

private lemma lower_eq :
    lower = (1 / 2 : ℂ) • (pauliX + Complex.I • pauliY) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [lower, pauliX, pauliY, Complex.I_mul_I]

private lemma ann_jw (i : Fin n) : ann n i = jw i lower := by
  have he : majorana n ⟨2 * i.val, by omega⟩ = jw i pauliX := by
    unfold majorana jw
    congr 1
    funext k
    simp [siteAt, ← Fin.ext_iff]
  have ho : majorana n ⟨2 * i.val + 1, by omega⟩ = jw i pauliY := by
    unfold majorana jw
    congr 1
    funext k
    simp [siteAt, ← Fin.ext_iff, show (2 * i.val + 1) / 2 = i.val by omega,
      show (2 * i.val + 1) % 2 = 1 by omega]
  rw [ann, GaussTesting.annihilator, he, ho]
  ext x y
  simp only [jw, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, string_entry _ i x y]
  have h (P : Site) : (∏ k ∈ Finset.univ.erase i, siteAt i P k (x k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, siteAt i lower k (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [siteAt, (Finset.mem_erase.mp hk).1]
  rw [h pauliX, h pauliY]
  simp only [siteAt, lt_self_iff_false, ↓reduceIte, lower_eq, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  ring

private lemma cre_jw (i : Fin n) : cre n i = jw i lowerᴴ := by
  have hZ : pauliZᴴ = pauliZ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliZ]
  have h (k : Fin n) : (siteAt i lower k)ᴴ = siteAt i lowerᴴ k := by
    unfold siteAt
    split_ifs <;> simp [hZ]
  rw [cre, ann_jw]
  ext x y
  simp only [jw, pauliString, Matrix.conjTranspose_apply, star_prod]
  apply Finset.prod_congr rfl
  intro k _
  exact congrArg (fun M : Site => M (x k) (y k)) (h k)

private lemma z_sq : pauliZ * pauliZ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, pauliZ]

private lemma jw_same (i : Fin n) (P Q : Site) (c : ℂ) (hc : P * Q + Q * P = c • (1 : Site)) :
    jw i P * jw i Q + jw i Q * jw i P = c • (1 : Op n) := by
  have h (A B : Site) (x y : Qubits n) :
      (∏ k ∈ Finset.univ.erase i, (siteAt i A k * siteAt i B k) (x k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, (1 : Site) (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    by_cases hki : k < i <;> simp [siteAt, hki, (Finset.mem_erase.mp hk).1, z_sq]
  rw [jw, jw, string_mul, string_mul, ← string_one]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, string_entry _ i x y, h]
  rw [← add_mul]
  simpa [siteAt, mul_assoc] using
    congrArg (fun M : Site => M (x i) (y i) *
      ∏ k ∈ Finset.univ.erase i, (1 : Site) (x k) (y k)) hc

private lemma jw_lt {i j : Fin n} (hij : i < j) (P Q : Site)
    (hP : P * pauliZ + pauliZ * P = 0) :
    jw i P * jw j Q + jw j Q * jw i P = 0 := by
  have h (x y : Qubits n) :
      (∏ k ∈ Finset.univ.erase i, (siteAt i P k * siteAt j Q k) (x k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, (siteAt j Q k * siteAt i P k) (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    by_cases hki : k < i
    · simp [siteAt, hki, lt_trans hki hij]
    · simp [siteAt, hki, (Finset.mem_erase.mp hk).1]
  rw [jw, jw, string_mul, string_mul]
  ext x y
  simp only [Matrix.add_apply, string_entry _ i x y, h, Matrix.zero_apply]
  rw [← add_mul]
  have hi := congrArg (fun M : Site => M (x i) (y i)) hP
  simp only [Matrix.add_apply, Matrix.zero_apply] at hi
  simp [siteAt, hij, hi]

private lemma jw_sum (v w : Fin n → ℂ) (P Q : Site) (c : ℂ)
    (hP : P * pauliZ + pauliZ * P = 0) (hQ : Q * pauliZ + pauliZ * Q = 0)
    (hc : P * Q + Q * P = c • (1 : Site)) :
    (∑ i, v i • jw i P) * (∑ j, w j • jw j Q) +
      (∑ j, w j • jw j Q) * (∑ i, v i • jw i P) = ((v ⬝ᵥ w) * c) • (1 : Op n) := by
  have h (i j : Fin n) : jw i P * jw j Q + jw j Q * jw i P =
      if i = j then c • (1 : Op n) else 0 := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg hij.ne, jw_lt hij _ _ hP]
    · rw [if_pos rfl, jw_same i P Q c hc]
    · rw [if_neg hij.ne', add_comm, jw_lt hij _ _ hQ]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, dotProduct,
    Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp_rw [smul_mul_smul_comm, mul_comm (w _) (v i), ← smul_add, h]
  simp [smul_ite, smul_smul]

private lemma lower_z : lower * pauliZ + pauliZ * lower = 0 := by
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [lower, pauliZ]

private lemma ann_sum (v : Fin n → ℂ) : annV v = ∑ i, (star v) i • jw i lower := by
  simp [annV, creV, cre, Matrix.conjTranspose_sum, ann_jw]

private lemma ann_cre (v w : Fin n → ℂ) :
    annV v * creV w + creV w * annV v = (star v ⬝ᵥ w) • (1 : Op n) := by
  have hz : lowerᴴ * pauliZ + pauliZ * lowerᴴ = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, lower, pauliZ]
  have hc : lower * lowerᴴ + lowerᴴ * lower = (1 : ℂ) • (1 : Site) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [lower]
  simp only [ann_sum, creV, cre_jw]
  rw [jw_sum _ _ _ _ 1 lower_z hz hc, mul_one]

private lemma ann_ann (v w : Fin n → ℂ) :
    annV v * annV w + annV w * annV v = 0 := by
  have hc : lower * lower + lower * lower = (0 : ℂ) • (1 : Site) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lower]
  rw [ann_sum, ann_sum, jw_sum _ _ _ _ 0 lower_z lower_z hc, mul_zero, zero_smul]

private lemma cre_cre (v w : Fin n → ℂ) :
    creV v * creV w + creV w * creV v = 0 := by
  simpa [annV] using congrArg Matrix.conjTranspose (ann_ann w v)

private lemma sq_zero (A : Op n) (h : A * A + A * A = 0) : A * A = 0 := by
  ext x y
  simpa using congrArg (fun M : Op n => M x y) h


/-- The adjoint of `q⁺` is `q⁻`. -/
lemma qop_adj {N : ℕ} (v w : Fin N → ℂ) : (qop 1 v w)ᴴ = qop (-1) v w := by
  simp [qop, numV, annV, neg_div]
  rw [← smul_neg, neg_sub]

lemma qop_adj' {N : ℕ} (v w : Fin N → ℂ) : (qop (-1) v w)ᴴ = qop 1 v w := by
  rw [← qop_adj, conjTranspose_conjTranspose]

/-- The pair identity: `-2U(q⁺q⁻ + q⁻q⁺) = -4U(n(v) - 1/2)(n(w) - 1/2) - U`, via normal ordering of
the canonical anticommutation relations. -/
lemma pair_core {N : ℕ} (v w : Fin N → ℂ) (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) (U : ℝ) :
    (-2 * (U : ℂ)) • (qop 1 v w * qop (-1) v w + qop (-1) v w * qop 1 v w) =
      (-4 * (U : ℂ)) • ((numV v - (1 / 2 : ℂ) • 1) * (numV w - (1 / 2 : ℂ) • 1)) - (U : ℂ) • 1 := by
  have hwv : star w ⬝ᵥ v = 0 := by
    have : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := by
      simp [dotProduct, star_sum, mul_comm]
    rw [this, hvw, star_zero]
  have hAC := ann_cre v v
  have hBD := ann_cre w w
  have hAD := ann_cre v w
  have hBC := ann_cre w v
  rw [hv, one_smul] at hAC
  rw [hw, one_smul] at hBD
  rw [hvw, zero_smul] at hAD
  rw [hwv, zero_smul] at hBC
  have hAB := ann_ann v w
  have hCD := cre_cre v w
  have hAA := sq_zero _ (ann_ann v v)
  have hBB := sq_zero _ (ann_ann w w)
  have hCC := sq_zero _ (cre_cre v v)
  have hDD := sq_zero _ (cre_cre w w)
  unfold qop numV
  generalize annV v = A at *
  generalize annV w = B at *
  generalize creV v = C at *
  generalize creV w = D at *
  have rAC : A * C = 1 - C * A := eq_sub_of_add_eq hAC
  have rBD : B * D = 1 - D * B := eq_sub_of_add_eq hBD
  have rAD : A * D = -(D * A) := eq_neg_of_add_eq_zero_left hAD
  have rBC : B * C = -(C * B) := eq_neg_of_add_eq_zero_left hBC
  have rBA : B * A = -(A * B) := (neg_eq_of_add_eq_zero_right hAB).symm
  have rDC : D * C = -(C * D) := (neg_eq_of_add_eq_zero_right hCD).symm
  have rAC' : ∀ X : Op N, A * (C * X) = X - C * (A * X) := by
    intro X; rw [← mul_assoc, rAC, sub_mul, one_mul, mul_assoc]
  have rBD' : ∀ X : Op N, B * (D * X) = X - D * (B * X) := by
    intro X; rw [← mul_assoc, rBD, sub_mul, one_mul, mul_assoc]
  have rAD' : ∀ X : Op N, A * (D * X) = -(D * (A * X)) := by
    intro X; rw [← mul_assoc, rAD, neg_mul, mul_assoc]
  have rBC' : ∀ X : Op N, B * (C * X) = -(C * (B * X)) := by
    intro X; rw [← mul_assoc, rBC, neg_mul, mul_assoc]
  have rBA' : ∀ X : Op N, B * (A * X) = -(A * (B * X)) := by
    intro X; rw [← mul_assoc, rBA, neg_mul, mul_assoc]
  have rDC' : ∀ X : Op N, D * (C * X) = -(C * (D * X)) := by
    intro X; rw [← mul_assoc, rDC, neg_mul, mul_assoc]
  have hAA' : ∀ X : Op N, A * (A * X) = 0 := by intro X; rw [← mul_assoc, hAA, zero_mul]
  have hBB' : ∀ X : Op N, B * (B * X) = 0 := by intro X; rw [← mul_assoc, hBB, zero_mul]
  have hCC' : ∀ X : Op N, C * (C * X) = 0 := by intro X; rw [← mul_assoc, hCC, zero_mul]
  have hDD' : ∀ X : Op N, D * (D * X) = 0 := by intro X; rw [← mul_assoc, hDD, zero_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, mul_one, one_mul, mul_assoc, mul_neg, neg_mul, smul_neg, neg_neg,
    rAC, rAC', rBD, rBD', rAD, rAD', rBC, rBC', rBA, rBA', rDC, rDC', hAA, hAA', hBB, hBB',
    hCC, hCC', hDD, hDD', mul_zero, zero_mul, smul_zero, neg_zero, sub_zero, zero_sub,
    add_zero, zero_add]
  module

/-- The two interaction terms with `(r, s) = (q⁺, q⁻), (q⁻, q⁺)` and equal couplings. -/
lemma vint_pair {N : ℕ} (v w : Fin N → ℂ) (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) (U : ℝ) :
    Vint ![U, U] ![⟨true, v, w, hv, hw, hvw⟩, ⟨false, v, w, hv, hw, hvw⟩]
        ![⟨false, v, w, hv, hw, hvw⟩, ⟨true, v, w, hv, hw, hvw⟩] =
      (-2 * (U : ℂ)) • (qop 1 v w * qop (-1) v w + qop (-1) v w * qop 1 v w) := by
  simp only [Vint, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, QOp.op,
    QOp.sign, if_true, Bool.false_eq_true, if_false]
  rw [qop_adj, qop_adj']
  module

lemma numV_basisVec {N : ℕ} (i : Fin N) : numV (basisVec i) = num N i := by
  have hc : creV (basisVec i) = cre N i := by
    simp [creV, basisVec, Pi.single_apply]
  simp only [numV, annV, hc, num, FermiHubbardMix.numOp, cre, conjTranspose_conjTranspose]

lemma basisVec_norm {N : ℕ} (i : Fin N) : star (basisVec i) ⬝ᵥ basisVec i = 1 := by
  simp [basisVec, dotProduct, Pi.single_apply]

lemma basisVec_orth {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    star (basisVec i) ⬝ᵥ basisVec j = 0 := by
  simp [basisVec, dotProduct, Pi.single_apply, hij, Ne.symm hij]

/-- The element `q^±_{e_i, e_j}` of `𝒬` for a pair `i < j`. -/
def mkQ {N : ℕ} (b : Bool) (p : {p : Fin N × Fin N // p.1 < p.2}) : QOp N :=
  ⟨b, basisVec p.1.1, basisVec p.1.2, basisVec_norm _, basisVec_norm _,
    basisVec_orth (ne_of_lt p.2)⟩

lemma sum_lt_eq {N : ℕ} (g : Fin N → Fin N → Op N) :
    (∑ i, ∑ j, if i < j then g i j else 0) =
      ∑ p : {p : Fin N × Fin N // p.1 < p.2}, g p.1.1 p.1.2 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if i < j then g i j else 0)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (s := Finset.univ.filter (fun x : Fin N × Fin N => x.1 < x.2))
    (p := fun x => x.1 < x.2) (by simp) (fun x => g x.1 x.2)

end A8Eq3

namespace A8T1

/-- A family of fermionic modes in a ring: annihilators `a`, creators `c` with the canonical
anticommutation relations. -/
structure Fermi (R : Type*) [Ring R] (ι : Type*) [DecidableEq ι] where
  a : ι → R
  c : ι → R
  ac : ∀ x y, a x * c y + c y * a x = if x = y then 1 else 0
  aa : ∀ x y, a x * a y + a y * a x = 0
  cc : ∀ x y, c x * c y + c y * c x = 0
  a_sq : ∀ x, a x * a x = 0
  c_sq : ∀ x, c x * c x = 0

namespace Fermi

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] (F : Fermi R ι)

/-- The number operator. -/
def n (x : ι) : R := F.c x * F.a x

lemma ac_self (x : ι) : F.a x * F.c x = 1 - F.c x * F.a x := by
  have h := F.ac x x
  rw [if_pos rfl] at h
  exact eq_sub_of_add_eq h

lemma ac_ne {x y : ι} (h : x ≠ y) : F.a x * F.c y = -(F.c y * F.a x) := by
  have h' := F.ac x y
  rw [if_neg h] at h'
  exact eq_neg_of_add_eq_zero_left h'

lemma ca_ne {x y : ι} (h : x ≠ y) : F.c x * F.a y = -(F.a y * F.c x) := by
  rw [F.ac_ne (Ne.symm h), neg_neg]

lemma aa' (x y : ι) : F.a x * F.a y = -(F.a y * F.a x) := eq_neg_of_add_eq_zero_left (F.aa x y)

lemma cc' (x y : ι) : F.c x * F.c y = -(F.c y * F.c x) := eq_neg_of_add_eq_zero_left (F.cc x y)

lemma n_c_self (x : ι) : F.n x * F.c x = F.c x := by
  unfold n
  rw [mul_assoc, F.ac_self, mul_sub, mul_one, ← mul_assoc, F.c_sq, zero_mul, sub_zero]

lemma c_n_self (x : ι) : F.c x * F.n x = 0 := by
  unfold n
  rw [← mul_assoc, F.c_sq, zero_mul]

lemma a_n_self (x : ι) : F.a x * F.n x = F.a x := by
  unfold n
  rw [← mul_assoc, F.ac_self, sub_mul, one_mul, mul_assoc, F.a_sq, mul_zero, sub_zero]

lemma n_a_self (x : ι) : F.n x * F.a x = 0 := by
  unfold n
  rw [mul_assoc, F.a_sq, mul_zero]

lemma n_idem (x : ι) : F.n x * F.n x = F.n x := by
  show (F.c x * F.a x) * F.n x = F.n x
  rw [mul_assoc, F.a_n_self]
  rfl

lemma n_c_ne {x y : ι} (h : x ≠ y) : F.n x * F.c y = F.c y * F.n x := by
  unfold n
  rw [mul_assoc, F.ac_ne h, mul_neg, ← mul_assoc, F.cc' x y, neg_mul, neg_neg, mul_assoc]

lemma n_a_ne {x y : ι} (h : x ≠ y) : F.n x * F.a y = F.a y * F.n x := by
  unfold n
  rw [mul_assoc, F.aa' x y, mul_neg, ← mul_assoc, F.ca_ne h, neg_mul, neg_neg, mul_assoc]

lemma n_comm (x y : ι) : Commute (F.n x) (F.n y) := by
  by_cases h : x = y
  · subst h
    exact Commute.refl _
  · show (F.c x * F.a x) * F.n y = F.n y * (F.c x * F.a x)
    rw [mul_assoc, ← F.n_a_ne (Ne.symm h), ← mul_assoc, ← F.n_c_ne (Ne.symm h), mul_assoc]

lemma comm_c_ne {x y : ι} (h : x ≠ y) : Commute (F.n x) (F.c y) := F.n_c_ne h

lemma comm_a_ne {x y : ι} (h : x ≠ y) : Commute (F.n x) (F.a y) := F.n_a_ne h

end Fermi

/-! ### Commuting idempotents -/

lemma idem_one_sub {R : Type*} [Ring R] {p : R} (hp : p * p = p) : (1 - p) * (1 - p) = 1 - p := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]

lemma mul_one_sub_self {R : Type*} [Ring R] {p : R} (hp : p * p = p) : p * (1 - p) = 0 := by
  rw [mul_sub, mul_one, hp, sub_self]

lemma one_sub_mul_self {R : Type*} [Ring R] {p : R} (hp : p * p = p) : (1 - p) * p = 0 := by
  rw [sub_mul, one_mul, hp, sub_self]

/-- The local projector `pq + (1 - p)(1 - q)` of two commuting idempotents is idempotent. -/
lemma loc_idem {R : Type*} [Ring R] {p q : R} (hp : p * p = p) (hq : q * q = q)
    (hpq : Commute p q) :
    (p * q + (1 - p) * (1 - q)) * (p * q + (1 - p) * (1 - q)) = p * q + (1 - p) * (1 - q) := by
  have h1 : Commute (1 - p) q := (Commute.one_left q).sub_left hpq
  have h2 : Commute p (1 - q) := (Commute.one_right p).sub_right hpq
  have h3 : Commute (1 - p) (1 - q) := (Commute.one_left (1 - q)).sub_left h2
  have e1 : p * q * (p * q) = p * q := by
    rw [mul_assoc, ← mul_assoc q, ← hpq.eq, mul_assoc, hq, ← mul_assoc, hp]
  have e2 : p * q * ((1 - p) * (1 - q)) = 0 := by
    rw [mul_assoc, ← mul_assoc q, ← h1.eq, mul_assoc, mul_one_sub_self hq, mul_zero, mul_zero]
  have e3 : (1 - p) * (1 - q) * (p * q) = 0 := by
    rw [mul_assoc, ← mul_assoc (1 - q), ← h2.eq, mul_assoc, one_sub_mul_self hq, mul_zero,
      mul_zero]
  have e4 : (1 - p) * (1 - q) * ((1 - p) * (1 - q)) = (1 - p) * (1 - q) := by
    rw [mul_assoc, ← mul_assoc (1 - q), ← h3.eq, mul_assoc, idem_one_sub hq, ← mul_assoc,
      idem_one_sub hp]
  rw [add_mul, mul_add, mul_add, e1, e2, e3, e4, add_zero, zero_add]

/-! ### Sites with two spin modes and the local projectors -/

lemma up_ne_dn {S : Type*} (i : S) : ((i, 0) : S × Fin 2) ≠ (i, 1) := by
  intro h
  have := congrArg Prod.snd h
  simp at this

lemma ar {R : Type*} [Ring R] {a b c : R} (h : a * b = c) (X : R) : a * (b * X) = c * X := by
  rw [← mul_assoc, h]

namespace Fermi

variable {R : Type*} [Ring R] {S : Type*} [DecidableEq S] (F : Fermi R (S × Fin 2))

/-- The local projector `n_↑ n_↓ + (1 - n_↑)(1 - n_↓)` of site `i`. -/
def Pk (i : S) : R := F.n (i, 0) * F.n (i, 1) + (1 - F.n (i, 0)) * (1 - F.n (i, 1))

end Fermi

namespace Fermi

variable {R : Type*} [Ring R] {S : Type*} [DecidableEq S] (F : Fermi R (S × Fin 2))

lemma Pk_comm_n (i : S) (x : S × Fin 2) : Commute (F.Pk i) (F.n x) := by
  unfold Pk
  have h0 := F.n_comm (i, 0) x
  have h1 := F.n_comm (i, 1) x
  exact (h0.mul_left h1).add_left
    (((Commute.one_left _).sub_left h0).mul_left ((Commute.one_left _).sub_left h1))

lemma Pk_comm (i j : S) : Commute (F.Pk i) (F.Pk j) := by
  have h0 := F.Pk_comm_n i (j, 0)
  have h1 := F.Pk_comm_n i (j, 1)
  show Commute (F.Pk i) (F.n (j, 0) * F.n (j, 1) + (1 - F.n (j, 0)) * (1 - F.n (j, 1)))
  exact (h0.mul_right h1).add_right
    (((Commute.one_right _).sub_right h0).mul_right ((Commute.one_right _).sub_right h1))

lemma Pk_idem (i : S) : F.Pk i * F.Pk i = F.Pk i :=
  loc_idem (F.n_idem _) (F.n_idem _) (F.n_comm _ _)

lemma Pk_comm_c (i : S) {x : S × Fin 2} (hx : x.1 ≠ i) : Commute (F.Pk i) (F.c x) := by
  have h0 : Commute (F.n (i, 0)) (F.c x) := F.comm_c_ne (fun h => hx (by rw [← h]))
  have h1 : Commute (F.n (i, 1)) (F.c x) := F.comm_c_ne (fun h => hx (by rw [← h]))
  unfold Pk
  exact (h0.mul_left h1).add_left
    (((Commute.one_left _).sub_left h0).mul_left ((Commute.one_left _).sub_left h1))

lemma Pk_comm_a (i : S) {x : S × Fin 2} (hx : x.1 ≠ i) : Commute (F.Pk i) (F.a x) := by
  have h0 : Commute (F.n (i, 0)) (F.a x) := F.comm_a_ne (fun h => hx (by rw [← h]))
  have h1 : Commute (F.n (i, 1)) (F.a x) := F.comm_a_ne (fun h => hx (by rw [← h]))
  unfold Pk
  exact (h0.mul_left h1).add_left
    (((Commute.one_left _).sub_left h0).mul_left ((Commute.one_left _).sub_left h1))

lemma Pk_n_dn (i : S) : F.Pk i * F.n (i, 1) = F.Pk i * F.n (i, 0) := by
  first
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma Pk_c_up (i : S) : F.Pk i * F.c (i, 0) = F.n (i, 1) * F.c (i, 0) := by
  first
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma c_up_Pk (i : S) : F.c (i, 0) * F.Pk i = (1 - F.n (i, 1)) * F.c (i, 0) := by
  first
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma Pk_a_up (i : S) : F.Pk i * F.a (i, 0) = (1 - F.n (i, 1)) * F.a (i, 0) := by
  first
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma a_up_Pk (i : S) : F.a (i, 0) * F.Pk i = F.n (i, 1) * F.a (i, 0) := by
  first
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma Pk_c_dn (i : S) : F.Pk i * F.c (i, 1) = F.n (i, 0) * F.c (i, 1) := by
  first
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma c_dn_Pk (i : S) : F.c (i, 1) * F.Pk i = (1 - F.n (i, 0)) * F.c (i, 1) := by
  first
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma Pk_a_dn (i : S) : F.Pk i * F.a (i, 1) = (1 - F.n (i, 0)) * F.a (i, 1) := by
  first
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma a_dn_Pk (i : S) : F.a (i, 1) * F.Pk i = F.n (i, 0) * F.a (i, 1) := by
  first
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
          Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
          Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
          Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
  | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
          mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
          Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
          Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
          Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
          Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
          Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
          Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
          Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
          Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
          (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
          (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
          (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
          Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
          Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
          (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma core_c (i : S) (s : Fin 2) : F.Pk i * F.c (i, s) * F.Pk i = 0 := by
  fin_cases s
  · show F.Pk i * F.c (i, 0) * F.Pk i = 0
    first
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
            Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
            Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
            Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
            Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
            Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
            Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
            (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
            (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  · show F.Pk i * F.c (i, 1) * F.Pk i = 0
    first
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
            Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
            Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
            Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
            Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
            Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
            Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
            (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
            (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma core_a (i : S) (s : Fin 2) : F.Pk i * F.a (i, s) * F.Pk i = 0 := by
  fin_cases s
  · show F.Pk i * F.a (i, 0) * F.Pk i = 0
    first
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
            Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
            Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
            Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
            Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
            Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
            Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
            (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
            (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
  · show F.Pk i * F.a (i, 1) * F.Pk i = 0
    first
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
            Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
            Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
            Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            Fermi.n_c_ne F (up_ne_dn i).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm),
            Fermi.n_a_ne F (up_ne_dn i).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm),
            Fermi.n_c_ne F (up_ne_dn i), ar (Fermi.n_c_ne F (up_ne_dn i)),
            Fermi.n_a_ne F (up_ne_dn i), ar (Fermi.n_a_ne F (up_ne_dn i)),
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
            (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; done)
    | (simp only [Fermi.Pk, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, zero_mul,
            mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
            Fermi.n_c_self F (i, 0), ar (Fermi.n_c_self F (i, 0)),
            Fermi.c_n_self F (i, 0), ar (Fermi.c_n_self F (i, 0)),
            Fermi.n_a_self F (i, 0), ar (Fermi.n_a_self F (i, 0)),
            Fermi.a_n_self F (i, 0), ar (Fermi.a_n_self F (i, 0)),
            Fermi.n_c_self F (i, 1), ar (Fermi.n_c_self F (i, 1)),
            Fermi.c_n_self F (i, 1), ar (Fermi.c_n_self F (i, 1)),
            Fermi.n_a_self F (i, 1), ar (Fermi.n_a_self F (i, 1)),
            Fermi.a_n_self F (i, 1), ar (Fermi.a_n_self F (i, 1)),
            (Fermi.n_c_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_c_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_a_ne F (up_ne_dn i).symm).symm, ar (Fermi.n_a_ne F (up_ne_dn i).symm).symm,
            (Fermi.n_c_ne F (up_ne_dn i)).symm, ar (Fermi.n_c_ne F (up_ne_dn i)).symm,
            (Fermi.n_a_ne F (up_ne_dn i)).symm, ar (Fermi.n_a_ne F (up_ne_dn i)).symm,
            Fermi.n_idem F (i, 0), ar (Fermi.n_idem F (i, 0)),
            Fermi.n_idem F (i, 1), ar (Fermi.n_idem F (i, 1)),
            (Fermi.n_comm F (i, 1) (i, 0)).eq, ar (Fermi.n_comm F (i, 1) (i, 0)).eq]; abel1)

lemma core1 (i : S) (X : R) (hX : Commute (F.n (i, 0)) X) :
    F.Pk i * (F.c (i, 0) * (X * F.a (i, 1))) * F.Pk i = 0 := by
  rw [← mul_assoc, ← mul_assoc, F.Pk_c_up, mul_assoc, mul_assoc, F.a_dn_Pk, ← mul_assoc X,
    ← hX.eq]
  simp only [mul_assoc, ar (F.c_n_self (i, 0)), zero_mul, mul_zero]

lemma core2 (i : S) : F.Pk i * (F.a (i, 0) * F.c (i, 1)) * F.Pk i = 0 := by
  rw [← mul_assoc, F.Pk_a_up, mul_assoc, mul_assoc, F.c_dn_Pk]
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, ar (F.a_n_self (i, 0)), sub_self,
    mul_zero]

/-! ### The global projector -/

/-- The product of the local projectors over a list of sites. -/
def QL (L : List S) : R := (L.map F.Pk).prod

lemma QL_cons (l : S) (L : List S) : F.QL (l :: L) = F.Pk l * F.QL L := by
  simp [QL]

lemma QL_comm_n (L : List S) (x : S × Fin 2) : Commute (F.QL L) (F.n x) := by
  unfold QL
  apply Commute.list_prod_left
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  exact F.Pk_comm_n i x

lemma QL_comm_Pk (L : List S) (i : S) : Commute (F.QL L) (F.Pk i) := by
  unfold QL
  apply Commute.list_prod_left
  intro y hy
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  exact F.Pk_comm j i

lemma QL_mul_Pk (L : List S) {i : S} (hi : i ∈ L) : F.QL L * F.Pk i = F.QL L := by
  induction L with
  | nil => simp at hi
  | cons l L ih =>
    rw [F.QL_cons]
    by_cases h : i = l
    · subst h
      rw [mul_assoc, (F.QL_comm_Pk L i).eq, ← mul_assoc, F.Pk_idem]
    · have hi' : i ∈ L := by
        rcases List.mem_cons.mp hi with h' | h'
        · exact absurd h' h
        · exact h'
      rw [mul_assoc, ih hi']

lemma Pk_mul_QL (L : List S) {i : S} (hi : i ∈ L) : F.Pk i * F.QL L = F.QL L := by
  rw [← (F.QL_comm_Pk L i).eq, F.QL_mul_Pk L hi]

lemma QL_idem (L : List S) : F.QL L * F.QL L = F.QL L := by
  induction L with
  | nil => simp [QL]
  | cons l L ih =>
    have hc := (F.QL_comm_Pk L l).eq
    rw [F.QL_cons]
    calc F.Pk l * F.QL L * (F.Pk l * F.QL L) = F.Pk l * (F.QL L * F.Pk l) * F.QL L := by
          simp only [mul_assoc]
      _ = F.Pk l * (F.Pk l * F.QL L) * F.QL L := by rw [hc]
      _ = (F.Pk l * F.Pk l) * (F.QL L * F.QL L) := by simp only [mul_assoc]
      _ = F.Pk l * F.QL L := by rw [F.Pk_idem, ih]

lemma QL_n_dn (L : List S) {i : S} (hi : i ∈ L) : F.QL L * F.n (i, 1) = F.QL L * F.n (i, 0) := by
  rw [← F.QL_mul_Pk L hi, mul_assoc, F.Pk_n_dn, ← mul_assoc]

lemma n_dn_QL (L : List S) {i : S} (hi : i ∈ L) : F.n (i, 1) * F.QL L = F.n (i, 0) * F.QL L := by
  rw [← (F.QL_comm_n L _).eq, ← (F.QL_comm_n L _).eq, F.QL_n_dn L hi]

lemma sandwich (L : List S) {i : S} (hi : i ∈ L) (M : R) :
    F.QL L * M * F.QL L = F.QL L * (F.Pk i * M * F.Pk i) * F.QL L := by
  calc F.QL L * M * F.QL L = F.QL L * F.Pk i * M * (F.Pk i * F.QL L) := by
        rw [F.QL_mul_Pk L hi, F.Pk_mul_QL L hi]
    _ = F.QL L * (F.Pk i * M * F.Pk i) * F.QL L := by simp only [mul_assoc]

lemma V_hop (L : List S) {i j : S} (hij : i ≠ j) (hi : i ∈ L) (s : Fin 2) :
    F.QL L * (F.c (i, s) * F.a (j, s)) * F.QL L = 0 := by
  have hc := (F.Pk_comm_a i (x := (j, s)) (Ne.symm hij)).eq
  rw [F.sandwich L hi]
  calc F.QL L * (F.Pk i * (F.c (i, s) * F.a (j, s)) * F.Pk i) * F.QL L
      = F.QL L * (F.Pk i * F.c (i, s) * (F.a (j, s) * F.Pk i)) * F.QL L := by
        simp only [mul_assoc]
    _ = F.QL L * (F.Pk i * F.c (i, s) * F.Pk i * F.a (j, s)) * F.QL L := by
        rw [← hc]; simp only [mul_assoc]
    _ = 0 := by rw [F.core_c, zero_mul, mul_zero, zero_mul]

lemma V_hop' (L : List S) {i j : S} (hij : i ≠ j) (hi : i ∈ L) (s : Fin 2) :
    F.QL L * (F.c (j, s) * F.a (i, s)) * F.QL L = 0 := by
  have hc := (F.Pk_comm_c i (x := (j, s)) (Ne.symm hij)).eq
  rw [F.sandwich L hi]
  calc F.QL L * (F.Pk i * (F.c (j, s) * F.a (i, s)) * F.Pk i) * F.QL L
      = F.QL L * ((F.Pk i * F.c (j, s)) * F.a (i, s) * F.Pk i) * F.QL L := by
        simp only [mul_assoc]
    _ = F.QL L * (F.c (j, s) * (F.Pk i * F.a (i, s) * F.Pk i)) * F.QL L := by
        rw [hc]; simp only [mul_assoc]
    _ = 0 := by rw [F.core_a, mul_zero, mul_zero, zero_mul]

lemma site_ne {i j : S} (hij : i ≠ j) (s t : Fin 2) : ((i, s) : S × Fin 2) ≠ (j, t) := by
  intro h
  exact hij (congrArg Prod.fst h)

lemma V_core1 (L : List S) {i : S} (hi : i ∈ L) (X : R) (hX : Commute (F.n (i, 0)) X) :
    F.QL L * (F.c (i, 0) * X * F.a (i, 1)) * F.QL L = 0 := by
  rw [F.sandwich L hi, mul_assoc (F.c (i, 0)), F.core1 i X hX, mul_zero, zero_mul]

lemma V_core2 (L : List S) {i : S} (hi : i ∈ L) (Y Z : R) (hY : Commute (F.Pk i) Y)
    (hZ : Commute (F.Pk i) Z) :
    F.QL L * (Y * F.a (i, 0) * F.c (i, 1) * Z) * F.QL L = 0 := by
  rw [F.sandwich L hi]
  calc F.QL L * (F.Pk i * (Y * F.a (i, 0) * F.c (i, 1) * Z) * F.Pk i) * F.QL L
      = F.QL L * ((F.Pk i * Y) * (F.a (i, 0) * F.c (i, 1)) * (Z * F.Pk i)) * F.QL L := by
        simp only [mul_assoc]
    _ = F.QL L * (Y * (F.Pk i * (F.a (i, 0) * F.c (i, 1)) * F.Pk i) * Z) * F.QL L := by
        rw [hY.eq, ← hZ.eq]; simp only [mul_assoc]
    _ = 0 := by rw [F.core2, mul_zero, zero_mul, mul_zero, zero_mul]

lemma V3 (L : List S) {i j : S} (hij : i ≠ j) (hi : i ∈ L) :
    F.QL L * (F.c (i, 0) * F.a (j, 0) * F.c (j, 1) * F.a (i, 1)) * F.QL L = 0 := by
  have h := F.V_core1 L hi (F.a (j, 0) * F.c (j, 1))
    ((F.comm_a_ne (site_ne hij 0 0)).mul_right (F.comm_c_ne (site_ne hij 0 1)))
  simpa only [mul_assoc] using h

lemma V4 (L : List S) {i j : S} (hij : i ≠ j) (hi : i ∈ L) :
    F.QL L * (F.c (i, 0) * F.c (j, 0) * F.a (j, 1) * F.a (i, 1)) * F.QL L = 0 := by
  have h := F.V_core1 L hi (F.c (j, 0) * F.a (j, 1))
    ((F.comm_c_ne (site_ne hij 0 0)).mul_right (F.comm_a_ne (site_ne hij 0 1)))
  simpa only [mul_assoc] using h

lemma V3' (L : List S) {i j : S} (hij : i ≠ j) (hi : i ∈ L) :
    F.QL L * (F.c (j, 0) * F.a (i, 0) * F.c (i, 1) * F.a (j, 1)) * F.QL L = 0 :=
  F.V_core2 L hi _ _ (F.Pk_comm_c i (Ne.symm hij)) (F.Pk_comm_a i (Ne.symm hij))

lemma V4' (L : List S) {i j : S} (hij : i ≠ j) (hi : i ∈ L) :
    F.QL L * (F.a (j, 0) * F.a (i, 0) * F.c (i, 1) * F.c (j, 1)) * F.QL L = 0 :=
  F.V_core2 L hi _ _ (F.Pk_comm_a i (Ne.symm hij)) (F.Pk_comm_c i (Ne.symm hij))

/-! ### Normal ordering identities for two sites -/

lemma N1 {i j : S} (hij : i ≠ j) :
    F.c (i, 0) * F.a (j, 0) * F.c (i, 1) * F.a (j, 1) =
      F.c (i, 0) * F.c (i, 1) * (F.a (j, 1) * F.a (j, 0)) := by
  rw [mul_assoc (F.c (i, 0)), F.ac_ne (site_ne hij.symm 0 1), F.aa' (j, 1) (j, 0)]
  noncomm_ring

lemma N3 {i j : S} (hij : i ≠ j) :
    F.a (i, 1) * F.a (i, 0) * (F.c (j, 0) * F.c (j, 1)) =
      F.c (j, 0) * F.c (j, 1) * (F.a (i, 1) * F.a (i, 0)) := by
  have h1 := F.ac_ne (site_ne hij 1 0)
  have h2 := F.ac_ne (site_ne hij 0 0)
  have h3 := F.ac_ne (site_ne hij 1 1)
  have h4 := F.ac_ne (site_ne hij 0 1)
  calc F.a (i, 1) * F.a (i, 0) * (F.c (j, 0) * F.c (j, 1))
      = F.a (i, 1) * (F.a (i, 0) * F.c (j, 0)) * F.c (j, 1) := by simp only [mul_assoc]
    _ = F.c (j, 0) * F.c (j, 1) * (F.a (i, 1) * F.a (i, 0)) := by
        rw [h2]
        simp only [mul_neg, neg_mul, ← mul_assoc]
        rw [h1]
        simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        rw [h4]
        simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc]
        rw [mul_assoc (F.c (j, 0)) (F.a (i, 1)), h3]
        simp only [mul_neg, neg_mul, neg_neg, mul_assoc]

lemma N4 {i j : S} (hij : i ≠ j) :
    F.c (i, 0) * F.c (j, 0) * F.c (i, 1) * F.c (j, 1) =
      -(F.c (i, 0) * F.c (i, 1) * (F.c (j, 0) * F.c (j, 1))) := by
  rw [mul_assoc (F.c (i, 0)) (F.c (j, 0)), F.cc' (j, 0) (i, 1)]
  noncomm_ring

lemma N5 {i j : S} (hij : i ≠ j) :
    F.a (j, 0) * F.a (i, 0) * F.a (j, 1) * F.a (i, 1) =
      -(F.a (i, 1) * F.a (i, 0) * (F.a (j, 1) * F.a (j, 0))) := by
  have h1 := F.aa' (j, 0) (i, 0)
  have h2 := F.aa' (j, 1) (i, 1)
  have h3 := F.aa' (j, 0) (i, 1)
  have h4 := F.aa' (j, 1) (j, 0)
  have h5 := F.aa' (i, 0) (i, 1)
  calc F.a (j, 0) * F.a (i, 0) * F.a (j, 1) * F.a (i, 1)
      = (F.a (j, 0) * F.a (i, 0)) * (F.a (j, 1) * F.a (i, 1)) := by noncomm_ring
    _ = (-(F.a (i, 0) * F.a (j, 0))) * (-(F.a (i, 1) * F.a (j, 1))) := by rw [h1, h2]
    _ = F.a (i, 0) * (F.a (j, 0) * F.a (i, 1)) * F.a (j, 1) := by noncomm_ring
    _ = F.a (i, 0) * (-(F.a (i, 1) * F.a (j, 0))) * F.a (j, 1) := by rw [h3]
    _ = -((F.a (i, 0) * F.a (i, 1)) * F.a (j, 0) * F.a (j, 1)) := by noncomm_ring
    _ = -((-(F.a (i, 1) * F.a (i, 0))) * F.a (j, 0) * F.a (j, 1)) := by rw [h5]
    _ = F.a (i, 1) * F.a (i, 0) * (F.a (j, 0) * F.a (j, 1)) := by noncomm_ring
    _ = -(F.a (i, 1) * F.a (i, 0) * (F.a (j, 1) * F.a (j, 0))) := by rw [h4]; noncomm_ring

end Fermi

end A8T1


namespace A8T1F

open A8Eq3 A8T1

variable {n N : ℕ} (e : Fin n × Fin 2 ≃ Fin N)

lemma creV_bv (k : Fin N) : creV (basisVec k) = cre N k := by
  simp [creV, basisVec, Pi.single_apply]

lemma annV_bv (k : Fin N) : annV (basisVec k) = ann N k := by
  simp only [annV, creV_bv, cre, conjTranspose_conjTranspose]

lemma dot_bv (x y : Fin n × Fin 2) :
    star (basisVec (e x)) ⬝ᵥ basisVec (e y) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    rw [if_pos rfl]
    exact basisVec_norm _
  · rw [if_neg h]
    exact basisVec_orth (fun h' => h (e.injective h'))

/-- The labelled Jordan–Wigner modes form a fermionic family. -/
def fock : Fermi (Op N) (Fin n × Fin 2) where
  a x := annAt e x
  c x := creAt e x
  ac x y := by
    have h := ann_cre (basisVec (e x)) (basisVec (e y))
    rw [annV_bv, creV_bv, dot_bv] at h
    simp only [annAt, creAt]
    rw [h]
    split_ifs <;> simp
  aa x y := by
    have h := ann_ann (basisVec (e x)) (basisVec (e y))
    rwa [annV_bv, annV_bv] at h
  cc x y := by
    have h := cre_cre (basisVec (e x)) (basisVec (e y))
    rwa [creV_bv, creV_bv] at h
  a_sq x := by
    have h := sq_zero _ (ann_ann (basisVec (e x)) (basisVec (e x)))
    rwa [annV_bv] at h
  c_sq x := by
    have h := sq_zero _ (cre_cre (basisVec (e x)) (basisVec (e x)))
    rwa [creV_bv] at h

lemma fock_a (x : Fin n × Fin 2) : (fock e).a x = annAt e x := rfl

lemma fock_c (x : Fin n × Fin 2) : (fock e).c x = creAt e x := rfl

lemma fock_n (x : Fin n × Fin 2) : (fock e).n x = numAt e x := by
  show cre N (e x) * ann N (e x) = num N (e x)
  have := numV_basisVec (e x)
  rw [numV, annV_bv, creV_bv] at this
  exact this

lemma encProj_eq : encProj e = (fock e).QL (List.finRange n) := by
  simp only [encProj, Fermi.QL]
  congr 1

lemma encZ_eq (i : Fin n) : encZ e i = (fock e).n (i, 0) + (fock e).n (i, 1) - 1 := by
  simp only [encZ, fock_n]

lemma encX_eq (i : Fin n) : encX e i =
    (fock e).c (i, 0) * (fock e).c (i, 1) + (fock e).a (i, 1) * (fock e).a (i, 0) := rfl

lemma encY_eq (i : Fin n) : encY e i =
    (-Complex.I) • ((fock e).c (i, 0) * (fock e).c (i, 1) - (fock e).a (i, 1) * (fock e).a (i, 0)) :=
  rfl

lemma qop_bv (σ : ℂ) (x y : Fin n × Fin 2) :
    qop σ (basisVec (e x)) (basisVec (e y)) =
      (1 / 2 : ℂ) • (1 - (fock e).n x - (fock e).n y) +
        (σ / 2) • ((fock e).c x * (fock e).c y - (fock e).a y * (fock e).a x) := by
  simp only [qop, numV_basisVec, creV_bv, annV_bv, fock_n, fock_c, fock_a, numAt, creAt, annAt]

lemma creV_add (u u' : Fin N → ℂ) : creV (u + u') = creV u + creV u' := by
  simp [creV, add_smul, Finset.sum_add_distrib]

lemma creV_smul (a : ℂ) (u : Fin N → ℂ) : creV (a • u) = a • creV u := by
  simp [creV, smul_smul, Finset.smul_sum]

lemma fock_c_adj (x : Fin n × Fin 2) : ((fock e).c x)ᴴ = (fock e).a x := by
  show (cre N (e x))ᴴ = ann N (e x)
  simp only [cre, conjTranspose_conjTranspose]

lemma creV_comb (a c : ℂ) (x y : Fin n × Fin 2) :
    creV (a • (basisVec (e x) + c • basisVec (e y))) = a • ((fock e).c x + c • (fock e).c y) := by
  rw [creV_smul, creV_add, creV_smul, creV_bv, creV_bv]
  rfl

lemma annV_comb (a c : ℂ) (x y : Fin n × Fin 2) :
    annV (a • (basisVec (e x) + c • basisVec (e y))) =
      star a • ((fock e).a x + star c • (fock e).a y) := by
  rw [annV, creV_comb, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, fock_c_adj,
    fock_c_adj]

lemma dot_lin (a c b d : ℂ) (x1 y1 x2 y2 : Fin n × Fin 2) :
    star (a • (basisVec (e x1) + c • basisVec (e y1))) ⬝ᵥ (b • (basisVec (e x2) + d • basisVec (e y2))) =
      star a * b * ((if x1 = x2 then 1 else 0) + d * (if x1 = y2 then 1 else 0) +
        star c * (if y1 = x2 then 1 else 0) + star c * d * (if y1 = y2 then 1 else 0)) := by
  simp only [star_smul, star_add, smul_dotProduct, dotProduct_smul, dotProduct_add, add_dotProduct,
    dot_bv, smul_eq_mul]
  ring

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma sqrt2_inv_star : star (((Real.sqrt 2 : ℂ))⁻¹) = ((Real.sqrt 2 : ℂ))⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-! ### Generic algebra in a `ℂ`-algebra -/

section Generic

variable {R : Type*} [Ring R] [Algebra ℂ R]

lemma alg_exp2 (P A B h0 h1 : R) (σ : ℂ) :
    P * ((-2 : ℂ) • ((A + σ • h0) * (B + h1)) - (2 : ℂ) • 1) * P =
      (-2 : ℂ) • (P * (A * B) * P) + (-2 : ℂ) • (P * (A * h1) * P) +
        (-2 * σ) • (P * (h0 * B) * P) + (-2 * σ) • (P * (h0 * h1) * P) - (2 : ℂ) • (P * P) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
    smul_smul, mul_one, mul_assoc]
  module

lemma alg_sq (p q : R) (hp : p * p = p) (hq : q * q = q) (hpq : q * p = p * q) :
    (p + q - 1) * (p + q - 1) =
      (1 / 2 : ℂ) • (((2 : ℂ) • p - 1) * ((2 : ℂ) • q - 1)) + (1 / 2 : ℂ) • 1 := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hp, hq, hpq, smul_smul, smul_sub, smul_add]
  module

lemma alg_XY (E1 F1 E2 F2 : R) :
    (E1 + F1) * (E2 + F2) + ((-Complex.I) • (E1 - F1)) * ((-Complex.I) • (E2 - F2)) =
      (2 : ℂ) • (E1 * F2) + (2 : ℂ) • (F1 * E2) := by
  simp only [smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, add_mul, mul_add, sub_mul, mul_sub]
  module

lemma alg_XY' (E1 F1 E2 F2 : R) :
    (E1 + F1) * (E2 + F2) - ((-Complex.I) • (E1 - F1)) * ((-Complex.I) • (E2 - F2)) =
      (2 : ℂ) • (E1 * E2) + (2 : ℂ) • (F1 * F2) := by
  simp only [smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, add_mul, mul_add, sub_mul, mul_sub]
  module

lemma comm_pair {X1 X2 Y1 Y2 : R} (h11 : X1 * Y1 = -(Y1 * X1)) (h12 : X1 * Y2 = -(Y2 * X1))
    (h21 : X2 * Y1 = -(Y1 * X2)) (h22 : X2 * Y2 = -(Y2 * X2)) :
    Commute (X1 * X2) (Y1 * Y2) := by
  have c1 : Commute (X1 * X2) Y1 := by
    show X1 * X2 * Y1 = Y1 * (X1 * X2)
    rw [mul_assoc, h21, mul_neg, ← mul_assoc, h11, neg_mul, neg_neg, mul_assoc]
  have c2 : Commute (X1 * X2) Y2 := by
    show X1 * X2 * Y2 = Y2 * (X1 * X2)
    rw [mul_assoc, h22, mul_neg, ← mul_assoc, h12, neg_mul, neg_neg, mul_assoc]
  exact c1.mul_right c2

end Generic

end A8T1F

open A8Eq3 A8T1 A8T1F in
/-- **Table 1.** On the two-mode encoded subspace (every site empty or doubly occupied; projector
`P_enc`) and for two distinct qubits `i ≠ j`, the three Lee-Yang interactions of Table 1 compress, up
to additive constants, to: row 1, `−2(q⁺_{v,w}q⁻_{v,w} + q⁻_{v,w}q⁺_{v,w})` with `v = (i,↑)`,
`w = (j,↑)` ↦ `−Z_iZ_j`; row 2, `−4(q⁺_{v,w}q⁻_{v,w} + q⁻_{v,w}q⁺_{v,w})` with
`a†(v) = (a†_{i↑} ± a†_{j↑})/√2`, `a†(w) = (a†_{i↓} + a†_{j↓})/√2` ↦ `−(Z_iZ_j ± X_iX_j ± Y_iY_j)`;
row 3, `−4(q⁺_{v,w}q^±_{v′,w′} + q^∓_{v′,w′}q⁻_{v,w})` with `v = (i,↑)`, `w = (j,↑)`, `v′ = (i,↓)`,
`w′ = (j,↓)` ↦ `−(Z_iZ_j ∓ X_iX_j ± Y_iY_j)`; `Z, X, Y` are the encoded Paulis (17)
(arXiv:2609.23942v2, Table 1, p. 7). -/
theorem solution {n N : ℕ} (e : Fin n × Fin 2 ≃ Fin N) (i j : Fin n) (hij : i ≠ j) :
    (∃ c : ℝ,
      encProj e * ((-2 : ℂ) • (qop 1 (basisVec (e (i, 0))) (basisVec (e (j, 0))) *
          qop (-1) (basisVec (e (i, 0))) (basisVec (e (j, 0))) +
        qop (-1) (basisVec (e (i, 0))) (basisVec (e (j, 0))) *
          qop 1 (basisVec (e (i, 0))) (basisVec (e (j, 0))))) * encProj e =
      encProj e * (-(encZ e i * encZ e j)) * encProj e + (c : ℂ) • encProj e) ∧
    (∀ σ : ℂ, (σ = 1 ∨ σ = -1) →
      ∃ c : ℝ,
        encProj e * ((-4 : ℂ) •
          (qop 1 (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0))))
              (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + basisVec (e (j, 1)))) *
            qop (-1) (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0))))
              (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + basisVec (e (j, 1)))) +
          qop (-1) (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0))))
              (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + basisVec (e (j, 1)))) *
            qop 1 (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0))))
              (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + basisVec (e (j, 1)))))) * encProj e =
        encProj e * (-(encZ e i * encZ e j + σ • (encX e i * encX e j) + σ • (encY e i * encY e j))) *
            encProj e + (c : ℂ) • encProj e) ∧
    (∀ σ : ℂ, (σ = 1 ∨ σ = -1) →
      ∃ c : ℝ,
        encProj e * ((-4 : ℂ) •
          (qop 1 (basisVec (e (i, 0))) (basisVec (e (j, 0))) *
              qop σ (basisVec (e (i, 1))) (basisVec (e (j, 1))) +
            qop (-σ) (basisVec (e (i, 1))) (basisVec (e (j, 1))) *
              qop (-1) (basisVec (e (i, 0))) (basisVec (e (j, 0))))) * encProj e =
        encProj e * (-(encZ e i * encZ e j - σ • (encX e i * encX e j) + σ • (encY e i * encY e j))) *
            encProj e + (c : ℂ) • encProj e)  := by
  set F := fock e with hF
  set L := List.finRange n with hL
  have hiL : i ∈ L := List.mem_finRange i
  have hjL : j ∈ L := List.mem_finRange j
  rw [encProj_eq]
  rw [← hF, ← hL]
  -- `P Z_i = P (2 n_{i↑} - 1)` and `Z_j P = (2 n_{j↑} - 1) P`
  have hPZ : ∀ k ∈ L, F.QL L * encZ e k = F.QL L * ((2 : ℂ) • F.n (k, 0) - 1) := by
    intro k hk
    rw [encZ_eq, ← hF, mul_sub, mul_add, F.QL_n_dn L hk, mul_sub, mul_one, two_smul, mul_add]
  have hZP : ∀ k ∈ L, encZ e k * F.QL L = ((2 : ℂ) • F.n (k, 0) - 1) * F.QL L := by
    intro k hk
    rw [encZ_eq, ← hF, sub_mul, add_mul, F.n_dn_QL L hk, sub_mul, one_mul, two_smul, add_mul]
  have hPP := F.QL_idem L
  refine ⟨?_, ?_, ?_⟩
  · -- row 1
    refine ⟨-1, ?_⟩
    have hne : e (i, 0) ≠ e (j, 0) := fun h => hij (congrArg Prod.fst (e.injective h))
    have hpc := pair_core (basisVec (e (i, 0))) (basisVec (e (j, 0))) (basisVec_norm _)
      (basisVec_norm _) (basisVec_orth hne) 1
    simp only [Complex.ofReal_one, mul_one, one_smul] at hpc
    rw [hpc, numV_basisVec, numV_basisVec]
    have h1 : num N (e (i, 0)) = F.n (i, 0) := (fock_n e (i, 0)).symm
    have h2 : num N (e (j, 0)) = F.n (j, 0) := (fock_n e (j, 0)).symm
    rw [h1, h2]
    have e1 : (-4 : ℂ) • ((F.n (i, 0) - (1 / 2 : ℂ) • 1) * (F.n (j, 0) - (1 / 2 : ℂ) • 1)) - 1 =
        -(((2 : ℂ) • F.n (i, 0) - 1) * ((2 : ℂ) • F.n (j, 0) - 1)) - 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
        smul_sub]
      module
    rw [e1]
    have e2 : F.QL L * (-(encZ e i * encZ e j)) * F.QL L =
        -((F.QL L * encZ e i) * (encZ e j * F.QL L)) := by noncomm_ring
    rw [e2, hPZ i hiL, hZP j hjL]
    have e3 : F.QL L * (-(((2 : ℂ) • F.n (i, 0) - 1) * ((2 : ℂ) • F.n (j, 0) - 1)) - 1) * F.QL L =
        -(F.QL L * ((2 : ℂ) • F.n (i, 0) - 1) * (((2 : ℂ) • F.n (j, 0) - 1) * F.QL L)) -
          F.QL L * F.QL L := by noncomm_ring
    rw [e3, hPP]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
    abel
  · -- row 2
    intro σ hσ
    refine ⟨-3, ?_⟩
    have hσs : star σ = σ := by rcases hσ with h | h <;> subst h <;> simp
    have hne : ∀ s t : Fin 2, ((i, s) : Fin n × Fin 2) ≠ (j, t) :=
      fun s t h => hij (congrArg Prod.fst h)
    rw [show basisVec (e (i, 1)) + basisVec (e (j, 1)) =
      basisVec (e (i, 1)) + (1 : ℂ) • basisVec (e (j, 1)) by rw [one_smul]]
    have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> subst h <;> norm_num
    have hv : star (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0)))) ⬝ᵥ
        (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0)))) = 1 := by
      rw [dot_lin, if_pos rfl, if_neg (hne 0 0), if_neg (hne 0 0).symm, if_pos rfl,
        sqrt2_inv_star, hσs, hσ2, sqrt2_inv_sq]
      norm_num
    have hw : star (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + (1 : ℂ) • basisVec (e (j, 1)))) ⬝ᵥ
        (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + (1 : ℂ) • basisVec (e (j, 1)))) = 1 := by
      rw [dot_lin, if_pos rfl, if_neg (hne 1 1), if_neg (hne 1 1).symm, if_pos rfl,
        sqrt2_inv_star, star_one, sqrt2_inv_sq]
      norm_num
    have hvw : star (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0)))) ⬝ᵥ
        (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + (1 : ℂ) • basisVec (e (j, 1)))) = 0 := by
      rw [dot_lin, if_neg (up_ne_dn i), if_neg (hne 0 1), if_neg (hne 1 0).symm,
        if_neg (up_ne_dn j)]
      norm_num
    have hpc := pair_core _ _ hv hw hvw 2
    have e0 : (-2 * ((2 : ℝ) : ℂ)) = -4 := by norm_num
    rw [e0] at hpc
    rw [hpc]
    -- the number operators of the two modes
    have hnv : numV (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 0)) + σ • basisVec (e (j, 0)))) -
        (1 / 2 : ℂ) • 1 = (1 / 2 : ℂ) • ((F.n (i, 0) + F.n (j, 0) - 1) +
          σ • (F.c (i, 0) * F.a (j, 0) + F.c (j, 0) * F.a (i, 0))) := by
      rw [numV, creV_comb, annV_comb, sqrt2_inv_star, hσs, ← hF, smul_mul_smul_comm, sqrt2_inv_sq]
      have hn : ∀ x, F.n x = F.c x * F.a x := fun x => rfl
      rw [hn, hn]
      have hσσ : ∀ X : Op N, σ • (σ • X) = X := fun X => by rw [smul_smul, hσ2, one_smul]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, hσσ]
      module
    have hnw : numV (((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (e (i, 1)) + (1 : ℂ) • basisVec (e (j, 1)))) -
        (1 / 2 : ℂ) • 1 = (1 / 2 : ℂ) • ((F.n (i, 1) + F.n (j, 1) - 1) +
          (F.c (i, 1) * F.a (j, 1) + F.c (j, 1) * F.a (i, 1))) := by
      rw [numV, creV_comb, annV_comb, sqrt2_inv_star, star_one, ← hF, smul_mul_smul_comm,
        sqrt2_inv_sq]
      have hn : ∀ x, F.n x = F.c x * F.a x := fun x => rfl
      rw [hn, hn]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, one_smul]
      module
    rw [hnv, hnw]
    set A := F.n (i, 0) + F.n (j, 0) - 1 with hA
    set B := F.n (i, 1) + F.n (j, 1) - 1 with hB
    set h0 := F.c (i, 0) * F.a (j, 0) + F.c (j, 0) * F.a (i, 0) with hh0
    set h1 := F.c (i, 1) * F.a (j, 1) + F.c (j, 1) * F.a (i, 1) with hh1
    set P := F.QL L with hP
    have e1 : (-4 * ((2 : ℝ) : ℂ)) • ((1 / 2 : ℂ) • (A + σ • h0) * ((1 / 2 : ℂ) • (B + h1))) -
        ((2 : ℝ) : ℂ) • 1 = (-2 : ℂ) • ((A + σ • h0) * (B + h1)) - (2 : ℂ) • 1 := by
      simp only [smul_mul_smul_comm, smul_smul]
      norm_num
    rw [e1, alg_exp2]
    -- the four sandwiched terms
    have hPA : Commute P A := by
      rw [hA]
      exact (((F.QL_comm_n L _).add_right (F.QL_comm_n L _)).sub_right (Commute.one_right _))
    have hPB : Commute P B := by
      rw [hB]
      exact (((F.QL_comm_n L _).add_right (F.QL_comm_n L _)).sub_right (Commute.one_right _))
    have hBP : B * P = A * P := by
      rw [hB, hA, sub_mul, add_mul, F.n_dn_QL L hiL, F.n_dn_QL L hjL, sub_mul, add_mul]
    have hPh0 : P * h0 * P = 0 := by
      rw [hh0, mul_add, add_mul, F.V_hop L hij hiL 0, F.V_hop' L hij hiL 0, add_zero]
    have hPh1 : P * h1 * P = 0 := by
      rw [hh1, mul_add, add_mul, F.V_hop L hij hiL 1, F.V_hop' L hij hiL 1, add_zero]
    have t1 : P * (A * B) * P = P * (A * A) * P := by
      rw [mul_assoc, mul_assoc, hBP, ← mul_assoc A, ← mul_assoc]
    have t2 : P * (A * h1) * P = 0 := by
      rw [← mul_assoc, hPA.eq, mul_assoc, mul_assoc, ← mul_assoc P h1, hPh1, mul_zero]
    have t3 : P * (h0 * B) * P = 0 := by
      rw [mul_assoc, mul_assoc, ← hPB.eq, ← mul_assoc h0, ← mul_assoc, ← mul_assoc, hPh0, zero_mul]
    have t4 : P * (h0 * h1) * P =
        P * (F.c (i, 0) * F.c (i, 1) * (F.a (j, 1) * F.a (j, 0))) * P +
          P * (F.c (j, 0) * F.c (j, 1) * (F.a (i, 1) * F.a (i, 0))) * P := by
      have hexp : h0 * h1 = F.c (i, 0) * F.a (j, 0) * F.c (i, 1) * F.a (j, 1) +
          F.c (i, 0) * F.a (j, 0) * F.c (j, 1) * F.a (i, 1) +
          F.c (j, 0) * F.a (i, 0) * F.c (i, 1) * F.a (j, 1) +
          F.c (j, 0) * F.a (i, 0) * F.c (j, 1) * F.a (i, 1) := by
        rw [hh0, hh1]
        noncomm_ring
      rw [hexp, F.N1 hij, F.N1 (Ne.symm hij)]
      simp only [mul_add, add_mul]
      rw [F.V3 L hij hiL, F.V3' L hij hiL, add_zero, add_zero]
    have hAA : A * A = (1 / 2 : ℂ) • (((2 : ℂ) • F.n (i, 0) - 1) * ((2 : ℂ) • F.n (j, 0) - 1)) +
        (1 / 2 : ℂ) • 1 := alg_sq _ _ (F.n_idem _) (F.n_idem _) (F.n_comm _ _).eq.symm
    rw [t1, t2, t3, t4, hAA, hPP]
    -- the right-hand side
    have r1 : P * (-(encZ e i * encZ e j + σ • (encX e i * encX e j) + σ • (encY e i * encY e j))) * P =
        -((P * encZ e i) * (encZ e j * P)) -
          σ • (P * (encX e i * encX e j + encY e i * encY e j) * P) := by
      simp only [mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_add,
        mul_assoc]
      module
    rw [r1, hPZ i hiL, hZP j hjL, encX_eq, encX_eq, encY_eq, encY_eq, ← hF, alg_XY, F.N3 hij]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
      mul_one, one_mul, mul_assoc]
    rw [hPP]
    module
  · -- row 3
    intro σ hσ
    refine ⟨-1, ?_⟩
    rw [qop_bv e 1 (i, 0) (j, 0), qop_bv e σ (i, 1) (j, 1), qop_bv e (-σ) (i, 1) (j, 1),
      qop_bv e (-1) (i, 0) (j, 0), ← hF]
    have hne : ∀ s t : Fin 2, ((i, s) : Fin n × Fin 2) ≠ (j, t) :=
      fun s t h => hij (congrArg Prod.fst h)
    have hud : ∀ (k k' : Fin n), ((k, 0) : Fin n × Fin 2) ≠ (k', 1) := by
      intro k k' h
      have := congrArg Prod.snd h
      simp at this
    -- commutation facts on the four building blocks
    have cU : (1 - F.n (i, 1) - F.n (j, 1)) * (1 - F.n (i, 0) - F.n (j, 0)) =
        (1 - F.n (i, 0) - F.n (j, 0)) * (1 - F.n (i, 1) - F.n (j, 1)) := by
      have h1 := F.n_comm (i, 0) (i, 1)
      have h2 := F.n_comm (i, 0) (j, 1)
      have h3 := F.n_comm (j, 0) (i, 1)
      have h4 := F.n_comm (j, 0) (j, 1)
      have hc : Commute (1 - F.n (i, 0) - F.n (j, 0)) (1 - F.n (i, 1) - F.n (j, 1)) :=
        (((Commute.one_left _).sub_left (((Commute.one_right _).sub_right h1).sub_right h2))).sub_left
          (((Commute.one_right _).sub_right h3).sub_right h4) |>.symm.symm
      exact hc.eq.symm
    have cnU0 : ∀ x : Fin n × Fin 2, x.2 = 1 →
        Commute (1 - F.n (i, 0) - F.n (j, 0)) (F.c x) ∧ Commute (1 - F.n (i, 0) - F.n (j, 0)) (F.a x) := by
      intro x hx
      obtain ⟨k, s⟩ := x
      simp only at hx
      subst hx
      exact ⟨((Commute.one_left _).sub_left (F.comm_c_ne (hud i k))).sub_left (F.comm_c_ne (hud j k)),
        ((Commute.one_left _).sub_left (F.comm_a_ne (hud i k))).sub_left (F.comm_a_ne (hud j k))⟩
    have cnU1 : ∀ x : Fin n × Fin 2, x.2 = 0 →
        Commute (1 - F.n (i, 1) - F.n (j, 1)) (F.c x) ∧ Commute (1 - F.n (i, 1) - F.n (j, 1)) (F.a x) := by
      intro x hx
      obtain ⟨k, s⟩ := x
      simp only at hx
      subst hx
      exact ⟨((Commute.one_left _).sub_left (F.comm_c_ne (hud k i).symm)).sub_left
          (F.comm_c_ne (hud k j).symm),
        ((Commute.one_left _).sub_left (F.comm_a_ne (hud k i).symm)).sub_left
          (F.comm_a_ne (hud k j).symm)⟩
    have cDU : (F.c (i, 1) * F.c (j, 1) - F.a (j, 1) * F.a (i, 1)) * (1 - F.n (i, 0) - F.n (j, 0)) =
        (1 - F.n (i, 0) - F.n (j, 0)) * (F.c (i, 1) * F.c (j, 1) - F.a (j, 1) * F.a (i, 1)) := by
      have hc : Commute (1 - F.n (i, 0) - F.n (j, 0))
          (F.c (i, 1) * F.c (j, 1) - F.a (j, 1) * F.a (i, 1)) :=
        (((cnU0 (i, 1) rfl).1.mul_right (cnU0 (j, 1) rfl).1)).sub_right
          ((cnU0 (j, 1) rfl).2.mul_right (cnU0 (i, 1) rfl).2)
      exact hc.eq.symm
    have cUD : (1 - F.n (i, 1) - F.n (j, 1)) * (F.c (i, 0) * F.c (j, 0) - F.a (j, 0) * F.a (i, 0)) =
        (F.c (i, 0) * F.c (j, 0) - F.a (j, 0) * F.a (i, 0)) * (1 - F.n (i, 1) - F.n (j, 1)) := by
      have hc : Commute (1 - F.n (i, 1) - F.n (j, 1))
          (F.c (i, 0) * F.c (j, 0) - F.a (j, 0) * F.a (i, 0)) :=
        (((cnU1 (i, 0) rfl).1.mul_right (cnU1 (j, 0) rfl).1)).sub_right
          ((cnU1 (j, 0) rfl).2.mul_right (cnU1 (i, 0) rfl).2)
      exact hc.eq
    have cDD : (F.c (i, 1) * F.c (j, 1) - F.a (j, 1) * F.a (i, 1)) *
        (F.c (i, 0) * F.c (j, 0) - F.a (j, 0) * F.a (i, 0)) =
        (F.c (i, 0) * F.c (j, 0) - F.a (j, 0) * F.a (i, 0)) *
          (F.c (i, 1) * F.c (j, 1) - F.a (j, 1) * F.a (i, 1)) := by
      have k1 : Commute (F.c (i, 0) * F.c (j, 0)) (F.c (i, 1) * F.c (j, 1)) :=
        comm_pair (F.cc' _ _) (F.cc' _ _) (F.cc' _ _) (F.cc' _ _)
      have k2 : Commute (F.c (i, 0) * F.c (j, 0)) (F.a (j, 1) * F.a (i, 1)) :=
        comm_pair (F.ca_ne (hud i j)) (F.ca_ne (hud i i)) (F.ca_ne (hud j j)) (F.ca_ne (hud j i))
      have k3 : Commute (F.a (j, 0) * F.a (i, 0)) (F.c (i, 1) * F.c (j, 1)) :=
        comm_pair (F.ac_ne (hud j i)) (F.ac_ne (hud j j)) (F.ac_ne (hud i i)) (F.ac_ne (hud i j))
      have k4 : Commute (F.a (j, 0) * F.a (i, 0)) (F.a (j, 1) * F.a (i, 1)) :=
        comm_pair (F.aa' _ _) (F.aa' _ _) (F.aa' _ _) (F.aa' _ _)
      have hc := (k1.sub_right k2).sub_left (k3.sub_right k4)
      exact hc.eq.symm
    set P := F.QL L with hP
    set U0 := 1 - F.n (i, 0) - F.n (j, 0) with hU0
    set U1 := 1 - F.n (i, 1) - F.n (j, 1) with hU1
    set D0 := F.c (i, 0) * F.c (j, 0) - F.a (j, 0) * F.a (i, 0) with hD0
    set D1 := F.c (i, 1) * F.c (j, 1) - F.a (j, 1) * F.a (i, 1) with hD1
    have key : (-4 : ℂ) • (((1 / 2 : ℂ) • U0 + (1 / 2 : ℂ) • D0) * ((1 / 2 : ℂ) • U1 + (σ / 2) • D1) +
        ((1 / 2 : ℂ) • U1 + (-σ / 2) • D1) * ((1 / 2 : ℂ) • U0 + (-1 / 2 : ℂ) • D0)) =
        (-2 : ℂ) • (U0 * U1) + (-2 * σ) • (D0 * D1) := by
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, cU, cDU, cUD,
        cDD]
      module
    rw [key]
    -- the number part
    have hA : U0 * U1 = (F.n (i, 0) + F.n (j, 0) - 1) * (F.n (i, 1) + F.n (j, 1) - 1) := by
      rw [hU0, hU1]
      noncomm_ring
    have hBP : (F.n (i, 1) + F.n (j, 1) - 1) * P = (F.n (i, 0) + F.n (j, 0) - 1) * P := by
      rw [sub_mul, add_mul, F.n_dn_QL L hiL, F.n_dn_QL L hjL, sub_mul, add_mul]
    have t1 : P * (U0 * U1) * P =
        P * ((F.n (i, 0) + F.n (j, 0) - 1) * (F.n (i, 0) + F.n (j, 0) - 1)) * P := by
      rw [hA, mul_assoc, mul_assoc, hBP, ← mul_assoc (F.n (i, 0) + F.n (j, 0) - 1), ← mul_assoc]
    have hAA : (F.n (i, 0) + F.n (j, 0) - 1) * (F.n (i, 0) + F.n (j, 0) - 1) =
        (1 / 2 : ℂ) • (((2 : ℂ) • F.n (i, 0) - 1) * ((2 : ℂ) • F.n (j, 0) - 1)) + (1 / 2 : ℂ) • 1 :=
      alg_sq _ _ (F.n_idem _) (F.n_idem _) (F.n_comm _ _).eq.symm
    -- the pair part
    have t2 : P * (D0 * D1) * P =
        -(P * (F.c (i, 0) * F.c (i, 1) * (F.c (j, 0) * F.c (j, 1))) * P) -
          P * (F.a (i, 1) * F.a (i, 0) * (F.a (j, 1) * F.a (j, 0))) * P := by
      have hexp : D0 * D1 = F.c (i, 0) * F.c (j, 0) * F.c (i, 1) * F.c (j, 1) -
          F.c (i, 0) * F.c (j, 0) * F.a (j, 1) * F.a (i, 1) -
          F.a (j, 0) * F.a (i, 0) * F.c (i, 1) * F.c (j, 1) +
          F.a (j, 0) * F.a (i, 0) * F.a (j, 1) * F.a (i, 1) := by
        rw [hD0, hD1]
        noncomm_ring
      rw [hexp, F.N4 hij, F.N5 hij]
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul]
      rw [F.V4 L hij hiL, F.V4' L hij hiL]
      abel
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    rw [t1, t2, hAA]
    -- the right-hand side
    have r1 : P * (-(encZ e i * encZ e j - σ • (encX e i * encX e j) + σ • (encY e i * encY e j))) * P =
        -((P * encZ e i) * (encZ e j * P)) +
          σ • (P * (encX e i * encX e j - encY e i * encY e j) * P) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
        smul_add, smul_sub, mul_assoc]
      module
    rw [r1, hPZ i hiL, hZP j hjL, encX_eq, encX_eq, encY_eq, encY_eq, ← hF, alg_XY']
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
      mul_one, one_mul, mul_assoc]
    rw [hPP]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
    module
