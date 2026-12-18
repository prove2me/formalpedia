-- Prove2me | solution 1 for FermiLeeYang.spinless_bipartite_hubbard
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:47:02.711809+00:00
-- url     : https://prove2.me/submissions/6bf1d287-aea4-4f7c-8420-f337352954f1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
import Theorems.hex_ec.hex_01.Thm_FermiLeeYang_theorem_2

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

namespace Fermi

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] (F : Fermi R ι)

/-- The Majorana operator `a_x† + a_x`. -/
def gam (x : ι) : R := F.c x + F.a x

lemma gam_sq (x : ι) : F.gam x * F.gam x = 1 := by
  unfold gam
  have h := F.ac x x
  rw [if_pos rfl] at h
  rw [add_mul, mul_add, mul_add, F.c_sq, F.a_sq, zero_add, add_zero, add_comm (F.c x * F.a x)]
  exact h

lemma gam_a_self (x : ι) : F.gam x * F.a x * F.gam x = F.c x := by
  unfold gam
  rw [add_mul, F.a_sq, add_zero, mul_add, mul_assoc, mul_assoc, F.a_sq, mul_zero, add_zero,
    F.ac_self, mul_sub, mul_one, ← mul_assoc, F.c_sq, zero_mul, sub_zero]

lemma gam_a_ne {x y : ι} (h : x ≠ y) : F.gam x * F.a y * F.gam x = -F.a y := by
  have e1 : F.gam x * F.a y = -(F.a y * F.gam x) := by
    unfold gam
    rw [add_mul, mul_add, F.ca_ne h, F.aa' x y, neg_add]
  rw [e1, neg_mul, mul_assoc, F.gam_sq, mul_one]

lemma gam_c_ne {x y : ι} (h : x ≠ y) : F.gam x * F.c y * F.gam x = -F.c y := by
  have e1 : F.gam x * F.c y = -(F.c y * F.gam x) := by
    unfold gam
    rw [add_mul, mul_add, F.cc' x y, F.ac_ne h, neg_add]
  rw [e1, neg_mul, mul_assoc, F.gam_sq, mul_one]

/-- Product of Majoranas along a list. -/
def G (L : List ι) : R := (L.map F.gam).prod

/-- The reversed product. -/
def Gr (L : List ι) : R := (L.reverse.map F.gam).prod

lemma G_cons (x : ι) (L : List ι) : F.G (x :: L) = F.gam x * F.G L := by simp [G]

lemma Gr_cons (x : ι) (L : List ι) : F.Gr (x :: L) = F.Gr L * F.gam x := by simp [Gr]

lemma G_Gr (L : List ι) : F.G L * F.Gr L = 1 := by
  induction L with
  | nil => simp [G, Gr]
  | cons x L ih =>
    rw [F.G_cons, F.Gr_cons, mul_assoc, ← mul_assoc (F.G L), ih, one_mul, F.gam_sq]

lemma Gr_G (L : List ι) : F.Gr L * F.G L = 1 := by
  induction L with
  | nil => simp [G, Gr]
  | cons x L ih =>
    rw [F.G_cons, F.Gr_cons, mul_assoc, ← mul_assoc (F.gam x), F.gam_sq, one_mul, ih]

lemma G_conj (L : List ι) (hL : L.Nodup) (y : ι) :
    F.G L * F.a y * F.Gr L =
      if y ∈ L then ((-1 : ℤ) ^ (L.length - 1)) • F.c y else ((-1 : ℤ) ^ L.length) • F.a y := by
  induction L with
  | nil => simp [G, Gr]
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    have ih' := ih hL.2
    have e : F.G (x :: L) * F.a y * F.Gr (x :: L) = F.gam x * (F.G L * F.a y * F.Gr L) * F.gam x := by
      rw [F.G_cons, F.Gr_cons]
      simp only [mul_assoc]
    rw [e, ih']
    by_cases hyx : y = x
    · subst hyx
      rw [if_neg hL.1, if_pos List.mem_cons_self]
      simp only [mul_smul_comm, smul_mul_assoc, F.gam_a_self]
      simp
    · by_cases hyL : y ∈ L
      · rw [if_pos hyL, if_pos (List.mem_cons_of_mem _ hyL)]
        simp only [mul_smul_comm, smul_mul_assoc, F.gam_c_ne (Ne.symm hyx), smul_neg]
        have hlen : L.length ≠ 0 := by
          intro h0
          rw [List.length_eq_zero_iff] at h0
          rw [h0] at hyL
          simp at hyL
        rw [List.length_cons, Nat.add_sub_cancel, ← neg_smul]
        congr 1
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen
        rw [hm, Nat.succ_sub_one, pow_succ]
        ring
      · have hy' : y ∉ x :: L := by
          intro h
          rcases List.mem_cons.mp h with h | h
          · exact hyx h
          · exact hyL h
        rw [if_neg hyL, if_neg hy']
        simp only [mul_smul_comm, smul_mul_assoc, F.gam_a_ne (Ne.symm hyx), smul_neg]
        rw [List.length_cons, pow_succ, ← neg_smul]
        congr 1
        ring

/-- The parity operator `1 - 2 n_z` of one mode. -/
def par (z : ι) : R := 1 - F.n z - F.n z

lemma par_comm_n (z x : ι) : Commute (F.par z) (F.n x) :=
  ((Commute.one_left _).sub_left (F.n_comm z x)).sub_left (F.n_comm z x)

lemma par_sq (z : ι) : F.par z * F.par z = 1 := by
  unfold par
  have h := F.n_idem z
  simp only [sub_mul, mul_sub, one_mul, mul_one, h]
  abel

lemma par_a_self (z : ι) : F.par z * F.a z * F.par z = -F.a z := by
  unfold par
  simp only [sub_mul, mul_sub, one_mul, mul_one, F.n_a_self, F.a_n_self, zero_mul, mul_zero,
    sub_zero, zero_sub]
  abel

lemma par_c_self (z : ι) : F.par z * F.c z * F.par z = -F.c z := by
  unfold par
  simp only [sub_mul, mul_sub, one_mul, mul_one, F.n_c_self, mul_assoc, F.c_n_self, mul_zero,
    sub_zero, zero_sub]
  abel

lemma par_comm_a {z y : ι} (h : z ≠ y) : Commute (F.par z) (F.a y) :=
  ((Commute.one_left _).sub_left (F.comm_a_ne h)).sub_left (F.comm_a_ne h)

lemma par_comm_c {z y : ι} (h : z ≠ y) : Commute (F.par z) (F.c y) :=
  ((Commute.one_left _).sub_left (F.comm_c_ne h)).sub_left (F.comm_c_ne h)

/-- Product of parities over a list. -/
def Par (T : List ι) : R := (T.map F.par).prod

lemma Par_cons (z : ι) (T : List ι) : F.Par (z :: T) = F.par z * F.Par T := by simp [Par]

lemma par_comm_Par (z : ι) (T : List ι) : Commute (F.par z) (F.Par T) := by
  unfold Par
  apply Commute.list_prod_right
  intro w hw
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
  exact ((Commute.one_right _).sub_right (F.par_comm_n z v)).sub_right (F.par_comm_n z v)

lemma Par_sq (T : List ι) : F.Par T * F.Par T = 1 := by
  induction T with
  | nil => simp [Par]
  | cons z T ih =>
    rw [F.Par_cons, mul_assoc, ← mul_assoc (F.Par T), ← (F.par_comm_Par z T).eq, mul_assoc, ih,
      mul_one, F.par_sq]

lemma Par_conj_a (T : List ι) (hT : T.Nodup) (y : ι) :
    F.Par T * F.a y * F.Par T = if y ∈ T then -F.a y else F.a y := by
  induction T with
  | nil => simp [Par]
  | cons z T ih =>
    rw [List.nodup_cons] at hT
    have e : F.Par (z :: T) * F.a y * F.Par (z :: T) = F.par z * (F.Par T * F.a y * F.Par T) * F.par z := by
      rw [F.Par_cons]
      have hc := congrArg (fun X => F.par z * F.Par T * F.a y * X) (F.par_comm_Par z T).eq
      try simp only at hc
      rw [hc]
      simp only [mul_assoc]
    rw [e, ih hT.2]
    by_cases hyz : y = z
    · subst hyz
      rw [if_neg hT.1, if_pos (List.mem_cons_self), F.par_a_self]
    · have hc := (F.par_comm_a (Ne.symm hyz)).eq
      by_cases hyT : y ∈ T
      · rw [if_pos hyT, if_pos (List.mem_cons_of_mem _ hyT), mul_neg, neg_mul, hc, mul_assoc, F.par_sq,
          mul_one]
      · have hy' : y ∉ z :: T := by
          intro h
          rcases List.mem_cons.mp h with h | h
          · exact hyz h
          · exact hyT h
        rw [if_neg hyT, if_neg hy', hc, mul_assoc, F.par_sq, mul_one]

lemma Par_conj_c (T : List ι) (hT : T.Nodup) (y : ι) :
    F.Par T * F.c y * F.Par T = if y ∈ T then -F.c y else F.c y := by
  induction T with
  | nil => simp [Par]
  | cons z T ih =>
    rw [List.nodup_cons] at hT
    have e : F.Par (z :: T) * F.c y * F.Par (z :: T) = F.par z * (F.Par T * F.c y * F.Par T) * F.par z := by
      rw [F.Par_cons]
      have hc := congrArg (fun X => F.par z * F.Par T * F.c y * X) (F.par_comm_Par z T).eq
      try simp only at hc
      rw [hc]
      simp only [mul_assoc]
    rw [e, ih hT.2]
    by_cases hyz : y = z
    · subst hyz
      rw [if_neg hT.1, if_pos (List.mem_cons_self), F.par_c_self]
    · have hc := (F.par_comm_c (Ne.symm hyz)).eq
      by_cases hyT : y ∈ T
      · rw [if_pos hyT, if_pos (List.mem_cons_of_mem _ hyT), mul_neg, neg_mul, hc, mul_assoc, F.par_sq,
          mul_one]
      · have hy' : y ∉ z :: T := by
          intro h
          rcases List.mem_cons.mp h with h | h
          · exact hyz h
          · exact hyT h
        rw [if_neg hyT, if_neg hy', hc, mul_assoc, F.par_sq, mul_one]

end Fermi


end A8T1

namespace A8ZF

open A8Eq3 A8T1

section FockGen

variable {ι : Type*} [DecidableEq ι] {N : ℕ} (e : ι ≃ Fin N)

lemma creV_bv (k : Fin N) : creV (basisVec k) = cre N k := by
  simp [creV, basisVec, Pi.single_apply]

lemma annV_bv (k : Fin N) : annV (basisVec k) = ann N k := by
  simp only [annV, creV_bv, cre, conjTranspose_conjTranspose]

lemma dot_bv (x y : ι) :
    star (basisVec (e x)) ⬝ᵥ basisVec (e y) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    rw [if_pos rfl]
    exact basisVec_norm _
  · rw [if_neg h]
    exact basisVec_orth (fun h' => h (e.injective h'))

/-- The labelled Jordan–Wigner modes form a fermionic family. -/
def fock : Fermi (Op N) ι where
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

lemma fock_a (x : ι) : (fock e).a x = annAt e x := rfl

lemma fock_c (x : ι) : (fock e).c x = creAt e x := rfl

lemma fock_n (x : ι) : (fock e).n x = numAt e x := by
  show cre N (e x) * ann N (e x) = num N (e x)
  have := numV_basisVec (e x)
  rw [numV, annV_bv, creV_bv] at this
  exact this

lemma c_adj (x : ι) : ((fock e).c x)ᴴ = (fock e).a x := by
  show (cre N (e x))ᴴ = ann N (e x)
  simp only [cre, conjTranspose_conjTranspose]

lemma a_adj (x : ι) : ((fock e).a x)ᴴ = (fock e).c x := rfl

lemma n_adj (x : ι) : ((fock e).n x)ᴴ = (fock e).n x := by
  show ((fock e).c x * (fock e).a x)ᴴ = (fock e).c x * (fock e).a x
  rw [conjTranspose_mul, a_adj, c_adj]

lemma gam_adj (x : ι) : ((fock e).gam x)ᴴ = (fock e).gam x := by
  unfold Fermi.gam
  rw [conjTranspose_add, c_adj, a_adj, add_comm]

lemma G_adj (L : List ι) : ((fock e).G L)ᴴ = (fock e).Gr L := by
  induction L with
  | nil => simp [Fermi.G, Fermi.Gr]
  | cons x L ih => rw [Fermi.G_cons, Fermi.Gr_cons, conjTranspose_mul, ih, gam_adj]

lemma par_adj (z : ι) : ((fock e).par z)ᴴ = (fock e).par z := by
  unfold Fermi.par
  rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_one, n_adj]

lemma Par_adj (T : List ι) : ((fock e).Par T)ᴴ = (fock e).Par T := by
  induction T with
  | nil => simp [Fermi.Par]
  | cons z T ih =>
    rw [Fermi.Par_cons, conjTranspose_mul, ih, par_adj, ((fock e).par_comm_Par z T).eq]

end FockGen

section Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (e : ι ≃ Fin N) (fl : ι → Bool)

/-- The flipped modes. -/
def Lf : List ι := (Finset.univ.filter (fun x : ι => fl x = true)).toList

/-- The unflipped modes. -/
def Ln : List ι := (Finset.univ.filter (fun x : ι => fl x = false)).toList

lemma mem_Lf (x : ι) : x ∈ Lf fl ↔ fl x = true := by simp [Lf]

lemma mem_Ln (x : ι) : x ∈ Ln fl ↔ fl x = false := by simp [Ln]

lemma Lf_nodup : (Lf fl).Nodup := Finset.nodup_toList _

lemma Ln_nodup : (Ln fl).Nodup := Finset.nodup_toList _

/-- The list of modes whose parity corrects the signs. -/
def Tsel : List ι := if Even (Lf fl).length then Lf fl else Ln fl

lemma Tsel_nodup : (Tsel fl).Nodup := by
  unfold Tsel
  split_ifs
  · exact Lf_nodup fl
  · exact Ln_nodup fl

/-- The particle-hole unitary on the flipped modes. -/
def Uop : Op N := (fock e).Par (Tsel fl) * (fock e).G (Lf fl)

lemma Uop_adj : (Uop e fl)ᴴ = (fock e).Gr (Lf fl) * (fock e).Par (Tsel fl) := by
  rw [Uop, conjTranspose_mul, G_adj, Par_adj]

lemma Uop_mul_adj : Uop e fl * (Uop e fl)ᴴ = 1 := by
  rw [Uop_adj, Uop]
  calc (fock e).Par (Tsel fl) * (fock e).G (Lf fl) * ((fock e).Gr (Lf fl) * (fock e).Par (Tsel fl))
      = (fock e).Par (Tsel fl) * ((fock e).G (Lf fl) * (fock e).Gr (Lf fl)) * (fock e).Par (Tsel fl) := by
        simp only [mul_assoc]
    _ = 1 := by rw [Fermi.G_Gr, mul_one, Fermi.Par_sq]

lemma adj_mul_Uop : (Uop e fl)ᴴ * Uop e fl = 1 := by
  rw [Uop_adj, Uop]
  calc (fock e).Gr (Lf fl) * (fock e).Par (Tsel fl) * ((fock e).Par (Tsel fl) * (fock e).G (Lf fl))
      = (fock e).Gr (Lf fl) * ((fock e).Par (Tsel fl) * (fock e).Par (Tsel fl)) * (fock e).G (Lf fl) := by
        simp only [mul_assoc]
    _ = 1 := by rw [Fermi.Par_sq, mul_one, Fermi.Gr_G]

lemma sign_aux (len : ℕ) (h : 1 ≤ len) : ((-1 : ℤ) ^ (len - 1)) = -((-1 : ℤ) ^ len) := by
  conv_rhs => rw [show len = (len - 1) + 1 by omega, pow_succ]
  ring

lemma Uop_conj (y : ι) : Uop e fl * annAt e y * (Uop e fl)ᴴ = particleHole e fl y := by
  have e1 : Uop e fl * annAt e y * (Uop e fl)ᴴ = (fock e).Par (Tsel fl) *
      ((fock e).G (Lf fl) * (fock e).a y * (fock e).Gr (Lf fl)) * (fock e).Par (Tsel fl) := by
    rw [Uop_adj, Uop, fock_a]
    simp only [mul_assoc]
  rw [e1, (fock e).G_conj (Lf fl) (Lf_nodup fl) y]
  unfold particleHole
  by_cases hy : fl y = true
  · have hyL : y ∈ Lf fl := (mem_Lf fl y).mpr hy
    have hlen : 1 ≤ (Lf fl).length := by
      rcases (Lf fl).eq_nil_or_concat with h | ⟨L', b, h⟩
      · rw [h] at hyL
        simp at hyL
      · rw [h]
        simp
    rw [if_pos hyL, if_pos hy]
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [(fock e).Par_conj_c (Tsel fl) (Tsel_nodup fl) y, sign_aux _ hlen]
    unfold Tsel
    by_cases hev : Even (Lf fl).length
    · rw [if_pos hev, if_pos hyL, hev.neg_one_pow, smul_neg, neg_smul, neg_neg, one_smul]
      rfl
    · have hodd : Odd (Lf fl).length := Nat.not_even_iff_odd.mp hev
      have hyU : y ∉ Ln fl := by
        rw [mem_Ln, hy]
        decide
      rw [if_neg hev, if_neg hyU, hodd.neg_one_pow, neg_neg, one_smul]
      rfl
  · have hyL : y ∉ Lf fl := by
      rw [mem_Lf]
      exact hy
    have hy0 : fl y = false := by simpa using hy
    rw [if_neg hyL, if_neg hy]
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [(fock e).Par_conj_a (Tsel fl) (Tsel_nodup fl) y]
    unfold Tsel
    by_cases hev : Even (Lf fl).length
    · rw [if_pos hev, if_neg hyL, hev.neg_one_pow, one_smul]
      rfl
    · have hodd : Odd (Lf fl).length := Nat.not_even_iff_odd.mp hev
      have hyU : y ∈ Ln fl := (mem_Ln fl y).mpr hy0
      rw [if_neg hev, if_pos hyU, hodd.neg_one_pow, smul_neg, neg_smul, neg_neg, one_smul]
      rfl

lemma Uop_implements : Implements e (Uop e fl) (particleHole e fl) := by
  refine ⟨?_, fun x => Uop_conj e fl x⟩
  rw [IsUnitaryOp, Unitary.mem_iff]
  exact ⟨adj_mul_Uop e fl, Uop_mul_adj e fl⟩

lemma Uadj_mem : (Uop e fl)ᴴ ∈ unitary (Op N) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact ⟨Uop_mul_adj e fl, adj_mul_Uop e fl⟩

/-- Conjugation by the particle-hole unitary, as a `⋆`-algebra automorphism. -/
noncomputable def phi : Op N ≃⋆ₐ[ℂ] Op N :=
  Unitary.conjStarAlgAut ℂ (Op N) ⟨(Uop e fl)ᴴ, Uadj_mem e fl⟩

lemma phi_apply (X : Op N) : phi e fl X = (Uop e fl)ᴴ * X * Uop e fl := by
  simp only [phi, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_conjTranspose]

lemma phi_inv (X b : Op N) (h : Uop e fl * X * (Uop e fl)ᴴ = b) : phi e fl b = X := by
  rw [phi_apply, ← h]
  calc (Uop e fl)ᴴ * (Uop e fl * X * (Uop e fl)ᴴ) * Uop e fl
      = ((Uop e fl)ᴴ * Uop e fl) * X * ((Uop e fl)ᴴ * Uop e fl) := by simp only [mul_assoc]
    _ = X := by rw [adj_mul_Uop, one_mul, mul_one]

lemma phi_a_keep (x : ι) (hx : fl x = false) : phi e fl ((fock e).a x) = (fock e).a x := by
  apply phi_inv
  rw [fock_a, Uop_conj]
  unfold particleHole
  simp [hx]

lemma phi_c_keep (x : ι) (hx : fl x = false) : phi e fl ((fock e).c x) = (fock e).c x := by
  rw [← a_adj, ← star_eq_conjTranspose, map_star, phi_a_keep e fl x hx, star_eq_conjTranspose,
    a_adj]

lemma phi_c_flip (x : ι) (hx : fl x = true) : phi e fl ((fock e).c x) = (fock e).a x := by
  apply phi_inv
  rw [fock_a, fock_c, Uop_conj]
  unfold particleHole
  simp [hx]

lemma phi_a_flip (x : ι) (hx : fl x = true) : phi e fl ((fock e).a x) = (fock e).c x := by
  rw [← c_adj, ← star_eq_conjTranspose, map_star, phi_c_flip e fl x hx, star_eq_conjTranspose,
    a_adj]

lemma phi_n_keep (x : ι) (hx : fl x = false) : phi e fl ((fock e).n x) = (fock e).n x := by
  show phi e fl ((fock e).c x * (fock e).a x) = (fock e).c x * (fock e).a x
  rw [map_mul, phi_c_keep e fl x hx, phi_a_keep e fl x hx]

lemma phi_n_flip (x : ι) (hx : fl x = true) : phi e fl ((fock e).n x) = 1 - (fock e).n x := by
  show phi e fl ((fock e).c x * (fock e).a x) = 1 - (fock e).c x * (fock e).a x
  rw [map_mul, phi_c_flip e fl x hx, phi_a_flip e fl x hx, (fock e).ac_self]

end Unitary


section Model

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (e : S ≃ Fin N) (inA : S → Bool)
  (t : S → S → ℂ)

/-- The pairing matrix produced by the particle-hole transformation on `B`. -/
def Bm : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q =>
  if inA (e.symm p) = true ∧ inA (e.symm q) = false then t (e.symm p) (e.symm q)
  else if inA (e.symm p) = false ∧ inA (e.symm q) = true then -t (e.symm q) (e.symm p) else 0

lemma Bm_antisymm : (Bm e inA t)ᵀ = -(Bm e inA t) := by
  ext p q
  simp only [Bm, Matrix.of_apply, transpose_apply, neg_apply]
  by_cases h1 : inA (e.symm q) = true <;> by_cases h2 : inA (e.symm p) = true <;> simp [h1, h2]

/-- The valid (A, B) pairs. -/
abbrev VP : Type _ := {p : S × S // inA p.1 = true ∧ inA p.2 = false}

lemma VP_ne (p : VP inA) : p.1.1 ≠ p.1.2 := by
  intro h
  have h1 := p.2.1
  have h2 := p.2.2
  rw [h] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

lemma sum_VP {M : Type*} [AddCommMonoid M] (f : S → S → M) :
    ∑ p : VP inA, f p.1.1 p.1.2 =
      ∑ i, ∑ j, if inA i = true ∧ inA j = false then f i j else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if inA i = true ∧ inA j = false then f i j else 0)]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (s := Finset.univ.filter
    (fun x : S × S => inA x.1 = true ∧ inA x.2 = false))
    (p := fun x => inA x.1 = true ∧ inA x.2 = false) (by simp) (fun x => f x.1 x.2)).symm

end Model

end A8ZF

open A8Eq3 A8T1 A8ZF in
/-- **Section 1.2, spinless repulsive bipartite Hubbard model and interacting Hofstadter model**
(Eq. (12)). Membership in the class of Definition 1 after the particle-hole transformation on `B`, and
zeros of the partition function on the imaginary axis (arXiv:2609.23942v2, Section 1.2, Eq. (12),
p. 4). -/
theorem solution {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (e : S ≃ Fin N) (inA : S → Bool) (t : S → S → ℂ) (U : S → S → ℝ) :
    (∃ 𝒰 : Op N, Implements e 𝒰 (particleHole e (fun i => !inA i)) ∧
      ∃ d : LYHam N, d.A = 0 ∧ ∃ c c' : ℝ,
        𝒰ᴴ * hubbardSpinless e inA t U * 𝒰 = d.H + (c : ℂ) • 1 ∧
        𝒰ᴴ * stagField e inA * 𝒰 = totalNum N + (c' : ℂ) • 1) ∧
    (∀ β : ℝ, 0 < β → ∀ h : ℂ,
      partitionFn β (hubbardSpinless e inA t U) (stagField e inA) h = 0 → h.re = 0) := by
  set fl : S → Bool := fun i => !inA i with hfl
  have hkeep : ∀ i, inA i = true → fl i = false := fun i h => by simp [hfl, h]
  have hflip : ∀ i, inA i = false → fl i = true := fun i h => by simp [hfl, h]
  have hne : ∀ p : VP inA, e p.1.1 ≠ e p.1.2 := fun p h => VP_ne inA p (e.injective h)
  -- the interaction data
  set K := Fintype.card (VP inA × Fin 2) with hK
  set eK : VP inA × Fin 2 ≃ Fin K := Fintype.equivFin _ with heK
  let qp : VP inA → QOp N := fun p => ⟨true, basisVec (e p.1.1), basisVec (e p.1.2), basisVec_norm _,
    basisVec_norm _, basisVec_orth (hne p)⟩
  let qm : VP inA → QOp N := fun p => ⟨false, basisVec (e p.1.1), basisVec (e p.1.2),
    basisVec_norm _, basisVec_norm _, basisVec_orth (hne p)⟩
  let U' : Fin K → ℝ := fun k => |U (eK.symm k).1.1.1 (eK.symm k).1.1.2| / 4
  let r : Fin K → QOp N := fun k => if (eK.symm k).2 = 0 then qp (eK.symm k).1 else qm (eK.symm k).1
  let s : Fin K → QOp N := fun k => if (eK.symm k).2 = 0 then qm (eK.symm k).1 else qp (eK.symm k).1
  let d : LYHam N := ⟨0, Bm e inA t, K, U', r, s, PosSemidef.zero, Bm_antisymm e inA t,
    fun k => by positivity⟩
  set c : ℝ := ∑ p : VP inA, |U p.1.1 p.1.2| / 4 with hc
  set c' : ℝ := -((Finset.univ.filter (fun i => inA i = false)).card : ℝ) with hc'
  have hHam : (Uop e fl)ᴴ * hubbardSpinless e inA t U * Uop e fl = d.H + (c : ℂ) • 1 := by
    rw [← phi_apply]
    -- the transformed Hamiltonian
    have hT : ∀ i j, phi e fl (if inA i = true ∧ inA j = false then
        t i j • (creAt e i * annAt e j) + star (t i j) • (creAt e j * annAt e i) +
          ((|U i j| : ℝ) : ℂ) • ((numAt e i - (1 / 2 : ℂ) • 1) * (numAt e j - (1 / 2 : ℂ) • 1))
        else 0) =
        (if inA i = true ∧ inA j = false then
          t i j • ((fock e).c i * (fock e).c j) + star (t i j) • ((fock e).a j * (fock e).a i) else 0) -
        (if inA i = true ∧ inA j = false then ((|U i j| : ℝ) : ℂ) •
          (((fock e).n i - (1 / 2 : ℂ) • 1) * ((fock e).n j - (1 / 2 : ℂ) • 1)) else 0) := by
      intro i j
      by_cases hij : inA i = true ∧ inA j = false
      · rw [if_pos hij, if_pos hij, if_pos hij]
        have hn : ∀ x, numAt e x = (fock e).n x := fun x => (fock_n e x).symm
        rw [hn, hn, show creAt e i = (fock e).c i from rfl, show creAt e j = (fock e).c j from rfl,
          show annAt e i = (fock e).a i from rfl, show annAt e j = (fock e).a j from rfl]
        simp only [map_add, map_smul, map_mul, map_sub, map_one,
          phi_c_keep e fl i (hkeep i hij.1), phi_a_keep e fl i (hkeep i hij.1),
          phi_c_flip e fl j (hflip j hij.2), phi_a_flip e fl j (hflip j hij.2),
          phi_n_keep e fl i (hkeep i hij.1), phi_n_flip e fl j (hflip j hij.2)]
        have : (1 : Op N) - (fock e).n j - (1 / 2 : ℂ) • 1 = -((fock e).n j - (1 / 2 : ℂ) • 1) := by
          module
        rw [this, mul_neg, smul_neg]
        abel
      · rw [if_neg hij, if_neg hij, if_neg hij, map_zero, sub_zero]
    have hL : phi e fl (hubbardSpinless e inA t U) =
        (∑ i, ∑ j, if inA i = true ∧ inA j = false then
          t i j • ((fock e).c i * (fock e).c j) + star (t i j) • ((fock e).a j * (fock e).a i) else 0) -
        ∑ i, ∑ j, (if inA i = true ∧ inA j = false then ((|U i j| : ℝ) : ℂ) •
          (((fock e).n i - (1 / 2 : ℂ) • 1) * ((fock e).n j - (1 / 2 : ℂ) • 1)) else 0) := by
      unfold hubbardSpinless
      simp only [map_sum, hT, Finset.sum_sub_distrib]
    have hH0 : H0 0 (Bm e inA t) = ∑ i, ∑ j, if inA i = true ∧ inA j = false then
          t i j • ((fock e).c i * (fock e).c j) + star (t i j) • ((fock e).a j * (fock e).a i) else 0 := by
      unfold H0
      simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
      have hre : ∀ f : Fin N → Fin N → Op N, ∑ p, ∑ q, f p q = ∑ x, ∑ y, f (e x) (e y) := by
        intro f
        rw [← Equiv.sum_comp e]
        exact Finset.sum_congr rfl (fun x _ => (Equiv.sum_comp e _).symm)
      rw [hre]
      have hsplit : ∀ i j, Bm e inA t (e i) (e j) • (cre N (e i) * cre N (e j)) +
          star (Bm e inA t (e i) (e j)) • (ann N (e j) * ann N (e i)) =
          (if inA i = true ∧ inA j = false then
            t i j • ((fock e).c i * (fock e).c j) + star (t i j) • ((fock e).a j * (fock e).a i) else 0) +
          (if inA i = false ∧ inA j = true then
            (-t j i) • ((fock e).c i * (fock e).c j) + star (-t j i) • ((fock e).a j * (fock e).a i)
            else 0) := by
        intro i j
        simp only [Bm, Matrix.of_apply, Equiv.symm_apply_apply]
        by_cases h1 : inA i = true <;> by_cases h2 : inA j = true <;> simp [h1, h2] <;> rfl
      have hswap : (∑ i, ∑ j, if inA i = false ∧ inA j = true then
            (-t j i) • ((fock e).c i * (fock e).c j) + star (-t j i) • ((fock e).a j * (fock e).a i)
            else 0) =
          ∑ i, ∑ j, if inA i = true ∧ inA j = false then
            t i j • ((fock e).c i * (fock e).c j) + star (t i j) • ((fock e).a j * (fock e).a i)
            else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : inA i = true ∧ inA j = false
        · rw [if_pos ⟨h.2, h.1⟩, if_pos h, (fock e).cc' j i, (fock e).aa' i j]
          simp only [neg_smul, smul_neg, neg_neg, star_neg]
        · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]
      simp only [hsplit, Finset.sum_add_distrib, hswap]
      rw [← two_smul ℂ, smul_smul]
      norm_num
    have hV : Vint U' r s = -(∑ i, ∑ j, (if inA i = true ∧ inA j = false then
          ((|U i j| : ℝ) : ℂ) • (((fock e).n i - (1 / 2 : ℂ) • 1) * ((fock e).n j - (1 / 2 : ℂ) • 1))
          else 0)) - (c : ℂ) • (1 : Op N) := by
      have hsite : ∀ p : VP inA,
          -((((|U p.1.1 p.1.2| / 4 : ℝ)) : ℂ) • (qop 1 (basisVec (e p.1.1)) (basisVec (e p.1.2)) *
              qop (-1) (basisVec (e p.1.1)) (basisVec (e p.1.2)) +
            qop 1 (basisVec (e p.1.1)) (basisVec (e p.1.2)) *
              qop (-1) (basisVec (e p.1.1)) (basisVec (e p.1.2))) +
          (((|U p.1.1 p.1.2| / 4 : ℝ)) : ℂ) • (qop (-1) (basisVec (e p.1.1)) (basisVec (e p.1.2)) *
              qop 1 (basisVec (e p.1.1)) (basisVec (e p.1.2)) +
            qop (-1) (basisVec (e p.1.1)) (basisVec (e p.1.2)) *
              qop 1 (basisVec (e p.1.1)) (basisVec (e p.1.2)))) =
          -(((|U p.1.1 p.1.2| : ℝ) : ℂ) • (((fock e).n p.1.1 - (1 / 2 : ℂ) • 1) *
            ((fock e).n p.1.2 - (1 / 2 : ℂ) • 1))) - ((|U p.1.1 p.1.2| / 4 : ℝ) : ℂ) • (1 : Op N) := by
        intro p
        have hp := pair_core (basisVec (e p.1.1)) (basisVec (e p.1.2)) (basisVec_norm _)
          (basisVec_norm _) (basisVec_orth (hne p)) (|U p.1.1 p.1.2| / 4)
        have hnum : ∀ x, num N (e x) = (fock e).n x := fun x => (fock_n e x).symm
        rw [numV_basisVec, numV_basisVec, hnum, hnum] at hp
        calc _ = (-2 * ((|U p.1.1 p.1.2| / 4 : ℝ) : ℂ)) •
              (qop 1 (basisVec (e p.1.1)) (basisVec (e p.1.2)) *
                qop (-1) (basisVec (e p.1.1)) (basisVec (e p.1.2)) +
              qop (-1) (basisVec (e p.1.1)) (basisVec (e p.1.2)) *
                qop 1 (basisVec (e p.1.1)) (basisVec (e p.1.2))) := by module
          _ = _ := hp
          _ = _ := by push_cast; module
      unfold Vint
      rw [← Equiv.sum_comp eK, Fintype.sum_prod_type]
      simp only [U', r, s, Equiv.symm_apply_apply, Fin.sum_univ_two, Fin.isValue, if_true,
        show ((1 : Fin 2) = 0) = False by decide, if_false, QOp.op, QOp.sign, qp, qm,
        Bool.false_eq_true, qop_adj, qop_adj']
      rw [← Finset.sum_neg_distrib]
      simp only [hsite, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_smul]
      rw [sum_VP inA (fun i j => ((|U i j| : ℝ) : ℂ) • (((fock e).n i - (1 / 2 : ℂ) • 1) *
        ((fock e).n j - (1 / 2 : ℂ) • 1)))]
      rw [hc]
      push_cast
      rfl
    rw [hL, show d.H = H0 0 (Bm e inA t) + Vint U' r s from rfl, hH0, hV]
    abel
  have hField : (Uop e fl)ᴴ * stagField e inA * Uop e fl = totalNum N + (c' : ℂ) • 1 := by
    rw [← phi_apply]
    have h1 : phi e fl (stagField e inA) =
        ∑ i, ((fock e).n i - (if inA i = true then (0 : Op N) else 1)) := by
      unfold stagField
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, show numAt e i = (fock e).n i from (fock_n e i).symm]
      by_cases hi : inA i = true
      · rw [if_pos hi, if_pos hi, one_smul, phi_n_keep e fl i (hkeep i hi), sub_zero]
      · have hi' : inA i = false := by simpa using hi
        rw [if_neg hi, if_neg hi, phi_n_flip e fl i (hflip i hi'), neg_one_smul, neg_sub]
    have h2 : totalNum N = ∑ i, (fock e).n i := by
      unfold totalNum
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl (fun i _ => (fock_n e i).symm)
    have h3 : ∑ i : S, (if inA i = true then (0 : Op N) else 1) =
        ((Finset.univ.filter (fun i => inA i = false)).card : ℂ) • (1 : Op N) := by
      rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : inA i = true
      · rw [if_pos hi, if_neg (by simp [hi])]
      · rw [if_neg hi, if_pos (by simpa using hi)]
    rw [h1, h2, Finset.sum_sub_distrib, h3, hc']
    push_cast
    rw [neg_smul, sub_eq_add_neg]
  refine ⟨⟨Uop e fl, Uop_implements e fl, d, rfl, c, c', hHam, hField⟩, ?_⟩
  -- zeros
  intro β hβ h hz
  have hU1 : Uop e fl * (Uop e fl)ᴴ = 1 := Uop_mul_adj e fl
  have hU2 : (Uop e fl)ᴴ * Uop e fl = 1 := adj_mul_Uop e fl
  have hUunit : IsUnit (Uop e fl) := ⟨⟨Uop e fl, (Uop e fl)ᴴ, hU1, hU2⟩, rfl⟩
  have hback : ∀ X Y : Op N, (Uop e fl)ᴴ * X * Uop e fl = Y → X = Uop e fl * Y * (Uop e fl)ᴴ := by
    intro X Y hXY
    rw [← hXY]
    calc X = (Uop e fl * (Uop e fl)ᴴ) * X * (Uop e fl * (Uop e fl)ᴴ) := by rw [hU1, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hH := hback _ _ hHam
  have hZ := hback _ _ hField
  have hsum : -(β : ℂ) • (hubbardSpinless e inA t U + h • stagField e inA) =
      Uop e fl * (-(β : ℂ) • (d.H + h • totalNum N) +
        (-(β : ℂ) * ((c : ℂ) + h * c')) • (1 : Op N)) * (Uop e fl)⁻¹ := by
    rw [Matrix.inv_eq_right_inv hU1, hH, hZ]
    have e1 : Uop e fl * (d.H + (c : ℂ) • 1) * (Uop e fl)ᴴ +
        h • (Uop e fl * (totalNum N + (c' : ℂ) • 1) * (Uop e fl)ᴴ) =
        Uop e fl * ((d.H + (c : ℂ) • 1) + h • (totalNum N + (c' : ℂ) • 1)) * (Uop e fl)ᴴ := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [e1, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    module
  have hscal : ∀ μ : ℂ, NormedSpace.exp (μ • (1 : Op N)) = Complex.exp μ • (1 : Op N) := by
    intro μ
    have h1 : μ • (1 : Op N) = Matrix.diagonal (fun _ => μ) := by
      ext i j
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [h1, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have key : partitionFn β (hubbardSpinless e inA t U) (stagField e inA) h =
      Complex.exp (-(β : ℂ) * ((c : ℂ) + h * c')) * partitionFn β d.H (totalNum N) h := by
    unfold partitionFn
    rw [hsum, Matrix.exp_conj _ _ hUunit, Matrix.trace_mul_cycle, Matrix.inv_eq_right_inv hU1, hU2,
      one_mul, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), hscal,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [key] at hz
  have hz' : partitionFn β d.H (totalNum N) h = 0 := by
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact absurd h1 (Complex.exp_ne_zero _)
    · exact h1
  exact (theorem_2 d β hβ).2 rfl h hz'
