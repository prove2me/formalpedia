-- Prove2me | solution 1 for FermiLeeYang.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:27:30.064559+00:00
-- url     : https://prove2.me/submissions/24d7309e-0c7b-4c9e-8188-2c8974415000

import Definitions.hex_6a.hex_34.Def_FermiLeeYang_LYHam

set_option autoImplicit false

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

open A8Eq3 in
/-- **Eq. (3)** (with Eq. (4)). (i) For every orthonormal pair `(v, w)` and coupling `U`, the two terms of
Eq. (2c) with `(r, s) = (q⁺_{v,w}, q⁻_{v,w})` and `(q⁻_{v,w}, q⁺_{v,w})` and equal couplings `U` add up
to `−2U(q⁺q⁻ + q⁻q⁺) = −4U(n(v) − ½)(n(w) − ½) − U`. (ii) Hence for all real `U_ij` the attractive
interaction `−Σ_{i<j} |U_ij|(n_i − ½)(n_j − ½)` of Eq. (4) is an interaction of the form (2c) with
nonnegative couplings plus a real multiple of the identity (arXiv:2609.23942v2, Eqs. (3)–(4), p. 2). -/
theorem solution {N : ℕ} (v w : Fin N → ℂ) (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) (U : ℝ) :
    (Vint ![U, U] ![⟨true, v, w, hv, hw, hvw⟩, ⟨false, v, w, hv, hw, hvw⟩]
        ![⟨false, v, w, hv, hw, hvw⟩, ⟨true, v, w, hv, hw, hvw⟩] =
      (-2 * (U : ℂ)) • (qop 1 v w * qop (-1) v w + qop (-1) v w * qop 1 v w)) ∧
    ((-2 * (U : ℂ)) • (qop 1 v w * qop (-1) v w + qop (-1) v w * qop 1 v w) =
      (-4 * (U : ℂ)) • ((numV v - (1 / 2 : ℂ) • 1) * (numV w - (1 / 2 : ℂ) • 1)) - (U : ℂ) • 1) ∧
    (∀ Uij : Fin N → Fin N → ℝ, ∃ (K : ℕ) (U' : Fin K → ℝ) (r s : Fin K → QOp N) (c : ℝ),
      (∀ k, 0 ≤ U' k) ∧
      -(∑ i, ∑ j, if i < j then
          ((|Uij i j| : ℝ) : ℂ) • ((num N i - (1 / 2 : ℂ) • 1) * (num N j - (1 / 2 : ℂ) • 1))
        else 0) = Vint U' r s + (c : ℂ) • 1) := by
  refine ⟨vint_pair v w hv hw hvw U, pair_core v w hv hw hvw U, ?_⟩
  intro Uij
  classical
  let P := {p : Fin N × Fin N // p.1 < p.2}
  let e : Fin (Fintype.card (P × Bool)) ≃ P × Bool := (Fintype.equivFin (P × Bool)).symm
  let u : P → ℝ := fun p => |Uij p.1.1 p.1.2| / 4
  refine ⟨Fintype.card (P × Bool), fun k => u (e k).1, fun k => mkQ (e k).2 (e k).1,
    fun k => mkQ (!(e k).2) (e k).1, ∑ p : P, u p, fun k => by positivity, ?_⟩
  -- the interaction, grouped by pairs
  have hV : Vint (fun k => u (e k).1) (fun k => mkQ (e k).2 (e k).1)
      (fun k => mkQ (!(e k).2) (e k).1) =
      ∑ p : P, ((-4 * (u p : ℂ)) • ((num N p.1.1 - (1 / 2 : ℂ) • 1) *
        (num N p.1.2 - (1 / 2 : ℂ) • 1)) - (u p : ℂ) • 1) := by
    have hp : ∀ p : P, Vint ![u p, u p] ![mkQ true p, mkQ false p] ![mkQ false p, mkQ true p] =
        (-4 * (u p : ℂ)) • ((num N p.1.1 - (1 / 2 : ℂ) • 1) *
          (num N p.1.2 - (1 / 2 : ℂ) • 1)) - (u p : ℂ) • 1 := by
      intro p
      have h1 := vint_pair (basisVec p.1.1) (basisVec p.1.2) (basisVec_norm _) (basisVec_norm _)
        (basisVec_orth (ne_of_lt p.2)) (u p)
      have h2 := pair_core (basisVec p.1.1) (basisVec p.1.2) (basisVec_norm _) (basisVec_norm _)
        (basisVec_orth (ne_of_lt p.2)) (u p)
      rw [numV_basisVec, numV_basisVec] at h2
      exact h1.trans h2
    rw [← Finset.sum_congr rfl (fun p _ => hp p)]
    simp only [Vint, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [Equiv.sum_comp e (fun x : P × Bool => ((u x.1 : ℝ) : ℂ) •
      ((mkQ x.2 x.1).op * (mkQ (!x.2) x.1).op + ((mkQ (!x.2) x.1).op)ᴴ * ((mkQ x.2 x.1).op)ᴴ))]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Fintype.sum_bool]
    rfl
  rw [hV, sum_lt_eq, Finset.sum_sub_distrib, ← Finset.sum_smul]
  push_cast
  rw [sub_add_cancel, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [u]
  push_cast
  rw [← neg_smul]
  congr 1
  ring
