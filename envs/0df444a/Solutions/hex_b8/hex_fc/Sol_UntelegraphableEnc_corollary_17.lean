-- Prove2me | solution 1 for UntelegraphableEnc.corollary_17
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:23:53.759244+00:00
-- url     : https://prove2.me/submissions/150bdcc7-9656-4c8b-9539-37410a0fe3c4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_1c.hex_cf.Thm_UntelegraphableEnc_proposition_16

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace W81p

noncomputable section

open QAdvFew.PoQOracle.Supplement
open UntelegraphableEnc

variable {D : ℕ}

lemma integrable_of_cont {f : Matrix.unitaryGroup (Fin D) ℂ → ℝ} (hf : Continuous f) :
    Integrable f (haarU (Fin D)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- entry of a unitary -/

lemma piKron_mul' {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} [∀ j, Fintype (κ j)]
    (A B : (j : J) → Matrix (κ j) (κ j) ℂ) :
    piKron A * piKron B = piKron (fun j => A j * B j) := by
  ext x z
  simp only [piKron, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]


lemma trace_piKron' {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} [∀ j, Fintype (κ j)]
    (A : (j : J) → Matrix (κ j) (κ j) ℂ) :
    (piKron A).trace = ∏ j, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag, piKron]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]


lemma trace_rank1 {n : ℕ} (P W : Matrix (Fin n) (Fin n) ℂ) (x0 : Fin n) :
    (P * (W * Matrix.single x0 x0 1 * star W)).trace =
      star (fun a => W a x0) ⬝ᵥ (P *ᵥ (fun a => W a x0)) := by
  have h0 : W * Matrix.single x0 x0 1 = Matrix.of (fun b j => if j = x0 then W b x0 else 0) := by
    ext b j
    rw [Matrix.mul_apply, Finset.sum_eq_single x0]
    · by_cases h : j = x0
      · subst h; simp [Matrix.single_apply]
      · simp [Matrix.single_apply, h, Ne.symm h]
    · intro i _ hi; simp [Matrix.single_apply, Ne.symm hi]
    · simp
  have h1 : W * Matrix.single x0 x0 1 * star W = Matrix.of (fun b a => W b x0 * star (W a x0)) := by
    rw [h0]
    ext b a
    simp [Matrix.mul_apply, Matrix.star_apply]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))


lemma int_abs_le_sqrt {f : Matrix.unitaryGroup (Fin D) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, |f U| ∂(haarU (Fin D)) ≤ Real.sqrt (∫ U, f U ^ 2 ∂(haarU (Fin D))) := by
  set c := ∫ U, |f U| ∂(haarU (Fin D)) with hc
  have hc0 : 0 ≤ c := integral_nonneg (fun U => abs_nonneg _)
  have h0 : 0 ≤ ∫ U, (|f U| - c) ^ 2 ∂(haarU (Fin D)) := integral_nonneg (fun U => sq_nonneg _)
  have hexp : ∀ U, (|f U| - c) ^ 2 = f U ^ 2 + (-2 * c) * |f U| + c ^ 2 := by
    intro U; rw [sub_sq, sq_abs]; ring
  simp only [hexp] at h0
  rw [integral_add (by apply integrable_of_cont; fun_prop) (integrable_const _),
    integral_add (by apply integrable_of_cont; fun_prop) (by apply integrable_of_cont; fun_prop),
    integral_const_mul, integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, one_mul] at h0
  rw [← hc] at h0
  apply Real.le_sqrt_of_sq_le
  nlinarith



lemma two_outcome_bound (c0 c1 q0 q1 : ℂ) (h0 : 0 ≤ q0) (h1 : 0 ≤ q1) (hs : q0 + q1 = 1) :
    (c0 * q0).re + (c1 * q1).re ≤ max c0.re c1.re := by
  obtain ⟨h0r, h0i⟩ := Complex.nonneg_iff.mp h0
  obtain ⟨h1r, h1i⟩ := Complex.nonneg_iff.mp h1
  have hsr := congrArg Complex.re hs
  simp only [Complex.add_re, Complex.one_re] at hsr
  simp only [Complex.mul_re, ← h0i, ← h1i, mul_zero, sub_zero]
  calc c0.re * q0.re + c1.re * q1.re
      ≤ max c0.re c1.re * q0.re + max c0.re c1.re * q1.re :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h0r)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h1r)
    _ = max c0.re c1.re := by rw [← mul_add, hsr, mul_one]


lemma max_eq_half (a b : ℝ) : max a b = (a + b) / 2 + |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring



lemma q_nonneg {b : Fin 1 → ℕ} (Pm : (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (hPm : (Pm 0).PosSemidef) (W : (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (x : RecvSpace b) :
    0 ≤ (piKron Pm * piKron (fun i => W i * Matrix.single (x i) (x i) 1 * star (W i))).trace := by
  rw [piKron_mul', trace_piKron', Fin.prod_univ_one, trace_rank1]
  exact hPm.dotProduct_mulVec_nonneg _


lemma q_sum {b : Fin 1 → ℕ} (P0 P1 : (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (hs : P0 0 + P1 0 = 1) (W : (i : Fin 1) → Matrix.unitaryGroup (Fin (b i)) ℂ)
    (x : RecvSpace b) :
    (piKron P0 * piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) * Matrix.single (x i) (x i) 1 *
        star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))).trace +
      (piKron P1 * piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) * Matrix.single (x i) (x i) 1 *
        star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))).trace = 1 := by
  rw [piKron_mul', piKron_mul', trace_piKron', trace_piKron', Fin.prod_univ_one, Fin.prod_univ_one,
    ← Matrix.trace_add, ← Matrix.add_mul, hs, Matrix.one_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  have hu : star (W 0 : Matrix (Fin (b 0)) (Fin (b 0)) ℂ) * (W 0 : Matrix (Fin (b 0)) (Fin (b 0)) ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self (W 0))
  rw [hu, Matrix.one_mul]
  simp [Matrix.trace, Matrix.single_apply]




/-! ## Tensor powers -/

lemma tensorPow_mul {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (A B : Matrix X X ℂ) :
    tensorPow t (A * B) = tensorPow t A * tensorPow t B := by
  ext x z
  simp only [tensorPow, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma tensorPow_conjTranspose {X : Type} [Fintype X] (t : ℕ) (A : Matrix X X ℂ) :
    tensorPow t Aᴴ = (tensorPow t A)ᴴ := by
  ext x y
  simp only [tensorPow, Matrix.conjTranspose_apply]
  rw [star_prod]

lemma tensorPow_diagonal {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (d : X → ℂ) :
    tensorPow t (Matrix.diagonal d) = Matrix.diagonal (fun x => ∏ j, d (x j)) := by
  ext x y
  simp only [tensorPow, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma trace_tensorPow {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (A : Matrix X X ℂ) :
    (tensorPow t A).trace = A.trace ^ t := by
  have h1 : (tensorPow t A).trace = ∑ x : Fin t → X, ∏ j, A (x j) (x j) := rfl
  have h2 : (∏ _j : Fin t, ∑ a, A a a) = ∑ x : Fin t → X, ∏ j, A (x j) (x j) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h1, ← h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

lemma trace_psd_conj_nonneg {X : Type} [Fintype X] [DecidableEq X] (P W : Matrix X X ℂ)
    (hP : P.PosSemidef) (lam : X → ℝ) (hlam : ∀ x, 0 ≤ lam x) :
    0 ≤ (P * (W * Matrix.diagonal (fun x => (lam x : ℂ)) * Wᴴ)).trace := by
  have h1 : (P * (W * Matrix.diagonal (fun x => (lam x : ℂ)) * Wᴴ)).trace =
      (Wᴴ * P * W * Matrix.diagonal (fun x => (lam x : ℂ))).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (hP.conjTranspose_mul_mul_same W).diag_nonneg (by exact_mod_cast hlam x)

/-! ## The plaintext states of `Q_{r,n}` -/

lemma card_block (r n : ℕ) (hr : 1 ≤ r) (m : Fin n) :
    Fintype.card {j : Fin (r * n) // (j : ℕ) / r = (m : ℕ)} = r := by
  have hm := m.2
  have e : {j : Fin (r * n) // (j : ℕ) / r = (m : ℕ)} ≃ Fin r :=
    { toFun := fun j => ⟨(j.1 : ℕ) % r, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨⟨r * m + i, by
          have : r * (m + 1) ≤ r * n := Nat.mul_le_mul_left r (by omega)
          have := i.2; nlinarith⟩, by
          show (r * (m : ℕ) + i) / r = m
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]⟩
      left_inv := fun j => by
        apply Subtype.ext; apply Fin.ext
        show r * (m : ℕ) + (j.1 : ℕ) % r = j.1
        have := Nat.div_add_mod (j.1 : ℕ) r
        rw [j.2] at this; exact this
      right_inv := fun i => by
        apply Fin.ext
        show (r * (m : ℕ) + i) % r = i
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2] }
  rw [Fintype.card_congr e, Fintype.card_fin]

def projM (r n : ℕ) (m : Fin n) : Matrix (Fin (r * n)) (Fin (r * n)) ℂ :=
  Matrix.diagonal (fun j => if (j : ℕ) / r = (m : ℕ) then 1 else 0)

lemma haarSigma_eq_smul (r n : ℕ) (m : Fin n) :
    haarSigma r n m = ((r : ℂ))⁻¹ • projM r n m := by
  ext a b
  simp only [haarSigma, projM, Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma projM_herm (r n : ℕ) (m : Fin n) : (projM r n m)ᴴ = projM r n m := by
  rw [projM, Matrix.diagonal_conjTranspose]
  congr 1; funext j; simp only [Pi.star_apply]; split_ifs <;> simp

lemma projM_idem (r n : ℕ) (m : Fin n) : projM r n m * projM r n m = projM r n m := by
  rw [projM, Matrix.diagonal_mul_diagonal]
  congr 1; funext j; split_ifs <;> simp

lemma projM_rank (r n : ℕ) (hr : 1 ≤ r) (m : Fin n) : (projM r n m).rank = r := by
  rw [projM, Matrix.rank_diagonal]
  have e : {i : Fin (r * n) // (if (i : ℕ) / r = (m : ℕ) then (1 : ℂ) else 0) ≠ 0} ≃
      {j : Fin (r * n) // (j : ℕ) / r = (m : ℕ)} :=
    Equiv.subtypeEquivRight (fun j => by split_ifs with h <;> simp [h])
  rw [Fintype.card_congr e, card_block r n hr m]

lemma haarSigma_diag (r n : ℕ) (m : Fin n) :
    haarSigma r n m = Matrix.diagonal (fun j : Fin (r * n) =>
      (((if (j : ℕ) / r = (m : ℕ) then (r : ℝ)⁻¹ else 0 : ℝ)) : ℂ)) := by
  rw [haarSigma]; congr 1; funext j; split_ifs <;> simp

lemma trace_haarSigma (r n : ℕ) (hr : 1 ≤ r) (m : Fin n) : (haarSigma r n m).trace = 1 := by
  rw [haarSigma, Matrix.trace_diagonal, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hc := card_block r n hr m
  rw [Fintype.card_subtype] at hc
  rw [hc]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  field_simp


lemma tr_nonneg (r n t : ℕ) (P : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ)
    (hP : P.PosSemidef) (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) (m : Fin n) :
    0 ≤ (P * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
      star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace := by
  rw [tensorPow_mul, tensorPow_mul, haarSigma_diag, tensorPow_diagonal, Matrix.star_eq_conjTranspose,
    tensorPow_conjTranspose]
  have h : (fun x : Fin t → Fin (r * n) => ∏ j, (((if ((x j : Fin (r * n)) : ℕ) / r = (m : ℕ)
      then (r : ℝ)⁻¹ else 0 : ℝ)) : ℂ)) =
      fun x => ((∏ j, (if ((x j : Fin (r * n)) : ℕ) / r = (m : ℕ) then (r : ℝ)⁻¹ else 0) : ℝ) : ℂ) := by
    funext x; push_cast; rfl
  rw [h]
  refine trace_psd_conj_nonneg P _ hP _ (fun x => Finset.prod_nonneg (fun j _ => ?_))
  split_ifs
  · positivity
  · exact le_refl 0

lemma tr_sum_one (r n t : ℕ) (hr : 1 ≤ r) {X : Type} [Fintype X]
    (P : X → Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) (hPs : ∑ x, P x = 1)
    (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) (m : Fin n) :
    ∑ x, (P x * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
      star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re = 1 := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hPs, Matrix.one_mul, trace_tensorPow,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hu : star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self U)
  rw [hu, Matrix.one_mul, trace_haarSigma r n hr m]
  simp


lemma q_sum_M0 {b : Fin 1 → ℕ} {M : Type} (M0 : Finset M)
    (Pm : M → (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (hs : ∑ m ∈ M0, Pm m 0 = 1) (W : (i : Fin 1) → Matrix.unitaryGroup (Fin (b i)) ℂ)
    (x : RecvSpace b) :
    ∑ m ∈ M0, (piKron (Pm m) * piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) *
        Matrix.single (x i) (x i) 1 * star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))).trace = 1 := by
  simp only [piKron_mul', trace_piKron', Fin.prod_univ_one]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hs, Matrix.one_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  have hu : star (W 0 : Matrix (Fin (b 0)) (Fin (b 0)) ℂ) * (W 0 : Matrix (Fin (b 0)) (Fin (b 0)) ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self (W 0))
  rw [hu, Matrix.one_mul]
  simp [Matrix.trace, Matrix.single_apply]


lemma prob_le_one (r n N : ℕ) (hr : 1 ≤ r) (A : AttackData (haarQECM r n) 1 1)
    (hA : IsCloningAttack N measChannels A) : cloningProb A ≤ 1 := by
  obtain ⟨-, hpovm, -, -, hF⟩ := hA
  obtain ⟨P', W, hP', hΦ⟩ := hF
  let P'' : RecvSpace A.b → Matrix (Fin 1 → Fin (r * n)) (Fin 1 → Fin (r * n)) ℂ := fun x => P' x
  have hP''1 : ∀ x, (P'' x).PosSemidef := fun x => hP'.1 x
  have hP''2 : ∑ x, P'' x = 1 := hP'.2
  have hterm : ∀ (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) (m : (haarQECM r n).M), m ∈ A.M0 →
      ((piKron (fun i => A.P i U m) * A.Φ (tensorPow 1 ((haarQECM r n).σ U m))).trace).re ≤ 1 := by
    intro U m hm
    rw [hΦ]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_sum]
    have hc : ∀ x, 0 ≤ (P' x * tensorPow 1 ((haarQECM r n).σ U m)).trace := fun x =>
      tr_nonneg r n 1 (P'' x) (hP''1 x) U m
    have hs1 : ∑ x, (P' x * tensorPow 1 ((haarQECM r n).σ U m)).trace.re = 1 :=
      tr_sum_one r n 1 hr P'' hP''2 U m
    rw [← hs1]
    apply Finset.sum_le_sum
    intro x _
    set c := (P' x * tensorPow 1 ((haarQECM r n).σ U m)).trace with hcdef
    set q := (piKron (fun i => A.P i U m) * piKron (fun i => (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ) *
        Matrix.single (x i) (x i) 1 * star (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ))).trace with hqdef
    have hq0 : 0 ≤ q := q_nonneg _ ((hpovm 0 U).1 m hm) _ x
    have hqs := q_sum_M0 A.M0 (fun m i => A.P i U m) (hpovm 0 U).2 W x
    have hq1 : q.re ≤ 1 := by
      have hre := congrArg Complex.re hqs
      rw [Complex.re_sum] at hre
      have hnn : ∀ m' ∈ A.M0, 0 ≤ ((piKron (fun i => A.P i U m') *
          piKron (fun i => (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ) *
          Matrix.single (x i) (x i) 1 * star (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ))).trace).re :=
        fun m' hm' => (Complex.nonneg_iff.mp (q_nonneg _ ((hpovm 0 U).1 m' hm') _ x)).1
      have := Finset.single_le_sum hnn hm
      simp only [Complex.one_re] at hre
      linarith
    obtain ⟨hcr, hci⟩ := Complex.nonneg_iff.mp (hc x)
    obtain ⟨hqr, hqi⟩ := Complex.nonneg_iff.mp hq0
    rw [Complex.mul_re, ← hci, zero_mul, sub_zero]
    nlinarith
  have hpt : ∀ U : Matrix.unitaryGroup (Fin (r * n)) ℂ,
      ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
        ((piKron (fun i => A.P i U m) * A.Φ (tensorPow 1 ((haarQECM r n).σ U m))).trace).re) ≤ 1 := by
    intro U
    have hle : ∑ m ∈ A.M0, ((piKron (fun i => A.P i U m) *
        A.Φ (tensorPow 1 ((haarQECM r n).σ U m))).trace).re ≤ A.M0.card := by
      have := Finset.sum_le_sum (fun m hm => hterm U m hm)
      simpa using this
    rcases Nat.eq_zero_or_pos A.M0.card with h0 | hpos
    · rw [h0]; simp
    · have hcpos : (0 : ℝ) < A.M0.card := by exact_mod_cast hpos
      calc ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
            ((piKron (fun i => A.P i U m) * A.Φ (tensorPow 1 ((haarQECM r n).σ U m))).trace).re)
          ≤ (A.M0.card : ℝ)⁻¹ * A.M0.card := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hcpos)
  show ∫ U : Matrix.unitaryGroup (Fin (r * n)) ℂ, ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
      ((piKron (fun i => A.P i U m) * A.Φ (tensorPow 1 ((haarQECM r n).σ U m))).trace).re)
      ∂(haarU (Fin (r * n))) ≤ 1
  by_cases hint : Integrable (fun U : Matrix.unitaryGroup (Fin (r * n)) ℂ =>
      ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
        ((piKron (fun i => A.P i U m) * A.Φ (tensorPow 1 ((haarQECM r n).σ U m))).trace).re))
      (haarU (Fin (r * n)))
  · refine (integral_mono hint (integrable_const 1) hpt).trans ?_
    simp
  · rw [integral_undef hint]; norm_num


/-- The `n`-message telegraphing attack obtained from the pairwise distinguishing attack: same
measurement and guesses, message set all of `[n]`. -/
noncomputable def nAttack (r n : ℕ) (m0 m1 : Fin n) : AttackData (haarQECM r n) 1 1 :=
  { pairwiseAttack r n m0 m1 with M0 := Finset.univ }

lemma pw_zero (r n : ℕ) (m0 m1 : Fin n) (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) (m : Fin n)
    (hm : m ∉ ({m0, m1} : Finset (Fin n))) : pairwisePOVM r n m0 m1 U m = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  simp [pairwisePOVM, hm.1, hm.2]

lemma nAttack_valid (r n : ℕ) (m0 m1 : Fin n) (h01 : m0 ≠ m1)
    (hpw : IsCloningAttack 2 measChannels (pairwiseAttack r n m0 m1)) :
    IsCloningAttack n measChannels (nAttack r n m0 m1) := by
  obtain ⟨-, hpovm, hmeas, hchan, hF⟩ := hpw
  refine ⟨?_, ?_, ?_, hchan, hF⟩
  · show (Finset.univ : Finset (Fin n)).card = n
    simp
  · intro i k
    have h2 := hpovm i k
    refine ⟨fun m _ => ?_, ?_⟩
    · by_cases hm : m ∈ ({m0, m1} : Finset (Fin n))
      · exact h2.1 m hm
      · show (pairwisePOVM r n m0 m1 k m).PosSemidef
        rw [pw_zero r n m0 m1 k m hm]
        exact Matrix.PosSemidef.zero
    · show ∑ m ∈ (Finset.univ : Finset (Fin n)), pairwisePOVM r n m0 m1 k m = 1
      rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Fin n)))
        (fun m _ hm => pw_zero r n m0 m1 k m hm)]
      exact h2.2
  · intro i m _ a c
    by_cases hm : m ∈ ({m0, m1} : Finset (Fin n))
    · exact hmeas i m hm a c
    · show Measurable fun k => pairwisePOVM r n m0 m1 k m a c
      simp only [pw_zero r n m0 m1 _ m hm]
      exact measurable_const

lemma nAttack_prob (r n : ℕ) (hn : 2 ≤ n) (m0 m1 : Fin n) (h01 : m0 ≠ m1) :
    cloningProb (nAttack r n m0 m1) = (2 / n) * cloningProb (pairwiseAttack r n m0 m1) := by
  unfold cloningProb
  rw [← integral_const_mul]
  congr 1
  funext U
  show ((Finset.univ : Finset (Fin n)).card : ℝ)⁻¹ * ∑ m ∈ (Finset.univ : Finset (Fin n)),
      ((piKron (fun _ => pairwisePOVM r n m0 m1 U m) *
        compBasisMeas (Fin 1 → Fin (r * n)) (tensorPow 1 ((haarQECM r n).σ U m))).trace).re =
    2 / n * ((({m0, m1} : Finset (Fin n)).card : ℝ)⁻¹ * ∑ m ∈ ({m0, m1} : Finset (Fin n)),
      ((piKron (fun _ => pairwisePOVM r n m0 m1 U m) *
        compBasisMeas (Fin 1 → Fin (r * n)) (tensorPow 1 ((haarQECM r n).σ U m))).trace).re)
  rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Fin n)))]
  · rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair h01]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    norm_num
  · intro m _ hm
    rw [pw_zero r n m0 m1 U m hm]
    have : piKron (fun _ : Fin 1 => (0 : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)) = 0 := by
      ext x y; simp [piKron]
    rw [this, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

end

end W81p

open UntelegraphableEnc in
theorem solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ r n : ℕ, 1 ≤ r → 2 ≤ n →
    1 / (n : ℝ) + 1 / (n * Real.sqrt (Real.pi * r)) - C / (n * (r : ℝ) ^ (3 / 2 : ℝ)) ≤
      cloningValue (haarQECM r n) n 1 1 measChannels := by
  obtain ⟨C, hC⟩ := (proposition_16).2
  have hC0 : 0 ≤ C := by
    have h := hC 1 2 0 1 le_rfl (by decide)
    have : (0 : ℝ) ≤ C / (1 : ℝ) ^ (3 / 2 : ℝ) := (abs_nonneg _).trans (by exact_mod_cast h)
    simpa using this
  refine ⟨2 * C, by positivity, fun r n hr hn => ?_⟩
  set m0 : Fin n := ⟨0, by omega⟩ with hm0
  set m1 : Fin n := ⟨1, by omega⟩ with hm1
  have h01 : m0 ≠ m1 := by simp [hm0, hm1, Fin.ext_iff]
  have hpw := (proposition_16).1 r n m0 m1 hr h01
  have hval := hC r n m0 m1 hr h01
  have hvalid := W81p.nAttack_valid r n m0 m1 h01 hpw.1
  have hbdd : BddAbove (Set.range (fun A : {A : AttackData (haarQECM r n) 1 1 //
      IsCloningAttack n measChannels A} => cloningProb A.1)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨A, rfl⟩
    exact W81p.prob_le_one r n n hr A.1 A.2
  have hle : cloningProb (W81p.nAttack r n m0 m1) ≤ cloningValue (haarQECM r n) n 1 1 measChannels :=
    le_ciSup hbdd ⟨W81p.nAttack r n m0 m1, hvalid⟩
  rw [W81p.nAttack_prob r n hn m0 m1 h01] at hle
  have hlow := (abs_le.mp hval).1
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : 0 < Real.sqrt (Real.pi * r) := Real.sqrt_pos.mpr (by positivity)
  have hr32 : 0 < (r : ℝ) ^ (3 / 2 : ℝ) := by positivity
  calc 1 / (n : ℝ) + 1 / (n * Real.sqrt (Real.pi * r)) - 2 * C / (n * (r : ℝ) ^ (3 / 2 : ℝ))
      = 2 / n * (1 / 2 + 1 / (2 * Real.sqrt (Real.pi * r)) - C / (r : ℝ) ^ (3 / 2 : ℝ)) := by
        field_simp
    _ ≤ 2 / n * cloningProb (pairwiseAttack r n m0 m1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ cloningValue (haarQECM r n) n 1 1 measChannels := hle
