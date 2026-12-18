-- Prove2me | solution 1 for FermiLindbladLearn.proposition_5_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:34:00.953259+00:00
-- url     : https://prove2.me/submissions/1c2c1e64-05f6-4214-bd63-5d4251d77653

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators Matrix ComplexOrder
open FermiLindbladLearn FermiCap.Gaussian LindbladTolerant.Testing

namespace Maj

/-! ### Pauli strings -/

lemma ps_mul {n : ℕ} (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString σ * pauliString τ = pauliString (fun k => σ k * τ k) := by
  ext x z
  simp only [pauliString, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k b => σ k (x k) b * τ k b (z k))).symm

lemma ps_one {n : ℕ} : pauliString (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x z
  simp only [pauliString, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ z k := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma ps_smul {n : ℕ} (c : Fin n → ℂ) (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString (fun k => c k • σ k) = (∏ k, c k) • pauliString σ := by
  ext x z
  simp only [pauliString, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma ps_conjTranspose {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliString σ)ᴴ = pauliString (fun k => (σ k)ᴴ) := by
  ext x z
  simp only [pauliString, Matrix.conjTranspose_apply, star_prod]

/-! ### Single-qubit Pauli algebra -/

lemma X_herm : pauliXᴴ = pauliX := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX]
lemma Y_herm : pauliYᴴ = pauliY := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY]
lemma Z_herm : pauliZᴴ = pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]
lemma X_sq : pauliX * pauliX = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
lemma Y_sq : pauliY * pauliY = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
lemma Z_sq : pauliZ * pauliZ = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma XZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma YZ : pauliY * pauliZ = -(pauliZ * pauliY) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma XY : pauliX * pauliY = -(pauliY * pauliX) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]


/-! ### Jordan–Wigner Majoranas -/

/-- The site factor of `γ_p` at site `k`. -/
noncomputable def sig (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k.val < p.val / 2 then pauliZ
  else if k.val = p.val / 2 then (if p.val % 2 = 0 then pauliX else pauliY) else 1

lemma maj_eq (n : ℕ) (p : Fin (2 * n)) : majorana n p = pauliString (sig n p) := rfl

lemma sig_herm (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : (sig n p k)ᴴ = sig n p k := by
  unfold sig
  split_ifs <;> simp [X_herm, Y_herm, Z_herm]

lemma sig_sq (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : sig n p k * sig n p k = 1 := by
  unfold sig
  split_ifs <;> simp [X_sq, Y_sq, Z_sq]

lemma maj_herm (n : ℕ) (p : Fin (2 * n)) : (majorana n p)ᴴ = majorana n p := by
  rw [maj_eq, ps_conjTranspose]
  simp only [sig_herm]

lemma maj_sq (n : ℕ) (p : Fin (2 * n)) : majorana n p * majorana n p = 1 := by
  rw [maj_eq, ps_mul]
  simp only [sig_sq]
  exact ps_one

lemma sig_anti (n : ℕ) (p q : Fin (2 * n)) (hpq : p.val < q.val) (k : Fin n) :
    sig n p k * sig n q k =
      (if k.val = p.val / 2 then (-1 : ℂ) else 1) • (sig n q k * sig n p k) := by
  unfold sig
  by_cases h1 : k.val < p.val / 2
  · have h2 : k.val < q.val / 2 := by omega
    have h3 : k.val ≠ p.val / 2 := by omega
    simp [h1, h2, h3]
  · by_cases h3 : k.val = p.val / 2
    · rw [if_neg h1, if_pos h3, if_pos h3]
      by_cases h4 : k.val < q.val / 2
      · rw [if_pos h4]
        split_ifs <;> simp [XZ, YZ]
      · have h5 : k.val = q.val / 2 := by omega
        have hp : p.val % 2 = 0 := by omega
        have hq : ¬ (q.val % 2 = 0) := by omega
        rw [if_neg h4, if_pos h5, if_pos hp, if_neg hq]
        simp [XY]
    · rw [if_neg h1, if_neg h3, if_neg h3]
      simp

lemma maj_anti (n : ℕ) (p q : Fin (2 * n)) (hpq : p ≠ q) :
    majorana n p * majorana n q = -(majorana n q * majorana n p) := by
  have key : ∀ p q : Fin (2 * n), p.val < q.val →
      majorana n p * majorana n q = -(majorana n q * majorana n p) := by
    intro p q h
    rw [maj_eq, maj_eq, ps_mul, ps_mul]
    simp only [sig_anti n p q h]
    rw [ps_smul]
    have : ∏ k : Fin n, (if k.val = p.val / 2 then (-1 : ℂ) else 1) = -1 := by
      have hk : p.val / 2 < n := by have := p.isLt; omega
      rw [Finset.prod_eq_single (⟨p.val / 2, hk⟩ : Fin n)]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h'; exact hb (Fin.ext h')
      · simp
    rw [this, neg_one_smul]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with h | h
  · exact key p q h
  · rw [key q p h, neg_neg]

/-- The parity anticommutes with every Majorana. -/
lemma par_anti (n : ℕ) (p : Fin (2 * n)) :
    majorana n p * parity n = -(parity n * majorana n p) := by
  rw [maj_eq, parity, ps_mul, ps_mul]
  have hs : ∀ k : Fin n, sig n p k * pauliZ =
      (if k.val = p.val / 2 then (-1 : ℂ) else 1) • (pauliZ * sig n p k) := by
    intro k
    unfold sig
    split_ifs with h1 h2 h3 h3 <;> first | (exfalso; omega) | simp [XZ, YZ]
  simp only [hs]
  rw [ps_smul]
  have : ∏ k : Fin n, (if k.val = p.val / 2 then (-1 : ℂ) else 1) = -1 := by
    have hk : p.val / 2 < n := by have := p.isLt; omega
    rw [Finset.prod_eq_single (⟨p.val / 2, hk⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'; exact hb (Fin.ext h')
    · simp
  rw [this, neg_one_smul]

lemma par_sq (n : ℕ) : parity n * parity n = 1 := by
  rw [parity, ps_mul]
  simp only [Z_sq]
  exact ps_one


/-! ### Words in the Majoranas -/

/-- The ordered product of the Majoranas of a word. -/
noncomputable def pg (n : ℕ) (L : List (Fin (2 * n))) : Op n := (L.map (majorana n)).prod

lemma pg_cons (n : ℕ) (a : Fin (2 * n)) (L : List (Fin (2 * n))) :
    pg n (a :: L) = majorana n a * pg n L := by simp [pg]

lemma pg_append (n : ℕ) (L L' : List (Fin (2 * n))) : pg n (L ++ L') = pg n L * pg n L' := by
  simp [pg]

lemma pg_mul_gam (n : ℕ) (c : Fin (2 * n)) (W : List (Fin (2 * n))) :
    pg n W * majorana n c = ((-1 : ℂ) ^ (W.length + W.count c)) • (majorana n c * pg n W) := by
  induction W with
  | nil => simp [pg]
  | cons b W ih =>
    rw [pg_cons, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc]
    by_cases hb : b = c
    · subst hb
      rw [List.count_cons_self, List.length_cons, Matrix.mul_assoc]
      congr 1
      ring
    · rw [maj_anti n b c hb, List.count_cons_of_ne hb, List.length_cons,
        Matrix.neg_mul, smul_neg, ← neg_smul, Matrix.mul_assoc]
      congr 1
      ring

lemma pg_mul_par (n : ℕ) (W : List (Fin (2 * n))) :
    pg n W * parity n = ((-1 : ℂ) ^ W.length) • (parity n * pg n W) := by
  induction W with
  | nil => simp [pg]
  | cons b W ih =>
    rw [pg_cons, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, par_anti,
      Matrix.neg_mul, smul_neg, ← neg_smul, List.length_cons, Matrix.mul_assoc]
    congr 1
    ring

lemma pg_reverse (n : ℕ) (L : List (Fin (2 * n))) (hL : L.Nodup) :
    (L.reverse.map (majorana n)).prod = ((-1 : ℂ) ^ (L.length.choose 2)) • pg n L := by
  induction L with
  | nil => simp [pg]
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.reverse_cons, List.map_append, List.prod_append, ih hL.2]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [Matrix.smul_mul, pg_mul_gam, List.count_eq_zero_of_not_mem hL.1, add_zero, smul_smul,
      ← pg_cons, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right]
    congr 1
    ring

lemma pg_mul_rev (n : ℕ) (L : List (Fin (2 * n))) :
    pg n L * (L.reverse.map (majorana n)).prod = 1 := by
  induction L with
  | nil => simp [pg]
  | cons a L ih =>
    rw [pg_cons, List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [show majorana n a * pg n L * ((L.reverse.map (majorana n)).prod * majorana n a) =
      majorana n a * (pg n L * (L.reverse.map (majorana n)).prod) * majorana n a by
        simp only [Matrix.mul_assoc], ih, Matrix.mul_one, maj_sq]

lemma pg_herm (n : ℕ) (L : List (Fin (2 * n))) :
    (pg n L)ᴴ = (L.reverse.map (majorana n)).prod := by
  rw [pg, Matrix.conjTranspose_list_prod, List.map_map]
  have : (Matrix.conjTranspose ∘ majorana n) = majorana n := funext fun p => maj_herm n p
  rw [this, List.map_reverse]

lemma trace_zero_of_anti (n : ℕ) (M g : Op n) (hg : g * g = 1) (hMg : M * g = -(g * M)) :
    M.trace = 0 := by
  have key : M.trace = -M.trace := by
    calc M.trace = (M * g * g).trace := by rw [Matrix.mul_assoc, hg, Matrix.mul_one]
      _ = (g * (M * g)).trace := Matrix.trace_mul_comm _ _
      _ = (g * (-(g * M))).trace := by rw [hMg]
      _ = -(g * g * M).trace := by rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -M.trace := by rw [hg, Matrix.one_mul]
  have h2 : (2 : ℂ) * M.trace = 0 := by linear_combination key
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact h

lemma trace_pg_zero (n : ℕ) (W : List (Fin (2 * n))) (c : Fin (2 * n))
    (h : Odd (W.length + W.count c) ∨ Odd W.length) : (pg n W).trace = 0 := by
  rcases h with h | h
  · apply trace_zero_of_anti n _ (majorana n c) (maj_sq n c)
    rw [pg_mul_gam, h.neg_one_pow, neg_one_smul]
  · apply trace_zero_of_anti n _ (parity n) (par_sq n)
    rw [pg_mul_par, h.neg_one_pow, neg_one_smul]


/-! ### Majorana monomials -/

/-- The increasing list of the elements of `A`. -/
def LA (m : ℕ) (A : Lab m) : List (Fin (2 * m)) :=
  (List.finRange (2 * m)).filter (fun p => decide (p ∈ A))

lemma LA_nodup (m : ℕ) (A : Lab m) : (LA m A).Nodup := (List.nodup_finRange _).filter _

lemma mem_LA (m : ℕ) (A : Lab m) (c : Fin (2 * m)) : c ∈ LA m A ↔ c ∈ A := by
  simp [LA, List.mem_filter]

lemma length_LA (m : ℕ) (A : Lab m) : (LA m A).length = A.card := by
  have h1 : (LA m A).toFinset = A := by
    ext c; simp [List.mem_toFinset, mem_LA]
  rw [← List.toFinset_card_of_nodup (LA_nodup m A), h1]

lemma monomial_eq (m : ℕ) (A : Lab m) :
    monomial m (fun p => decide (p ∈ A)) = pg m (LA m A) := by
  have key : ∀ L : List (Fin (2 * m)),
      (L.map (fun p => if decide (p ∈ A) = true then majorana m p else 1)).prod =
        pg m (L.filter (fun p => decide (p ∈ A))) := by
    intro L
    induction L with
    | nil => simp [pg]
    | cons b L ih =>
      rw [List.map_cons, List.prod_cons, ih, List.filter_cons]
      by_cases hb : b ∈ A
      · simp [hb, pg_cons]
      · simp [hb]
  exact key _

lemma Gam_eq (m : ℕ) (A : Lab m) :
    Gam m A = (Complex.I ^ (A.card * (A.card - 1) / 2)) • pg m (LA m A) := by
  unfold Gam
  rw [monomial_eq]

lemma Gam_herm (m : ℕ) (A : Lab m) : (Gam m A)ᴴ = Gam m A := by
  rw [Gam_eq, Matrix.conjTranspose_smul, pg_herm, pg_reverse m _ (LA_nodup m A), smul_smul,
    length_LA, Nat.choose_two_right]
  congr 1
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
  congr 1
  ring

lemma Gam_sq (m : ℕ) (A : Lab m) : Gam m A * Gam m A = 1 := by
  calc Gam m A * Gam m A = Gam m A * (Gam m A)ᴴ := by rw [Gam_herm]
    _ = 1 := by
      rw [Gam_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pg_herm,
        pg_mul_rev, star_pow, Complex.star_def, Complex.conj_I, ← mul_pow,
        show (Complex.I * -Complex.I) = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_pow,
        one_smul]

lemma Gam_trace_ne (m : ℕ) (A B : Lab m) (hAB : A ≠ B) : (Gam m A * Gam m B).trace = 0 := by
  rw [Gam_eq, Gam_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    ← pg_append]
  obtain ⟨c, hc⟩ : ∃ c, c ∈ symmDiff A B := by
    by_contra h; push Not at h
    exact hAB (Finset.symmDiff_eq_empty.mp (Finset.eq_empty_of_forall_notMem h))
  have hcount : (LA m A ++ LA m B).count c = 1 := by
    rw [List.count_append]
    rw [Finset.mem_symmDiff] at hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [List.count_eq_one_of_mem (LA_nodup m A) ((mem_LA m A c).mpr h1),
        List.count_eq_zero_of_not_mem (fun h => h2 ((mem_LA m B c).mp h))]
    · rw [List.count_eq_zero_of_not_mem (fun h => h2 ((mem_LA m A c).mp h)),
        List.count_eq_one_of_mem (LA_nodup m B) ((mem_LA m B c).mpr h1)]
  have hlen : (LA m A ++ LA m B).length = A.card + B.card := by
    rw [List.length_append, length_LA, length_LA]
  rw [trace_pg_zero m _ c (by
    rcases Nat.even_or_odd (A.card + B.card) with he | ho
    · left; rw [hcount, hlen]; exact he.add_one
    · right; rw [hlen]; exact ho), smul_zero]


/-! ### Completeness -/

lemma card_fock (m : ℕ) : Fintype.card (Fock m) = 2 ^ m := by
  simp [Fock, Qubits]

lemma Gam_orth (m : ℕ) (A B : Lab m) :
    ∑ p : Fock m, ∑ q : Fock m, Gam m A p q * star (Gam m B p q) =
      if A = B then (2 : ℂ) ^ m else 0 := by
  have h1 : ∀ p q, star (Gam m B p q) = Gam m B q p := by
    intro p q
    have := congrFun (congrFun (Gam_herm m B) q) p
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [h1]
  have h2 : ∑ p : Fock m, ∑ q : Fock m, Gam m A p q * Gam m B q p = (Gam m A * Gam m B).trace := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h2]
  split_ifs with hAB
  · subst hAB
    rw [Gam_sq, Matrix.trace_one, card_fock]
    push_cast; ring
  · exact Gam_trace_ne m A B hAB

/-- The completeness relation in the form `Σ_A conj(Γ_A)_{pq} (Γ_A)_{p'q'} = d δ δ`. -/
lemma Gam_complete (m : ℕ) (p q p' q' : Fock m) :
    ∑ A : Lab m, star (Gam m A p q) * Gam m A p' q' =
      if p = p' ∧ q = q' then (2 : ℂ) ^ m else 0 := by
  let W : Matrix (Lab m) (Fock m × Fock m) ℂ := Matrix.of fun A pq => Gam m A pq.1 pq.2
  have hW : W * Wᴴ = ((2 : ℂ) ^ m) • (1 : Matrix (Lab m) (Lab m) ℂ) := by
    ext A B
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
    rw [Gam_orth]
    split_ifs <;> simp
  have hcard : Fintype.card (Lab m) = Fintype.card (Fock m × Fock m) := by
    rw [Fintype.card_prod, card_fock]
    simp [Lab, Fintype.card_finset]
    ring
  let e : Lab m ≃ Fock m × Fock m := Fintype.equivOfCardEq hcard
  let W' : Matrix (Fock m × Fock m) (Fock m × Fock m) ℂ := W.submatrix e.symm id
  have hW' : W' * W'ᴴ = ((2 : ℂ) ^ m) • (1 : Matrix (Fock m × Fock m) (Fock m × Fock m) ℂ) := by
    have : W' * W'ᴴ = (W * Wᴴ).submatrix e.symm e.symm := by
      simp only [W', Matrix.conjTranspose_submatrix]
      rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    rw [this, hW]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.symm.injective.eq_iff]
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h1 : (((2 : ℂ) ^ m)⁻¹ • W') * W'ᴴ = 1 := by
    rw [Matrix.smul_mul, hW', smul_smul, inv_mul_cancel₀ hd, one_smul]
  have h2 : W'ᴴ * (((2 : ℂ) ^ m)⁻¹ • W') = 1 := mul_eq_one_comm.mp h1
  have h3 : W'ᴴ * W' = ((2 : ℂ) ^ m) • (1 : Matrix (Fock m × Fock m) (Fock m × Fock m) ℂ) := by
    rw [Matrix.mul_smul] at h2
    have := congrArg (fun M => ((2 : ℂ) ^ m) • M) h2
    simp only [smul_smul, mul_inv_cancel₀ hd, one_smul] at this
    exact this
  have h4 := congrFun (congrFun h3 (p, q)) (p', q')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, W', W, Matrix.submatrix_apply, id, Matrix.of_apply] at h4
  rw [← Equiv.sum_comp e] at h4
  simp only [Equiv.symm_apply_apply] at h4
  rw [h4]
  simp only [Prod.mk.injEq]
  split_ifs <;> simp

/-- (26). -/
lemma eq26 (m : ℕ) (p q r s : Fock m) :
    ∑ A : Lab m, Gam m A p q * Gam m A r s =
      (2 : ℂ) ^ m * (if p = s then 1 else 0) * (if q = r then 1 else 0) := by
  have h := Gam_complete m q p r s
  have hs : ∀ A : Lab m, star (Gam m A q p) = Gam m A p q := by
    intro A
    have := congrFun (congrFun (Gam_herm m A) p) q
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [hs] at h
  rw [h]
  by_cases h1 : q = r <;> by_cases h2 : p = s <;> simp [h1, h2]


lemma sum_conj (m : ℕ) (X : MOp m) :
    ∑ A : Lab m, Gam m A * X * Gam m A = ((2 : ℂ) ^ m * X.trace) • (1 : MOp m) := by
  ext p s
  have e1 : (∑ A : Lab m, Gam m A * X * Gam m A) p s =
      ∑ q : Fock m, ∑ r : Fock m, X r q * ∑ A : Lab m, Gam m A p r * Gam m A q s := by
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Finset.sum_congr rfl fun A _ => by ring
  rw [e1]
  simp only [eq26]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  by_cases hps : p = s
  · simp only [hps, if_true, mul_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single q]
    · simp; ring
    · intro r _ hr; simp [hr]
    · simp
  · simp [hps]


lemma trace_pairs (m : ℕ) (M X : MOp m) :
    (M * X).trace = ∑ x : Fock m × Fock m, M x.1 x.2 * X x.2 x.1 := by
  rw [Fintype.sum_prod_type]
  simp [Matrix.trace, Matrix.mul_apply]

lemma sum_trace_trace (m : ℕ) (X Y : MOp m) :
    ∑ A : Lab m, (Gam m A * X).trace * (Gam m A * Y).trace = (2 : ℂ) ^ m * (X * Y).trace := by
  simp only [trace_pairs, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have e1 : ∀ x : Fock m × Fock m, ∑ A : Lab m, ∑ y : Fock m × Fock m,
      Gam m A x.1 x.2 * X x.2 x.1 * (Gam m A y.1 y.2 * Y y.2 y.1) =
      ∑ y : Fock m × Fock m, X x.2 x.1 * Y y.2 y.1 *
        ∑ A : Lab m, Gam m A x.1 x.2 * Gam m A y.1 y.2 := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring
  simp only [e1, eq26]
  have e2 : ∀ x : Fock m × Fock m, ∑ y : Fock m × Fock m, X x.2 x.1 * Y y.2 y.1 *
      ((2 : ℂ) ^ m * (if x.1 = y.2 then 1 else 0) * (if x.2 = y.1 then 1 else 0)) =
      (2 : ℂ) ^ m * (X x.2 x.1 * Y x.1 x.2) := by
    intro x
    rw [Finset.sum_eq_single (x.2, x.1)]
    · simp; ring
    · intro y _ hy
      by_cases h1 : x.1 = y.2
      · by_cases h2 : x.2 = y.1
        · exfalso; apply hy; ext <;> simp [h1, h2]
        · simp [h2]
      · simp [h1]
    · simp
  simp only [e2]
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => rfl)


lemma eq27 (m : ℕ) (X Y Z W : MOp m) :
    ∑ C : Lab m, ∑ D : Lab m,
      (Gam m C * X * Gam m D * Y).trace * (Gam m C * Z * Gam m D * W).trace =
        ((2 : ℂ) ^ m) ^ 2 * (X * W).trace * (Y * Z).trace := by
  rw [Finset.sum_comm]
  have h1 : ∀ D : Lab m, ∑ C : Lab m,
      (Gam m C * X * Gam m D * Y).trace * (Gam m C * Z * Gam m D * W).trace =
      (2 : ℂ) ^ m * (W * X * (Gam m D * (Y * Z) * Gam m D)).trace := by
    intro D
    have h := sum_trace_trace m (X * Gam m D * Y) (Z * Gam m D * W)
    have e : ∀ C : Lab m, Gam m C * (X * Gam m D * Y) = Gam m C * X * Gam m D * Y := by
      intro C; simp only [Matrix.mul_assoc]
    have e' : ∀ C : Lab m, Gam m C * (Z * Gam m D * W) = Gam m C * Z * Gam m D * W := by
      intro C; simp only [Matrix.mul_assoc]
    simp only [e, e'] at h
    rw [h]
    congr 1
    have e2 : X * Gam m D * Y * (Z * Gam m D * W) = (X * Gam m D * (Y * Z) * Gam m D) * W := by
      simp only [Matrix.mul_assoc]
    rw [e2, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [h1]
  rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_conj, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm W X]
  ring


/-! ### Graded commutation of monomials -/

lemma pg_mul_gam_notin (n : ℕ) (c : Fin (2 * n)) (W : List (Fin (2 * n))) (hc : c ∉ W) :
    pg n W * majorana n c = ((-1 : ℂ) ^ W.length) • (majorana n c * pg n W) := by
  rw [pg_mul_gam, List.count_eq_zero_of_not_mem hc, add_zero]

lemma pg_comm_disjoint (n : ℕ) (W V : List (Fin (2 * n))) (h : ∀ c ∈ V, c ∉ W) :
    pg n W * pg n V = ((-1 : ℂ) ^ (W.length * V.length)) • (pg n V * pg n W) := by
  induction V with
  | nil => simp [pg]
  | cons b V ih =>
    have hb : b ∉ W := h b (by simp)
    have hV : ∀ c ∈ V, c ∉ W := fun c hc => h c (by simp [hc])
    rw [pg_cons, ← Matrix.mul_assoc, pg_mul_gam_notin n b W hb, Matrix.smul_mul,
      Matrix.mul_assoc, ih hV, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pg_cons,
      List.length_cons]
    congr 1
    ring

lemma par_conj_pg (n : ℕ) (W : List (Fin (2 * n))) :
    parity n * pg n W * parity n = ((-1 : ℂ) ^ W.length) • pg n W := by
  rw [Matrix.mul_assoc, pg_mul_par, Matrix.mul_smul, ← Matrix.mul_assoc, par_sq, Matrix.one_mul]

lemma Gam_comm_disjoint (m : ℕ) (A C : Lab m) (h : Disjoint A C) :
    Gam m A * Gam m C = ((-1 : ℂ) ^ (A.card * C.card)) • (Gam m C * Gam m A) := by
  have hdis : ∀ c ∈ LA m C, c ∉ LA m A := by
    intro c hcC hcA
    rw [mem_LA] at hcC hcA
    exact Finset.disjoint_left.mp h hcA hcC
  rw [Gam_eq m A, Gam_eq m C, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pg_comm_disjoint m _ _ hdis, length_LA, length_LA, smul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul]
  congr 1
  ring

lemma par_conj_Gam (m : ℕ) (C : Lab m) :
    parityOp m * Gam m C * parityOp m = ((-1 : ℂ) ^ C.card) • Gam m C := by
  rw [Gam_eq, parityOp, Matrix.mul_smul, Matrix.smul_mul, par_conj_pg, length_LA, smul_smul,
    smul_smul, mul_comm]

lemma par_pow_sq (m : ℕ) (a : ℕ) : parityOp m ^ a * parityOp m ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, show parityOp m ^ 2 = 1 by rw [sq, parityOp, par_sq],
    one_pow]

lemma par_pow_conj_Gam (m : ℕ) (a : ℕ) (C : Lab m) :
    parityOp m ^ a * Gam m C * parityOp m ^ a = ((-1 : ℂ) ^ (a * C.card)) • Gam m C := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : parityOp m ^ (a + 1) * Gam m C * parityOp m ^ (a + 1) =
        parityOp m ^ a * (parityOp m * Gam m C * parityOp m) * parityOp m ^ a := by
      rw [show parityOp m ^ (a + 1) * Gam m C * parityOp m ^ (a + 1) =
        (parityOp m ^ a * parityOp m) * Gam m C * (parityOp m * parityOp m ^ a) by
          rw [← pow_succ, ← pow_succ']]
      simp only [Matrix.mul_assoc]
    rw [h1, par_conj_Gam, Matrix.mul_smul, Matrix.smul_mul, ih, smul_smul, ← pow_add]
    congr 1
    ring

/-- The key commutation: `Γ_A Z = (Π^{|A|} Z Π^{|A|}) Γ_A` for `Z` supported on a region disjoint
from the support of `A`. -/
lemma Gam_mul_span (m : ℕ) (e e' : Finset (Fin m)) (hdisj : Disjoint e e') (A : Lab m)
    (hA : A ⊆ Mset e) (Z : MOp m) (hZ : InAlg e' Z) :
    Gam m A * Z = (parityOp m ^ A.card * Z * parityOp m ^ A.card) * Gam m A := by
  unfold InAlg at hZ
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro a ha hc
      have h1 := hA ha
      have h2 := (hC : C ⊆ Mset e') hc
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Finset.disjoint_left.mp hdisj h1 h2
    rw [Gam_comm_disjoint m A C hAC, par_pow_conj_Gam, Matrix.smul_mul]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, hx, hy, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  | smul c x _ hx =>
    rw [Matrix.mul_smul, hx, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

lemma par_pow_conj_hom (m : ℕ) (q a : ℕ) (Y : MOp m) (hY : HasParity q Y) :
    parityOp m ^ a * Y * parityOp m ^ a = ((-1 : ℂ) ^ (a * q)) • Y := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : parityOp m ^ (a + 1) * Y * parityOp m ^ (a + 1) =
        parityOp m ^ a * (parityOp m * Y * parityOp m) * parityOp m ^ a := by
      rw [show parityOp m ^ (a + 1) * Y * parityOp m ^ (a + 1) =
        (parityOp m ^ a * parityOp m) * Y * (parityOp m * parityOp m ^ a) by
          rw [← pow_succ, ← pow_succ']]
      simp only [Matrix.mul_assoc]
    rw [h1, hY, Matrix.mul_smul, Matrix.smul_mul, ih, smul_smul, ← pow_add]
    congr 1
    ring


lemma neg_one_pow_card (m : ℕ) (A : Lab m) (q : ℕ) :
    (-1 : ℂ) ^ (A.card * q) = (-1 : ℂ) ^ (par A * q) := by
  rw [pow_mul, pow_mul, neg_one_pow_eq_pow_mod_two (R := ℂ) (n := A.card)]
  rfl

lemma Gam_mul_hom (m : ℕ) (e e' : Finset (Fin m)) (hdisj : Disjoint e e') (A : Lab m)
    (hA : A ⊆ Mset e) (Y : MOp m) (q : ℕ) (hY : InAlg e' Y) (hYp : HasParity q Y) :
    Gam m A * Y = ((-1 : ℂ) ^ (A.card * q)) • (Y * Gam m A) := by
  rw [Gam_mul_span m e e' hdisj A hA Y hY, par_pow_conj_hom m q _ Y hYp, Matrix.smul_mul]

lemma hom_mul_Gam (m : ℕ) (e e' : Finset (Fin m)) (hdisj : Disjoint e e') (A : Lab m)
    (hA : A ⊆ Mset e) (Y : MOp m) (q : ℕ) (hY : InAlg e' Y) (hYp : HasParity q Y) :
    Y * Gam m A = ((-1 : ℂ) ^ (A.card * q)) • (Gam m A * Y) := by
  rw [Gam_mul_hom m e e' hdisj A hA Y q hY hYp, smul_smul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul]

/-! ### Superoperator algebra -/

lemma app_add (m : ℕ) (L1 L2 : SOp m) (X : MOp m) : app (L1 + L2) X = app L1 X + app L2 X := by
  ext i j; simp [app, applySuper, add_mul, Finset.sum_add_distrib]

lemma app_sub (m : ℕ) (L1 L2 : SOp m) (X : MOp m) : app (L1 - L2) X = app L1 X - app L2 X := by
  ext i j; simp [app, applySuper, sub_mul, Finset.sum_sub_distrib]

lemma app_smul (m : ℕ) (c : ℂ) (L : SOp m) (X : MOp m) : app (c • L) X = c • app L X := by
  ext i j; simp [app, applySuper, Finset.mul_sum, mul_assoc]

lemma app_sum (m : ℕ) {ι : Type*} (s : Finset ι) (L : ι → SOp m) (X : MOp m) :
    app (∑ i ∈ s, L i) X = ∑ i ∈ s, app (L i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [app, applySuper]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, app_add, ih]

lemma app_lr (m : ℕ) (a b X : MOp m) : app (lr a b) X = a * X * b := by
  ext i j
  simp only [app, lr, applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

lemma app_termTwist (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (q : ℕ) (Z : MOp m) :
    app (termTwist e τ q) Z =
      (-Complex.I) • (termHam e τ * Z - Z * termHam e τ) +
        ∑ p : Fin 2, ∑ A ∈ Iep e p.val, ∑ B ∈ Iep e p.val,
          τ.K p A B • (((-1 : ℂ) ^ (p.val * q)) • (Gam m A * Z * Gam m B) -
            (1 / 2 : ℂ) • (Gam m B * Gam m A * Z + Z * (Gam m B * Gam m A))) := by
  unfold termTwist hamSuper
  simp only [app_add, app_smul, app_sub, app_sum, app_lr, Matrix.mul_one, Matrix.one_mul]



lemma graded_fact {m : ℕ} (e e' : Finset (Fin m)) (τ : TermData m) (hpsd : TermPSD e τ)
    (hdisj : Disjoint e e') (X Y : MOp m) (qX q : ℕ) (hqX : qX < 2) (hq : q < 2)
    (hX : InAlg e X) (hXpar : HasParity qX X) (hY : InAlg e' Y) (hYpar : HasParity q Y) :
    app (termSuper e τ) (X * Y) = app (termTwist e τ q) X * Y ∧
    app (termSuper e τ) (Y * X) = Y * app (termTwist e τ q) X := by
  have hIep : ∀ (p : Fin 2) (A : Lab m), A ∈ Iep e p.val → A ⊆ Mset e ∧ par A = p.val := by
    intro p A hA
    simp only [Iep, Finset.mem_filter, Finset.mem_powerset] at hA
    exact ⟨hA.1, hA.2.2⟩
  have hsign : ∀ (p : Fin 2) (A : Lab m), A ∈ Iep e p.val →
      (-1 : ℂ) ^ (A.card * q) = (-1 : ℂ) ^ (p.val * q) := by
    intro p A hA
    rw [neg_one_pow_card, (hIep p A hA).2]
  -- `Γ_A Y = ± Y Γ_A` and `Y Γ_A = ± Γ_A Y`
  have hGY : ∀ (p : Fin 2) (A : Lab m), A ∈ Iep e p.val →
      Gam m A * Y = ((-1 : ℂ) ^ (p.val * q)) • (Y * Gam m A) := by
    intro p A hA
    rw [Gam_mul_hom m e e' hdisj A (hIep p A hA).1 Y q hY hYpar, hsign p A hA]
  have hYG : ∀ (p : Fin 2) (A : Lab m), A ∈ Iep e p.val →
      Y * Gam m A = ((-1 : ℂ) ^ (p.val * q)) • (Gam m A * Y) := by
    intro p A hA
    rw [hom_mul_Gam m e e' hdisj A (hIep p A hA).1 Y q hY hYpar, hsign p A hA]
  have hsq : ∀ p : Fin 2, ((-1 : ℂ) ^ (p.val * q)) * ((-1 : ℂ) ^ (p.val * q)) = 1 := by
    intro p; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  -- even products commute with `Y`
  have hBAY : ∀ (p : Fin 2) (A B : Lab m), A ∈ Iep e p.val → B ∈ Iep e p.val →
      Y * (Gam m B * Gam m A) = Gam m B * (Gam m A * Y) := by
    intro p A B hA hB
    rw [← Matrix.mul_assoc, hYG p B hB, Matrix.smul_mul, Matrix.mul_assoc, hYG p A hA,
      Matrix.mul_smul, smul_smul, hsq, one_smul]
  -- the Hamiltonian commutes with `Y`
  have hHY : termHam e τ * Y = Y * termHam e τ := by
    unfold termHam
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hGY 0 A hA]
    simp
  have hts : termSuper e τ = termTwist e τ 0 := rfl
  constructor
  · rw [hts, app_termTwist, app_termTwist, Matrix.add_mul]
    congr 1
    · rw [Matrix.smul_mul, Matrix.sub_mul]
      congr 1
      rw [Matrix.mul_assoc X Y (termHam e τ), ← hHY]
      simp only [Matrix.mul_assoc]
    · simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun A hA =>
        Finset.sum_congr rfl fun B hB => ?_
      simp only [mul_zero, pow_zero, one_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul,
        Matrix.mul_assoc]
      rw [hYG p B hB, hBAY p A B hA hB, Matrix.mul_smul, Matrix.mul_smul]
  · rw [hts, app_termTwist, app_termTwist, Matrix.mul_add]
    congr 1
    · rw [Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc Y X, ← Matrix.mul_assoc _ Y X,
        hHY]
      simp only [Matrix.mul_assoc]
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun A hA =>
        Finset.sum_congr rfl fun B hB => ?_
      simp only [mul_zero, pow_zero, one_smul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Gam m A) Y, hGY p A hA, ← Matrix.mul_assoc (Gam m B),
        ← Matrix.mul_assoc (Gam m B * Gam m A) Y, Matrix.mul_assoc (Gam m B) (Gam m A) Y,
        ← hBAY p A B hA hB]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]


/-! ### Markers -/

lemma gam_eq_maj (m : ℕ) (a : Fin (2 * m)) : gam m a = majorana m a := rfl

lemma LA_singleton (m : ℕ) (a : Fin (2 * m)) : LA m {a} = [a] := by
  have hlen : (LA m {a}).length = 1 := by rw [length_LA]; simp
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
  have : x ∈ LA m {a} := by rw [hx]; simp
  rw [mem_LA, Finset.mem_singleton] at this
  rw [hx, this]

lemma Gam_singleton (m : ℕ) (a : Fin (2 * m)) : Gam m {a} = majorana m a := by
  rw [Gam_eq, LA_singleton]
  simp [pg]

lemma Gam_empty (m : ℕ) : Gam m ∅ = 1 := by
  rw [Gam_eq]
  have : LA m ∅ = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_LA]; simp
  rw [this]; simp [pg]

lemma maj_InAlg (m : ℕ) (a : Fin (2 * m)) (e : Finset (Fin m)) (ha : modeOf a ∈ e) :
    InAlg e (majorana m a) := by
  rw [← Gam_singleton]
  apply Submodule.subset_span
  refine ⟨{a}, ?_, rfl⟩
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst hx
  simp [Mset, ha]

lemma maj_par (m : ℕ) (a : Fin (2 * m)) : HasParity 1 (majorana m a) := by
  unfold HasParity
  rw [parityOp, Matrix.mul_assoc, par_anti, Matrix.mul_neg, ← Matrix.mul_assoc, par_sq,
    Matrix.one_mul, pow_one, neg_one_smul]

/-- `γ_b Γ_A = (-1)^{|A|} Γ_A γ_b` for `b ∉ A`. -/
lemma maj_mul_Gam (m : ℕ) (b : Fin (2 * m)) (A : Lab m) (hb : b ∉ A) :
    majorana m b * Gam m A = ((-1 : ℂ) ^ A.card) • (Gam m A * majorana m b) := by
  have hpg : pg m (LA m A) * majorana m b =
      ((-1 : ℂ) ^ A.card) • (majorana m b * pg m (LA m A)) := by
    rw [pg_mul_gam_notin m b _ (by rw [mem_LA]; exact hb), length_LA]
  have h1 : ((-1 : ℂ) ^ A.card) * ((-1 : ℂ) ^ A.card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [Gam_eq, Matrix.mul_smul, Matrix.smul_mul, hpg, smul_smul, smul_smul]
  congr 1
  linear_combination (-(Complex.I ^ (A.card * (A.card - 1) / 2))) * h1


lemma app_smul_right (m : ℕ) (L : SOp m) (c : ℂ) (X : MOp m) : app L (c • X) = c • app L X := by
  ext i j; simp [app, applySuper, Finset.mul_sum, mul_left_comm]

lemma app_zero_left (m : ℕ) (X : MOp m) : app (0 : SOp m) X = 0 := by
  ext i j; simp [app, applySuper]

lemma maj_anti_sq (m : ℕ) (a b : Fin (2 * m)) (hab : a ≠ b) :
    (Complex.I • (majorana m a * majorana m b)) * (Complex.I • (majorana m a * majorana m b)) = 1 := by
  have h : majorana m a * majorana m b * (majorana m a * majorana m b) = -1 := by
    calc majorana m a * majorana m b * (majorana m a * majorana m b)
        = majorana m a * (majorana m b * majorana m a) * majorana m b := by
          simp only [Matrix.mul_assoc]
      _ = majorana m a * (-(majorana m a * majorana m b)) * majorana m b := by
          rw [maj_anti m b a (Ne.symm hab)]
      _ = -(majorana m a * majorana m a * (majorana m b * majorana m b)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [maj_sq, maj_sq, Matrix.one_mul]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, h, smul_neg, neg_one_smul,
    neg_neg]

lemma Iep_sub (m : ℕ) (e : Finset (Fin m)) (p : ℕ) (A : Lab m) (hA : A ∈ Iep e p) :
    A ⊆ Mset e ∧ par A = p := by
  simp only [Iep, Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨hA.1, hA.2.2⟩

lemma not_mem_of_mode (m : ℕ) (e : Finset (Fin m)) (A : Lab m) (hA : A ⊆ Mset e)
    (c : Fin (2 * m)) (hc : modeOf c ∉ e) : c ∉ A := by
  intro h
  have := hA h
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact hc this

lemma neg_one_pow_par (m : ℕ) (A : Lab m) : (-1 : ℂ) ^ A.card = (-1 : ℂ) ^ par A := by
  have := neg_one_pow_card m A 1
  simpa using this

/-- Case (iii): terms meeting neither marker do not contribute. -/
lemma case_neither (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (a b : Fin (2 * m))
    (hab : a ≠ b) (ha : modeOf a ∉ e) (hb : modeOf b ∉ e) :
    (Omark a b * app (termSuper e τ) (Omark a b)).trace = 0 := by
  set O := Omark a b with hO
  have hOO : O * O = 1 := by rw [hO, Omark, gam_eq_maj, gam_eq_maj]; exact maj_anti_sq m a b hab
  have hcomm : ∀ (p : ℕ) (A : Lab m), A ∈ Iep e p → Gam m A * O = O * Gam m A := by
    intro p A hA
    have hA' := (Iep_sub m e p A hA).1
    have hna := not_mem_of_mode m e A hA' a ha
    have hnb := not_mem_of_mode m e A hA' b hb
    have h1 : Gam m A * majorana m a = ((-1 : ℂ) ^ A.card) • (majorana m a * Gam m A) := by
      rw [maj_mul_Gam m a A hna, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_smul]
    have h2 : Gam m A * majorana m b = ((-1 : ℂ) ^ A.card) • (majorana m b * Gam m A) := by
      rw [maj_mul_Gam m b A hnb, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_smul]
    have hsq : ((-1 : ℂ) ^ A.card) * ((-1 : ℂ) ^ A.card) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hab' : Gam m A * (majorana m a * majorana m b) = majorana m a * majorana m b * Gam m A := by
      calc Gam m A * (majorana m a * majorana m b) = (Gam m A * majorana m a) * majorana m b :=
            (Matrix.mul_assoc _ _ _).symm
        _ = ((-1 : ℂ) ^ A.card) • (majorana m a * (Gam m A * majorana m b)) := by
            rw [h1, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ A.card * (-1 : ℂ) ^ A.card) • (majorana m a * majorana m b * Gam m A) := by
            rw [h2, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = majorana m a * majorana m b * Gam m A := by rw [hsq, one_smul]
    rw [hO, Omark, gam_eq_maj, gam_eq_maj, Matrix.mul_smul, Matrix.smul_mul, hab']
  have hts : termSuper e τ = termTwist e τ 0 := rfl
  rw [hts, app_termTwist, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_sub, Matrix.trace_sub, Finset.mul_sum, Matrix.trace_sum]
  have hH : (O * (termHam e τ * O)).trace - (O * (O * termHam e τ)).trace = 0 := by
    rw [show (O * (termHam e τ * O)).trace = (O * termHam e τ * O).trace by
      rw [Matrix.mul_assoc], Matrix.trace_mul_comm (O * termHam e τ) O, ← Matrix.mul_assoc,
      sub_self]
  rw [hH, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun A hA => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add]
  simp only [mul_zero, pow_zero, one_smul]
  have e1 : (O * (Gam m A * O * Gam m B)).trace = (Gam m A * Gam m B).trace := by
    rw [hcomm p.val A hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hOO, Matrix.one_mul]
  have e2 : (O * (Gam m B * Gam m A * O)).trace = (Gam m B * Gam m A).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hOO, Matrix.one_mul]
  have e3 : (O * (O * (Gam m B * Gam m A))).trace = (Gam m B * Gam m A).trace := by
    rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
  rw [e1, e2, e3, Matrix.trace_mul_comm (Gam m A)]
  ring


/-! ### Sign-commutation bookkeeping -/

/-- `g X = c X g`. -/
def SC (m : ℕ) (g : MOp m) (c : ℂ) (X : MOp m) : Prop := g * X = c • (X * g)

lemma SC_mul {m : ℕ} {g : MOp m} {c d : ℂ} {X Y : MOp m} (hX : SC m g c X) (hY : SC m g d Y) :
    SC m g (c * d) (X * Y) := by
  unfold SC at *
  rw [← Matrix.mul_assoc, hX, Matrix.smul_mul, Matrix.mul_assoc, hY, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc]

lemma SC_add {m : ℕ} {g : MOp m} {c : ℂ} {X Y : MOp m} (hX : SC m g c X) (hY : SC m g c Y) :
    SC m g c (X + Y) := by
  unfold SC at *
  rw [Matrix.mul_add, hX, hY, Matrix.add_mul, smul_add]

lemma SC_sub {m : ℕ} {g : MOp m} {c : ℂ} {X Y : MOp m} (hX : SC m g c X) (hY : SC m g c Y) :
    SC m g c (X - Y) := by
  unfold SC at *
  rw [Matrix.mul_sub, hX, hY, Matrix.sub_mul, smul_sub]

lemma SC_smul {m : ℕ} {g : MOp m} {c : ℂ} (k : ℂ) {X : MOp m} (hX : SC m g c X) :
    SC m g c (k • X) := by
  unfold SC at *
  rw [Matrix.mul_smul, hX, Matrix.smul_mul, smul_comm]

lemma SC_sum {m : ℕ} {g : MOp m} {c : ℂ} {ι : Type*} (s : Finset ι) (X : ι → MOp m)
    (h : ∀ i ∈ s, SC m g c (X i)) : SC m g c (∑ i ∈ s, X i) := by
  classical
  unfold SC at *
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi

lemma SC_congr {m : ℕ} {g : MOp m} {c d : ℂ} {X : MOp m} (h : c = d) (hX : SC m g c X) :
    SC m g d X := h ▸ hX

/-- The twisted image of `γ_a` anticommutes with a Majorana `γ_b` outside `e`. -/
lemma twist_anti (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (q : ℕ) (a b : Fin (2 * m))
    (hab : a ≠ b) (hb : modeOf b ∉ e) :
    SC m (majorana m b) (-1) (app (termTwist e τ q) (majorana m a)) := by
  have hG : ∀ (p : ℕ) (A : Lab m), A ∈ Iep e p →
      SC m (majorana m b) ((-1 : ℂ) ^ p) (Gam m A) := by
    intro p A hA
    unfold SC
    have hA' := Iep_sub m e p A hA
    rw [maj_mul_Gam m b A (not_mem_of_mode m e A hA'.1 b hb), neg_one_pow_par, hA'.2]
  have ha : SC m (majorana m b) (-1) (majorana m a) := by
    unfold SC; rw [maj_anti m b a (Ne.symm hab), neg_one_smul]
  have hH : SC m (majorana m b) 1 (termHam e τ) := by
    unfold termHam
    apply SC_sum
    intro A hA
    apply SC_smul
    exact SC_congr (by simp) (hG 0 A hA)
  have hsq : ∀ p : ℕ, ((-1 : ℂ) ^ p) * ((-1 : ℂ) ^ p) = 1 := by
    intro p; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [app_termTwist]
  apply SC_add
  · apply SC_smul
    apply SC_sub
    · exact SC_congr (by ring) (SC_mul hH ha)
    · exact SC_congr (by ring) (SC_mul ha hH)
  · apply SC_sum; intro p _
    apply SC_sum; intro A hA
    apply SC_sum; intro B hB
    apply SC_smul
    apply SC_sub
    · apply SC_smul
      refine SC_congr ?_ (SC_mul (SC_mul (hG p.val A hA) ha) (hG p.val B hB))
      linear_combination (-1 : ℂ) * hsq p.val
    · apply SC_smul
      apply SC_add
      · refine SC_congr ?_ (SC_mul (SC_mul (hG p.val B hB) (hG p.val A hA)) ha)
        linear_combination (-1 : ℂ) * hsq p.val
      · refine SC_congr ?_ (SC_mul ha (SC_mul (hG p.val B hB) (hG p.val A hA)))
        linear_combination (-1 : ℂ) * hsq p.val

/-- Case (i): terms meeting the first marker only. -/
lemma case_a (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (hpsd : TermPSD e τ)
    (a b : Fin (2 * m)) (hab : a ≠ b) (ha : modeOf a ∈ e) (hb : modeOf b ∉ e) :
    (Omark a b * app (termSuper e τ) (Omark a b)).trace =
      (majorana m a * app (termTwist e τ 1) (majorana m a)).trace := by
  have hdisj : Disjoint e {modeOf b} := Finset.disjoint_singleton_right.mpr hb
  have hfact := (graded_fact e {modeOf b} τ hpsd hdisj (majorana m a) (majorana m b) 1 1
    (by norm_num) (by norm_num) (maj_InAlg m a e ha) (maj_par m a)
    (maj_InAlg m b {modeOf b} (Finset.mem_singleton_self _)) (maj_par m b)).1
  have hanti := twist_anti m e τ 1 a b hab hb
  unfold SC at hanti
  rw [neg_one_smul] at hanti
  rw [Omark, gam_eq_maj, gam_eq_maj, app_smul_right, hfact, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.I_mul_I, Matrix.trace_smul]
  rw [show majorana m a * majorana m b * (app (termTwist e τ 1) (majorana m a) * majorana m b) =
    majorana m a * (majorana m b * app (termTwist e τ 1) (majorana m a)) * majorana m b by
      simp only [Matrix.mul_assoc], hanti]
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, maj_sq, Matrix.mul_one,
    Matrix.trace_neg]
  simp


lemma Omark_swap (m : ℕ) (a b : Fin (2 * m)) (hab : a ≠ b) : Omark a b = -Omark b a := by
  rw [Omark, Omark, gam_eq_maj, gam_eq_maj, maj_anti m a b hab, smul_neg]

lemma app_neg_right (m : ℕ) (L : SOp m) (X : MOp m) : app L (-X) = -app L X := by
  rw [← neg_one_smul ℂ X, app_smul_right, neg_one_smul]

/-- Case (ii): terms meeting the second marker only. -/
lemma case_b (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (hpsd : TermPSD e τ)
    (a b : Fin (2 * m)) (hab : a ≠ b) (ha : modeOf a ∉ e) (hb : modeOf b ∈ e) :
    (Omark a b * app (termSuper e τ) (Omark a b)).trace =
      (majorana m b * app (termTwist e τ 1) (majorana m b)).trace := by
  rw [Omark_swap m a b hab, app_neg_right, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact case_a m e τ hpsd b a (Ne.symm hab) hb ha

lemma term_split {k : ℕ} (m : ℕ) (D : Decomp m) (hD : IsWitness k D) (a b : Fin (2 * m))
    (hab : a ≠ b) (hsep : TermwiseSep D {modeOf a} {modeOf b}) (e : Finset (Fin m)) :
    (Omark a b * app (D.term e) (Omark a b)).trace =
      (if D.term e ≠ 0 ∧ ¬ Disjoint e {modeOf a} then
        (gam m a * app (termTwist e (D e) 1) (gam m a)).trace else 0) +
      (if D.term e ≠ 0 ∧ ¬ Disjoint e {modeOf b} then
        (gam m b * app (termTwist e (D e) 1) (gam m b)).trace else 0) := by
  by_cases h0 : D.term e = 0
  · simp [h0, app_zero_left]
  · have hpsd := hD.2 e
    rcases hsep e h0 with hda | hdb
    · have ha : modeOf a ∉ e := Finset.disjoint_singleton_right.mp hda
      rw [if_neg (fun h => h.2 hda)]
      by_cases hb : modeOf b ∈ e
      · have hndb : ¬ Disjoint e {modeOf b} := fun h => (Finset.disjoint_singleton_right.mp h) hb
        rw [if_pos ⟨h0, hndb⟩, zero_add, Decomp.term]
        exact case_b m e (D e) hpsd a b hab ha hb
      · have hdb : Disjoint e {modeOf b} := Finset.disjoint_singleton_right.mpr hb
        rw [if_neg (show ¬(D.term e ≠ 0 ∧ ¬ Disjoint e {modeOf b}) from fun h => h.2 hdb), add_zero,
          Decomp.term]
        exact case_neither m e (D e) a b hab ha hb
    · have hb : modeOf b ∉ e := Finset.disjoint_singleton_right.mp hdb
      rw [if_neg (show ¬(D.term e ≠ 0 ∧ ¬ Disjoint e {modeOf b}) from fun h => h.2 hdb), add_zero]
      by_cases ha : modeOf a ∈ e
      · have hnda : ¬ Disjoint e {modeOf a} := fun h => (Finset.disjoint_singleton_right.mp h) ha
        rw [if_pos ⟨h0, hnda⟩, Decomp.term]
        exact case_a m e (D e) hpsd a b hab ha hb
      · have hda : Disjoint e {modeOf a} := Finset.disjoint_singleton_right.mpr ha
        rw [if_neg (fun h => h.2 hda), Decomp.term]
        exact case_neither m e (D e) a b hab ha hb

lemma bMarker_eq (m : ℕ) (D : Decomp m) (a : Fin (2 * m)) :
    bMarker D a = ((2 : ℂ) ^ m)⁻¹ * ∑ e : Finset (Fin m),
      (if D.term e ≠ 0 ∧ ¬ Disjoint e {modeOf a} then
        (gam m a * app (termTwist e (D e) 1) (gam m a)).trace else 0) := by
  rw [bMarker, Ktwist, app_sum, Finset.mul_sum, Matrix.trace_sum, Finset.sum_filter]

lemma eq56 {k : ℕ} (m : ℕ) (D : Decomp m) (hD : IsWitness k D) (a b : Fin (2 * m))
    (hmab : modeOf a ≠ modeOf b) (hsep : TermwiseSep D {modeOf a} {modeOf b}) :
    sPair (gen D) a b = bMarker D a + bMarker D b := by
  have hab : a ≠ b := fun h => hmab (h ▸ rfl)
  rw [bMarker_eq, bMarker_eq, sPair, gen, app_sum, Finset.mul_sum, Matrix.trace_sum]
  simp only [term_split m D hD a b hab hsep]
  rw [Finset.sum_add_distrib, mul_add]

end Maj

open Maj in
/-- **Proposition 5.8** (Pair-marker calibration identity), arXiv:2610.00448v1, p. 17. -/
theorem solution {m k : ℕ} (D : Decomp m) (hD : IsWitness k D) :
    (∀ a b : Fin (2 * m), modeOf a ≠ modeOf b → TermwiseSep D {modeOf a} {modeOf b} →
      sPair (gen D) a b = bMarker D a + bMarker D b) ∧
    ∀ a : Fin 3 → Fin (2 * m), Function.Injective (fun i => modeOf (a i)) →
      (∀ i j : Fin 3, i ≠ j → TermwiseSep D {modeOf (a i)} {modeOf (a j)}) →
      bMarker D (a 0) = (sPair (gen D) (a 0) (a 1) + sPair (gen D) (a 0) (a 2) -
          sPair (gen D) (a 1) (a 2)) / 2 ∧
      bMarker D (a 1) = (sPair (gen D) (a 0) (a 1) + sPair (gen D) (a 1) (a 2) -
          sPair (gen D) (a 0) (a 2)) / 2 ∧
      bMarker D (a 2) = (sPair (gen D) (a 0) (a 2) + sPair (gen D) (a 1) (a 2) -
          sPair (gen D) (a 0) (a 1)) / 2 := by
  refine ⟨fun a b hmab hsep => eq56 m D hD a b hmab hsep, fun a hinj hsep => ?_⟩
  have hne : ∀ i j : Fin 3, i ≠ j → modeOf (a i) ≠ modeOf (a j) :=
    fun i j hij h => hij (hinj h)
  have s01 := eq56 m D hD (a 0) (a 1) (hne 0 1 (by decide)) (hsep 0 1 (by decide))
  have s02 := eq56 m D hD (a 0) (a 2) (hne 0 2 (by decide)) (hsep 0 2 (by decide))
  have s12 := eq56 m D hD (a 1) (a 2) (hne 1 2 (by decide)) (hsep 1 2 (by decide))
  rw [s01, s02, s12]
  refine ⟨by ring, by ring, by ring⟩
