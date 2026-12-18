-- Prove2me | solution 1 for FermiLindbladLearn.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:48:54.89271+00:00
-- url     : https://prove2.me/submissions/f8b97068-4372-4d29-9d1e-aa0e44ab722b

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator
import Definitions.hex_9e.hex_26.Def_FermiLindbladLearn_Recovery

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

lemma pg_mul_gam_notin (n : ℕ) (c : Fin (2 * n)) (W : List (Fin (2 * n))) (hc : c ∉ W) :
    pg n W * majorana n c = ((-1 : ℂ) ^ W.length) • (majorana n c * pg n W) := by
  rw [pg_mul_gam, List.count_eq_zero_of_not_mem hc, add_zero]

lemma par_conj_pg (n : ℕ) (W : List (Fin (2 * n))) :
    parity n * pg n W * parity n = ((-1 : ℂ) ^ W.length) • pg n W := by
  rw [Matrix.mul_assoc, pg_mul_par, Matrix.mul_smul, ← Matrix.mul_assoc, par_sq, Matrix.one_mul]

lemma par_conj_Gam (m : ℕ) (C : Lab m) :
    parityOp m * Gam m C * parityOp m = ((-1 : ℂ) ^ C.card) • Gam m C := by
  rw [Gam_eq, parityOp, Matrix.mul_smul, Matrix.smul_mul, par_conj_pg, length_LA, smul_smul,
    smul_smul, mul_comm]

lemma neg_one_pow_card (m : ℕ) (A : Lab m) (q : ℕ) :
    (-1 : ℂ) ^ (A.card * q) = (-1 : ℂ) ^ (par A * q) := by
  rw [pow_mul, pow_mul, neg_one_pow_eq_pow_mod_two (R := ℂ) (n := A.card)]
  rfl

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


/-! ### Extension by one idle mode -/

/-- The inclusion of Majorana labels `[2m] ⊆ [2m+2]`. -/
def emb (m : ℕ) (p : Fin (2 * m)) : Fin (2 * (m + 1)) := ⟨p.val, by omega⟩

lemma pg_ps (n : ℕ) (W : List (Fin (2 * n))) :
    pg n W = pauliString (fun k => (W.map (fun p => sig n p k)).prod) := by
  induction W with
  | nil => simp only [pg, List.map_nil, List.prod_nil]; exact ps_one.symm
  | cons a W ih =>
    rw [pg_cons, ih, maj_eq, ps_mul]
    simp only [List.map_cons, List.prod_cons]

lemma sig_emb (m : ℕ) (p : Fin (2 * m)) (k : Fin (m + 1)) :
    sig (m + 1) (emb m p) k = if h : k.val < m then sig m p ⟨k.val, h⟩ else 1 := by
  have hp := p.isLt
  by_cases hk : k.val < m
  · rw [dif_pos hk]
    simp only [sig, emb]
    rfl
  · rw [dif_neg hk]
    have h1 : ¬ (k.val < (emb m p).val / 2) := by simp only [emb]; omega
    have h2 : ¬ (k.val = (emb m p).val / 2) := by simp only [emb]; omega
    simp only [sig, if_neg h1, if_neg h2]

lemma trace_ps (n : ℕ) (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliString σ).trace = ∏ k, (σ k).trace := by
  simp only [Matrix.trace, Matrix.diag, pauliString]
  exact (Fintype.prod_sum (fun k b => σ k b b)).symm

lemma site_emb (m : ℕ) (W : List (Fin (2 * m))) (k : Fin m) :
    ((W.map (emb m)).map (fun p => sig (m + 1) p (Fin.castSucc k))).prod =
      (W.map (fun p => sig m p k)).prod := by
  rw [List.map_map]
  congr 1

lemma site_emb_last (m : ℕ) (W : List (Fin (2 * m))) :
    ((W.map (emb m)).map (fun p => sig (m + 1) p (Fin.last m))).prod = 1 := by
  rw [List.map_map]
  have : ∀ p ∈ W, ((fun q => sig (m + 1) q (Fin.last m)) ∘ emb m) p = 1 := by
    intro p _
    simp only [Function.comp_apply, sig_emb, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
  rw [List.map_congr_left this]
  simp

lemma trace_pg_emb (m : ℕ) (W : List (Fin (2 * m))) :
    (pg (m + 1) (W.map (emb m))).trace = 2 * (pg m W).trace := by
  rw [pg_ps, pg_ps, trace_ps, trace_ps, Fin.prod_univ_castSucc]
  simp only [site_emb, site_emb_last, Matrix.trace_one, Fintype.card_fin]
  push_cast
  ring

lemma sig_eta (m : ℕ) (k : Fin (m + 1)) :
    sig (m + 1) (etaLab m) k = if k.val < m then pauliZ else pauliX := by
  have hk := k.isLt
  by_cases h : k.val < m
  · rw [if_pos h]
    have : k.val < (etaLab m).val / 2 := by simp only [etaLab]; omega
    simp only [sig, if_pos this]
  · rw [if_neg h]
    have h1 : ¬ k.val < (etaLab m).val / 2 := by simp only [etaLab]; omega
    have h2 : k.val = (etaLab m).val / 2 := by simp only [etaLab]; omega
    have h3 : (etaLab m).val % 2 = 0 := by simp only [etaLab]; omega
    simp only [sig, if_neg h1, if_pos h2, if_pos h3]

lemma trace_pg_emb_eta (m : ℕ) (W : List (Fin (2 * m))) :
    (pg (m + 1) (W.map (emb m)) * majorana (m + 1) (etaLab m)).trace = 0 := by
  rw [pg_ps, maj_eq, ps_mul, trace_ps]
  apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last m))
  rw [site_emb_last, sig_eta, if_neg (by simp), Matrix.one_mul]
  simp [Matrix.trace, pauliX, Fin.sum_univ_two]

lemma eta_notin (m : ℕ) (W : List (Fin (2 * m))) : etaLab m ∉ W.map (emb m) := by
  intro h
  obtain ⟨p, _, hp⟩ := List.mem_map.mp h
  have := congrArg Fin.val hp
  simp only [emb, etaLab] at this
  omega

lemma LA_emb (m : ℕ) (A : Lab m) : LA (m + 1) (embedLab m 1 A) = (LA m A).map (emb m) := by
  have hs1 : (LA (m + 1) (embedLab m 1 A)).Pairwise (· < ·) :=
    ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))).filter _
  have hs2 : ((LA m A).map (emb m)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    have h0 : (LA m A).Pairwise (· < ·) :=
      ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))).filter _
    refine h0.imp ?_
    intro a b hab
    simp only [emb, Fin.mk_lt_mk]
    exact hab
  refine hs1.eq_of_mem_iff hs2 ?_
  intro x
  rw [mem_LA, List.mem_map]
  simp only [embedLab, Finset.mem_map, Function.Embedding.coeFn_mk, mem_LA]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

lemma card_embedLab (m : ℕ) (A : Lab m) : (embedLab m 1 A).card = A.card := by
  simp [embedLab]

lemma Gam_emb (m : ℕ) (A : Lab m) :
    Gam (m + 1) (embedLab m 1 A) =
      (Complex.I ^ (A.card * (A.card - 1) / 2)) • pg (m + 1) ((LA m A).map (emb m)) := by
  rw [Gam_eq, LA_emb, card_embedLab]


lemma gam_eq_maj (m : ℕ) (a : Fin (2 * m)) : gam m a = majorana m a := rfl

/-- Embedded monomial. -/
noncomputable abbrev Ge (m : ℕ) (A : Lab m) : MOp (m + 1) := Gam (m + 1) (embedLab m 1 A)

/-- The marker Majorana. -/
noncomputable abbrev eta (m : ℕ) : MOp (m + 1) := majorana (m + 1) (etaLab m)

lemma smul4 {n : Type*} [Fintype n] [DecidableEq n] (a b c d : ℂ) (P Q R S : Matrix n n ℂ) :
    (a • P) * (b • Q) * (c • R) * (d • S) = (a * b * c * d) • (P * Q * R * S) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

lemma quad_emb (m : ℕ) (C A D B : Lab m) :
    (Ge m C * Ge m A * Ge m D * Ge m B).trace =
      2 * (Gam m C * Gam m A * Gam m D * Gam m B).trace := by
  simp only [Ge, Gam_emb, Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, smul4,
    Matrix.trace_smul, smul_eq_mul]
  rw [← pg_append, ← pg_append, ← pg_append, ← pg_append, ← pg_append, ← pg_append,
    ← List.map_append, ← List.map_append, ← List.map_append, trace_pg_emb]
  ring

lemma quad_emb_eta (m : ℕ) (X1 X2 X3 X4 : Lab m) :
    (Ge m X1 * Ge m X2 * Ge m X3 * Ge m X4 * eta m).trace = 0 := by
  simp only [Ge, Gam_emb]
  rw [smul4, Matrix.smul_mul, Matrix.trace_smul, ← pg_append, ← pg_append, ← pg_append,
    ← List.map_append, ← List.map_append, ← List.map_append, trace_pg_emb_eta, smul_zero]

lemma Ge_eta (m : ℕ) (X : Lab m) : Ge m X * eta m = ((-1 : ℂ) ^ X.card) • (eta m * Ge m X) := by
  simp only [Ge, Gam_emb, Matrix.smul_mul, Matrix.mul_smul]
  rw [pg_mul_gam_notin (m + 1) (etaLab m) _ (eta_notin m _), List.length_map, length_LA,
    smul_smul, smul_smul, mul_comm]

lemma eta_Ge (m : ℕ) (X : Lab m) : eta m * Ge m X = ((-1 : ℂ) ^ X.card) • (Ge m X * eta m) := by
  rw [Ge_eta, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

lemma eta_sq (m : ℕ) : eta m * eta m = 1 := maj_sq (m + 1) (etaLab m)

lemma par_lt (m : ℕ) (A : Lab m) : par A = 0 ∨ par A = 1 := Nat.mod_two_eq_zero_or_one _

lemma neg_one_pow_card_par (m : ℕ) (A : Lab m) : (-1 : ℂ) ^ A.card = (-1 : ℂ) ^ par A := by
  have := neg_one_pow_card m A 1
  simpa using this

lemma trJ (m : ℕ) (C A D B : Lab m) :
    (Jeta C * (Ge m A * Jeta D * Ge m B)).trace =
      if par C = par D then 2 * (-1 : ℂ) ^ (par D * A.card) *
        (Gam m C * Gam m A * Gam m D * Gam m B).trace else 0 := by
  have hJ : ∀ X : Lab m, Jeta X = if par X = 0 then Ge m X else Complex.I • (Ge m X * eta m) := by
    intro X; rfl
  rw [hJ C, hJ D]
  rcases par_lt m C with hC | hC <;> rcases par_lt m D with hD | hD
  · rw [if_pos hC, if_pos hD, if_pos (hC.trans hD.symm), hD, zero_mul, pow_zero, mul_one,
      ← quad_emb]
    simp only [Matrix.mul_assoc]
  · rw [if_pos hC, if_neg (by omega), if_neg (by omega)]
    rw [show Ge m C * (Ge m A * (Complex.I • (Ge m D * eta m)) * Ge m B) =
      Complex.I • ((Ge m C * Ge m A * Ge m D * eta m) * Ge m B) by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc],
      Matrix.trace_smul, Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
    rw [quad_emb_eta, smul_zero]
  · rw [if_neg (by omega), if_pos hD, if_neg (by omega)]
    rw [show (Complex.I • (Ge m C * eta m)) * (Ge m A * Ge m D * Ge m B) =
      Complex.I • ((Ge m C * eta m) * (Ge m A * Ge m D * Ge m B)) by
        simp only [Matrix.smul_mul],
      Matrix.trace_smul, Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
    rw [quad_emb_eta, smul_zero]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (hC.trans hD.symm), hD, one_mul]
    have hsD : (-1 : ℂ) ^ D.card = -1 := by rw [neg_one_pow_card_par, hD, pow_one]
    have e1 : (Complex.I • (Ge m C * eta m)) * (Ge m A * (Complex.I • (Ge m D * eta m)) * Ge m B) =
        (Complex.I * Complex.I) • (Ge m C * ((eta m * Ge m A) * (Ge m D * (eta m * Ge m B)))) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have e2 : (eta m * Ge m A) * (Ge m D * (eta m * Ge m B)) =
        ((-1 : ℂ) ^ A.card * (-1 : ℂ) ^ D.card) • (Ge m A * (Ge m D * Ge m B)) := by
      rw [eta_Ge, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (eta m) (Ge m D),
        eta_Ge, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (eta m) (eta m), eta_sq,
        Matrix.one_mul, Matrix.mul_smul, smul_smul]
    rw [e1, e2, Matrix.mul_smul, smul_smul, Matrix.trace_smul, hsD, Complex.I_mul_I]
    rw [show Ge m C * (Ge m A * (Ge m D * Ge m B)) = Ge m C * Ge m A * Ge m D * Ge m B by
      simp only [Matrix.mul_assoc], quad_emb, smul_eq_mul]
    ring


/-! ### Parity covariance kills mixed-parity coefficients -/

lemma par_offdiag (m : ℕ) (x y : Fock m) (h : x ≠ y) : parityOp m x y = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
    by_contra hc; push Not at hc; exact h (funext hc)
  simp only [parityOp, parity, pauliString]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  revert hk
  generalize x k = a
  generalize y k = b
  intro hab
  fin_cases a <;> fin_cases b <;> simp_all [pauliZ]

lemma par_conj_apply (m : ℕ) (M : MOp m) (i j : Fock m) :
    (parityOp m * M * parityOp m) i j = parityOp m i i * M i j * parityOp m j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro r _ hr; rw [par_offdiag m i r (Ne.symm hr), zero_mul]
    · simp
  · intro s _ hs; rw [par_offdiag m s j hs, mul_zero]
  · simp

lemma sgn_sq (m : ℕ) (x : Fock m) : parityOp m x x * parityOp m x x = 1 := by
  have h := congrFun (congrFun (par_sq m) x) x
  rw [Matrix.mul_apply, Finset.sum_eq_single x] at h
  · simpa [parityOp] using h
  · intro z _ hz; rw [show parity m x z = 0 from par_offdiag m x z (Ne.symm hz), zero_mul]
  · simp

lemma Gam_entry_sign (m : ℕ) (A : Lab m) (i r : Fock m) (h : Gam m A i r ≠ 0) :
    parityOp m i i * parityOp m r r = (-1 : ℂ) ^ A.card := by
  have h1 := congrFun (congrFun (par_conj_Gam m A) i) r
  rw [par_conj_apply, Matrix.smul_apply, smul_eq_mul] at h1
  have : (parityOp m i i * parityOp m r r - (-1 : ℂ) ^ A.card) * Gam m A i r = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp this with h2 | h2
  · linear_combination h2
  · exact absurd h2 h

lemma cov_entry (m : ℕ) (L : SOp m) (hL : IsParityCov L) (i j r s : Fock m) :
    parityOp m r r * parityOp m s s * L (i, j) (r, s) =
      parityOp m i i * parityOp m j j * L (i, j) (r, s) := by
  have h := congrFun (congrFun (hL (Matrix.single r s 1)) i) j
  have e1 : ∀ X : MOp m, app L X i j = ∑ r', ∑ s', L (i, j) (r', s') * X r' s' := fun X => rfl
  have hX : parityOp m * Matrix.single r s 1 * parityOp m =
      (parityOp m r r * parityOp m s s) • Matrix.single r s (1 : ℂ) := by
    ext a b
    rw [par_conj_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases h : r = a ∧ s = b
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h]
  rw [hX, par_conj_apply, e1, e1] at h
  have e2 : ∀ c : ℂ, ∑ r', ∑ s', L (i, j) (r', s') * (c • Matrix.single r s (1 : ℂ)) r' s' =
      c * L (i, j) (r, s) := by
    intro c
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp [Matrix.single_apply]; ring
      · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c' _; simp [Matrix.single_apply, Ne.symm hb]
    · simp
  have e3 := e2 1
  simp only [one_smul] at e3
  rw [e2, e3] at h
  linear_combination h

lemma chi_par_zero (m : ℕ) (L : SOp m) (hL : IsParityCov L) (A B : Lab m) (hAB : par A ≠ par B) :
    chi L A B = 0 := by
  unfold chi frobeniusInner
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ _
  apply Finset.sum_eq_zero
  rintro ⟨r, s⟩ _
  simp only [lr, leftRight]
  by_contra hne
  have h1 : Gam m A i r ≠ 0 := by
    intro h0; apply hne; simp [h0]
  have h2 : Gam m B s j ≠ 0 := by
    intro h0; apply hne; simp [h0]
  have h3 : L (i, j) (r, s) ≠ 0 := by
    intro h0; apply hne; simp [h0]
  have sA := Gam_entry_sign m A i r h1
  have sB := Gam_entry_sign m B s j h2
  have hc := cov_entry m L hL i j r s
  have hc' : parityOp m r r * parityOp m s s = parityOp m i i * parityOp m j j := by
    have : (parityOp m r r * parityOp m s s - parityOp m i i * parityOp m j j) * L (i, j) (r, s) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h h3
  have hsign : (-1 : ℂ) ^ A.card * (-1 : ℂ) ^ B.card = -1 := by
    rw [neg_one_pow_card_par, neg_one_pow_card_par]
    rcases par_lt m A with ha | ha <;> rcases par_lt m B with hb | hb <;>
      simp_all
  have key : (parityOp m i i * parityOp m r r) * (parityOp m s s * parityOp m j j) = 1 := by
    calc (parityOp m i i * parityOp m r r) * (parityOp m s s * parityOp m j j)
        = (parityOp m i i * parityOp m j j) * (parityOp m r r * parityOp m s s) := by ring
      _ = (parityOp m i i * parityOp m j j) * (parityOp m i i * parityOp m j j) := by rw [hc']
      _ = (parityOp m i i * parityOp m i i) * (parityOp m j j * parityOp m j j) := by ring
      _ = 1 := by rw [sgn_sq, sgn_sq, one_mul]
  rw [sA, sB, hsign] at key
  norm_num at key


lemma app_ext (m : ℕ) (L : SOp m) (Z : MOp (m + 1)) :
    app (FermiLindbladLearn.ext 1 L) Z = ∑ A : Lab m, ∑ B : Lab m, chi L A B • (Ge m A * Z * Ge m B) := by
  unfold FermiLindbladLearn.ext
  simp only [app_sum, app_smul, app_lr]

lemma trace_pg_odd (n : ℕ) (W : List (Fin (2 * n))) (h : Odd W.length) : (pg n W).trace = 0 := by
  apply trace_zero_of_anti n _ (parity n) (par_sq n)
  rw [pg_mul_par, h.neg_one_pow, neg_one_smul]

lemma quad_trace_odd (m : ℕ) (C A D B : Lab m) (hCD : par C ≠ par D) (hAB : par A = par B) :
    (Gam m C * Gam m A * Gam m D * Gam m B).trace = 0 := by
  rw [Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, smul4, Matrix.trace_smul, ← pg_append,
    ← pg_append, ← pg_append, trace_pg_odd, smul_zero]
  simp only [List.length_append, length_LA]
  unfold par at hCD hAB
  rw [Nat.odd_iff]
  omega

lemma sign_par (m : ℕ) (k : ℕ) (A : Lab m) : (-1 : ℂ) ^ (k * A.card) = (-1 : ℂ) ^ (k * par A) := by
  rw [mul_comm, pow_mul, neg_one_pow_card_par, ← pow_mul, mul_comm]


lemma eq28 {m : ℕ} (hm : 1 ≤ m) (L : SOp m) (hL : IsParityCov L) (C D : Lab m) :
    Lam L C D = ((2 : ℂ) ^ m)⁻¹ *
        ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
          (-1 : ℂ) ^ (par D * par B) * chi L A B *
            (Gam m C * Gam m A * Gam m D * Gam m B).trace ∧
    (par C ≠ par D → Lam L C D = 0 ∧
      ((2 : ℂ) ^ m)⁻¹ * ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
          (-1 : ℂ) ^ (par D * par B) * chi L A B *
            (Gam m C * Gam m A * Gam m D * Gam m B).trace = 0) := by
  have hLam : Lam L C D = ((2 : ℂ) ^ (m + 1))⁻¹ * ∑ A : Lab m, ∑ B : Lab m, chi L A B *
      (if par C = par D then 2 * (-1 : ℂ) ^ (par D * A.card) *
        (Gam m C * Gam m A * Gam m D * Gam m B).trace else 0) := by
    unfold Lam
    rw [app_ext, Finset.mul_sum, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trJ, smul_eq_mul]
  have hR0 : par C ≠ par D → ((2 : ℂ) ^ m)⁻¹ *
      ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
        (-1 : ℂ) ^ (par D * par B) * chi L A B *
          (Gam m C * Gam m A * Gam m D * Gam m B).trace = 0 := by
    intro hCD
    rw [Finset.sum_eq_zero, mul_zero]
    intro A _
    apply Finset.sum_eq_zero
    intro B hB
    rw [Finset.mem_filter] at hB
    rw [quad_trace_odd m C A D B hCD hB.2, mul_zero]
  have hL0 : par C ≠ par D → Lam L C D = 0 := by
    intro hCD
    rw [hLam]
    simp [hCD]
  by_cases hCD : par C = par D
  · refine ⟨?_, fun h => absurd hCD h⟩
    rw [hLam]
    simp only [hCD, if_true]
    have h2 : ((2 : ℂ) ^ (m + 1))⁻¹ * 2 = ((2 : ℂ) ^ m)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hAB : par A = par B
    · rw [if_pos hAB, sign_par, hAB, ← h2]
      ring
    · rw [if_neg hAB, chi_par_zero m L hL A B hAB]
      ring
  · exact ⟨by rw [hL0 hCD, hR0 hCD], fun _ => ⟨hL0 hCD, hR0 hCD⟩⟩

lemma trace_par_pg_odd (n : ℕ) (W : List (Fin (2 * n))) (h : Odd W.length) :
    (parity n * pg n W).trace = 0 := by
  apply trace_zero_of_anti n _ (parity n) (par_sq n)
  rw [Matrix.mul_assoc, pg_mul_par, h.neg_one_pow, neg_one_smul, Matrix.mul_neg,
    ← Matrix.mul_assoc, par_sq, Matrix.one_mul]

lemma twisted_sum (m : ℕ) (s : ℕ) (Y : MOp m) :
    ∑ D : Lab m, (-1 : ℂ) ^ (par D * s) • (Gam m D * Y * Gam m D) =
      if Even s then ((2 : ℂ) ^ m * Y.trace) • (1 : MOp m)
      else ((2 : ℂ) ^ m * (parity m * Y).trace) • parity m := by
  split_ifs with hs
  · rw [← sum_conj]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [mul_comm, pow_mul, hs.neg_one_pow, one_pow, one_smul]
  · have hs' : Odd s := Nat.not_even_iff_odd.mp hs
    have e : ∀ D : Lab m, (-1 : ℂ) ^ (par D * s) • (Gam m D * Y * Gam m D) =
        parity m * (Gam m D * (parity m * Y) * Gam m D) := by
      intro D
      rw [mul_comm, pow_mul, hs'.neg_one_pow, ← neg_one_pow_card_par, ← Matrix.smul_mul,
        ← Matrix.smul_mul, ← par_conj_Gam, parityOp]
      simp only [Matrix.mul_assoc]
    simp only [e]
    rw [← Matrix.mul_sum, sum_conj, Matrix.mul_smul, Matrix.mul_one]

lemma tr_GG (m : ℕ) (B' B : Lab m) :
    (Gam m B' * Gam m B).trace = if B' = B then (2 : ℂ) ^ m else 0 := by
  split_ifs with h
  · subst h; rw [Gam_sq, Matrix.trace_one, card_fock]; push_cast; ring
  · exact Gam_trace_ne m B' B h


lemma S_eval (m : ℕ) (A B A' B' : Lab m) :
    ∑ C : Lab m, ∑ D : Lab m, (-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B') *
      (Gam m C * Gam m A' * Gam m D * Gam m B').trace *
        (Gam m C * Gam m B * Gam m D * Gam m A).trace =
      ((2 : ℂ) ^ m) ^ 4 * (if A' = A ∧ B' = B then 1 else 0) := by
  rw [Finset.sum_comm]
  have e1 : ∀ D : Lab m, ∑ C : Lab m, (-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B') *
      (Gam m C * Gam m A' * Gam m D * Gam m B').trace *
        (Gam m C * Gam m B * Gam m D * Gam m A).trace =
      (-1 : ℂ) ^ (par D * (par B + par B')) * ((2 : ℂ) ^ m *
        (Gam m A * Gam m A' * (Gam m D * (Gam m B' * Gam m B) * Gam m D)).trace) := by
    intro D
    have h := sum_trace_trace m (Gam m A' * Gam m D * Gam m B') (Gam m B * Gam m D * Gam m A)
    have ea : ∀ C : Lab m, Gam m C * (Gam m A' * Gam m D * Gam m B') =
        Gam m C * Gam m A' * Gam m D * Gam m B' := by intro C; simp only [Matrix.mul_assoc]
    have eb : ∀ C : Lab m, Gam m C * (Gam m B * Gam m D * Gam m A) =
        Gam m C * Gam m B * Gam m D * Gam m A := by intro C; simp only [Matrix.mul_assoc]
    simp only [ea, eb] at h
    have cyc : (Gam m A' * Gam m D * Gam m B' * (Gam m B * Gam m D * Gam m A)).trace =
        (Gam m A * Gam m A' * (Gam m D * (Gam m B' * Gam m B) * Gam m D)).trace := by
      rw [show Gam m A' * Gam m D * Gam m B' * (Gam m B * Gam m D * Gam m A) =
        (Gam m A' * (Gam m D * (Gam m B' * Gam m B) * Gam m D)) * Gam m A by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [← cyc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [mul_add, pow_add]
    ring
  simp only [e1]
  have e2 : ∑ D : Lab m, (-1 : ℂ) ^ (par D * (par B + par B')) * ((2 : ℂ) ^ m *
      (Gam m A * Gam m A' * (Gam m D * (Gam m B' * Gam m B) * Gam m D)).trace) =
      (2 : ℂ) ^ m * (Gam m A * Gam m A' * ∑ D : Lab m, (-1 : ℂ) ^ (par D * (par B + par B')) •
        (Gam m D * (Gam m B' * Gam m B) * Gam m D)).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [e2, twisted_sum]
  split_ifs with hs h1 h1
  · obtain ⟨rfl, rfl⟩ := h1
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, tr_GG, if_pos rfl,
      tr_GG, if_pos rfl]
    ring
  · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, tr_GG, tr_GG]
    by_cases hA : A = A'
    · have hB : B' ≠ B := fun hB => h1 ⟨hA.symm, hB⟩
      rw [if_neg hB]; ring
    · rw [if_neg hA]; ring
  · exfalso
    obtain ⟨rfl, rfl⟩ := h1
    apply hs
    rw [← two_mul]; exact even_two_mul _
  · have hodd : Odd (LA m B' ++ LA m B).length := by
      rw [List.length_append, length_LA, length_LA]
      have h2 := Nat.not_even_iff_odd.mp hs
      unfold par at h2
      rw [Nat.odd_iff] at h2 ⊢
      omega
    have htr : (parity m * (Gam m B' * Gam m B)).trace = 0 := by
      rw [Gam_eq m B', Gam_eq m B, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, ← pg_append,
        trace_par_pg_odd m _ hodd, smul_zero, smul_zero]
    rw [htr]
    simp

lemma rearr {α β : Type*} [Fintype α] [Fintype β] (s : β → Finset β) (f : α → α → β → β → ℂ) :
    ∑ C : α, ∑ D : α, ∑ A' : β, ∑ B' ∈ s A', f C D A' B' =
      ∑ A' : β, ∑ B' ∈ s A', ∑ C : α, ∑ D : α, f C D A' B' := by
  calc ∑ C : α, ∑ D : α, ∑ A' : β, ∑ B' ∈ s A', f C D A' B'
      = ∑ C : α, ∑ A' : β, ∑ D : α, ∑ B' ∈ s A', f C D A' B' :=
        Finset.sum_congr rfl fun C _ => Finset.sum_comm
    _ = ∑ C : α, ∑ A' : β, ∑ B' ∈ s A', ∑ D : α, f C D A' B' :=
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun A' _ => Finset.sum_comm
    _ = ∑ A' : β, ∑ C : α, ∑ B' ∈ s A', ∑ D : α, f C D A' B' := Finset.sum_comm
    _ = ∑ A' : β, ∑ B' ∈ s A', ∑ C : α, ∑ D : α, f C D A' B' :=
        Finset.sum_congr rfl fun A' _ => Finset.sum_comm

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

lemma Gam_mul_hom (m : ℕ) (e e' : Finset (Fin m)) (hdisj : Disjoint e e') (A : Lab m)
    (hA : A ⊆ Mset e) (Y : MOp m) (q : ℕ) (hY : InAlg e' Y) (hYp : HasParity q Y) :
    Gam m A * Y = ((-1 : ℂ) ^ (A.card * q)) • (Y * Gam m A) := by
  rw [Gam_mul_span m e e' hdisj A hA Y hY, par_pow_conj_hom m q _ Y hYp, Matrix.smul_mul]

lemma hom_mul_Gam (m : ℕ) (e e' : Finset (Fin m)) (hdisj : Disjoint e e') (A : Lab m)
    (hA : A ⊆ Mset e) (Y : MOp m) (q : ℕ) (hY : InAlg e' Y) (hYp : HasParity q Y) :
    Y * Gam m A = ((-1 : ℂ) ^ (A.card * q)) • (Gam m A * Y) := by
  rw [Gam_mul_hom m e e' hdisj A hA Y q hY hYp, smul_smul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul]

lemma app_termTwist (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (q : ℕ) (Z : MOp m) :
    app (termTwist e τ q) Z =
      (-Complex.I) • (termHam e τ * Z - Z * termHam e τ) +
        ∑ p : Fin 2, ∑ A ∈ Iep e p.val, ∑ B ∈ Iep e p.val,
          τ.K p A B • (((-1 : ℂ) ^ (p.val * q)) • (Gam m A * Z * Gam m B) -
            (1 / 2 : ℂ) • (Gam m B * Gam m A * Z + Z * (Gam m B * Gam m A))) := by
  unfold termTwist hamSuper
  simp only [app_add, app_smul, app_sub, app_sum, app_lr, Matrix.mul_one, Matrix.one_mul]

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

lemma graded_fact {m : ℕ} (e e' : Finset (Fin m)) (τ : TermData m)
    (hdisj : Disjoint e e') (X Y : MOp m) (q : ℕ)
    (hY : InAlg e' Y) (hYpar : HasParity q Y) :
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

/-! ### The superoperator expansion -/

lemma card_fock_c (m : ℕ) : (Fintype.card (Fock m) : ℂ) = (2 : ℂ) ^ m := by
  rw [card_fock]; push_cast; ring

lemma chi_formula (m : ℕ) (L : SOp m) (A B : Lab m) :
    chi L A B = (∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m,
      star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y) / ((2 : ℂ) ^ m) ^ 2 := by
  unfold chi frobeniusInner
  rw [card_fock_c]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [lr, leftRight, star_mul]
  ring

lemma super_expand (m : ℕ) (L : SOp m) :
    L = ∑ A : Lab m, ∑ B : Lab m, chi L A B • lr (Gam m A) (Gam m B) := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  ext ⟨i, j⟩ ⟨r, s⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, lr, leftRight, chi_formula]
  have e1 : ∑ A : Lab m, ∑ B : Lab m, (∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m,
      star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y) / ((2 : ℂ) ^ m) ^ 2 *
        (Gam m A (i, j).1 (r, s).1 * Gam m B (r, s).2 (i, j).2) =
      ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, L x y / ((2 : ℂ) ^ m) ^ 2 *
        ((∑ A : Lab m, star (Gam m A x.1 y.1) * Gam m A i r) *
          (∑ B : Lab m, star (Gam m B y.2 x.2) * Gam m B s j)) := by
    simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [rearr (fun _ : Fock m × Fock m => (Finset.univ : Finset (Fock m × Fock m)))]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    ring
  rw [e1]
  simp only [Gam_complete]
  rw [Finset.sum_eq_single (i, j)]
  · rw [Finset.sum_eq_single (r, s)]
    · simp only [and_self, if_true]
      field_simp
    · intro y _ hy
      have : ¬ (y.1 = r ∧ y.2 = s) := fun h => hy (Prod.ext h.1 h.2)
      by_cases h1 : y.1 = r
      · have h2 : ¬ y.2 = s := fun h2 => this ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    have : ¬ (x.1 = i ∧ x.2 = j) := fun h => hx (Prod.ext h.1 h.2)
    by_cases h1 : x.1 = i
    · have h2 : ¬ x.2 = j := fun h2 => this ⟨h1, h2⟩
      simp [h2]
    · simp [h1]
  · simp

lemma chi_expand (m : ℕ) (L : SOp m) (X : MOp m) :
    app L X = ∑ A : Lab m, ∑ B : Lab m, chi L A B • (Gam m A * X * Gam m B) := by
  conv_lhs => rw [super_expand m L]
  simp only [app_sum, app_smul, app_lr]


/-! ### Linearity of the coefficients -/

lemma chi_add (m : ℕ) (L1 L2 : SOp m) (A B : Lab m) :
    chi (L1 + L2) A B = chi L1 A B + chi L2 A B := by
  simp only [chi_formula, Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_div]

lemma chi_smul (m : ℕ) (c : ℂ) (L : SOp m) (A B : Lab m) : chi (c • L) A B = c * chi L A B := by
  rw [chi_formula, chi_formula, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

lemma chi_zero (m : ℕ) (A B : Lab m) : chi (0 : SOp m) A B = 0 := by
  rw [chi_formula]
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_div]

lemma chi_sum (m : ℕ) {ι : Type*} (s : Finset ι) (L : ι → SOp m) (A B : Lab m) :
    chi (∑ i ∈ s, L i) A B = ∑ i ∈ s, chi (L i) A B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, chi_add, ih]

lemma star_Gam (m : ℕ) (A : Lab m) (p q : Fock m) : star (Gam m A p q) = Gam m A q p := by
  have := congrFun (congrFun (Gam_herm m A) q) p
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma chi_lr (m : ℕ) (M N : MOp m) (A B : Lab m) :
    chi (lr M N) A B = (Gam m A * M).trace * (Gam m B * N).trace / ((2 : ℂ) ^ m) ^ 2 := by
  rw [chi_formula]
  congr 1
  simp only [lr, leftRight, star_Gam]
  have h1 : (Gam m A * M).trace = ∑ x1 : Fock m, ∑ y1 : Fock m, Gam m A y1 x1 * M x1 y1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
  have h2 : (Gam m B * N).trace = ∑ x2 : Fock m, ∑ y2 : Fock m, Gam m B x2 y2 * N y2 x2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [h1, h2, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
    Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
  ring

/-! ### Support of the coefficients of a local term -/

/-- Operators spanned by Majorana words on the modes of `e`. -/
def InW (m : ℕ) (e : Finset (Fin m)) (M : MOp m) : Prop :=
  M ∈ Submodule.span ℂ {M : MOp m | ∃ W : List (Fin (2 * m)), (∀ c ∈ W, modeOf c ∈ e) ∧ M = pg m W}

lemma tr_pg_odd_count (n : ℕ) (W : List (Fin (2 * n))) (c : Fin (2 * n)) (h : Odd (W.count c)) :
    (pg n W).trace = 0 := by
  rcases Nat.even_or_odd W.length with he | ho
  · exact trace_pg_zero n W c (Or.inl (he.add_odd h))
  · exact trace_pg_zero n W c (Or.inr ho)

lemma tr_Gam_InW (m : ℕ) (e : Finset (Fin m)) (A : Lab m) (c : Fin (2 * m)) (hc : c ∈ A)
    (hce : modeOf c ∉ e) (M : MOp m) (hM : InW m e M) : (Gam m A * M).trace = 0 := by
  unfold InW at hM
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, hW, rfl⟩ := hx
    rw [Gam_eq, Matrix.smul_mul, Matrix.trace_smul, ← pg_append]
    rw [tr_pg_odd_count m _ c, smul_zero]
    rw [List.count_append, List.count_eq_one_of_mem (LA_nodup m A) ((mem_LA m A c).mpr hc),
      List.count_eq_zero_of_not_mem (fun h => hce (hW c h))]
    exact odd_one
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

lemma InW_one (m : ℕ) (e : Finset (Fin m)) : InW m e 1 :=
  Submodule.subset_span ⟨[], by simp, by simp [pg]⟩

lemma letters_LA (m : ℕ) (e : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset e) :
    ∀ c ∈ LA m X, modeOf c ∈ e := by
  intro c hc
  rw [mem_LA] at hc
  have := hX hc
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

lemma InW_Gam (m : ℕ) (e : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset e) : InW m e (Gam m X) := by
  rw [Gam_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨LA m X, letters_LA m e X hX, rfl⟩)

lemma InW_GG (m : ℕ) (e : Finset (Fin m)) (X Y : Lab m) (hX : X ⊆ Mset e) (hY : Y ⊆ Mset e) :
    InW m e (Gam m Y * Gam m X) := by
  rw [Gam_eq m Y, Gam_eq m X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pg_append]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨LA m Y ++ LA m X, ?_, rfl⟩)
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact letters_LA m e Y hY c h
  · exact letters_LA m e X hX c h

lemma InW_termHam (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) : InW m e (termHam e τ) := by
  unfold termHam
  refine Submodule.sum_mem _ fun A hA => Submodule.smul_mem _ _ ?_
  exact InW_Gam m e A (Iep_sub m e 0 A hA).1

/-- Superoperators spanned by `M (·) N` with `M, N` words on `e`. -/
def LrSpan (m : ℕ) (e : Finset (Fin m)) (L : SOp m) : Prop :=
  L ∈ Submodule.span ℂ {L : SOp m | ∃ M N : MOp m, InW m e M ∧ InW m e N ∧ L = lr M N}

lemma chi_supp (m : ℕ) (e : Finset (Fin m)) (L : SOp m) (hL : LrSpan m e L) (A B : Lab m)
    (h : ¬ A ⊆ Mset e ∨ ¬ B ⊆ Mset e) : chi L A B = 0 := by
  unfold LrSpan at hL
  induction hL using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, N, hM, hN, rfl⟩ := hx
    rw [chi_lr]
    rcases h with h | h
    · obtain ⟨c, hc, hce⟩ := Finset.not_subset.mp h
      have hce' : modeOf c ∉ e := by simpa [Mset] using hce
      rw [tr_Gam_InW m e A c hc hce' M hM]; simp
    · obtain ⟨c, hc, hce⟩ := Finset.not_subset.mp h
      have hce' : modeOf c ∉ e := by simpa [Mset] using hce
      rw [tr_Gam_InW m e B c hc hce' N hN]; simp
  | zero => exact chi_zero m A B
  | add x y _ _ hx hy => rw [chi_add, hx, hy, add_zero]
  | smul a x _ hx => rw [chi_smul, hx, mul_zero]

lemma termTwist_LrSpan (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (q : ℕ) :
    LrSpan m e (termTwist e τ q) := by
  unfold LrSpan termTwist hamSuper
  have gen : ∀ M N : MOp m, InW m e M → InW m e N →
      lr M N ∈ Submodule.span ℂ {L : SOp m | ∃ M N : MOp m, InW m e M ∧ InW m e N ∧ L = lr M N} :=
    fun M N hM hN => Submodule.subset_span ⟨M, N, hM, hN, rfl⟩
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
    (gen _ _ (InW_termHam m e τ) (InW_one m e)) (gen _ _ (InW_one m e) (InW_termHam m e τ)))) ?_
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun A hA =>
    Submodule.sum_mem _ fun B hB => Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (gen _ _ ?_ ?_)) (Submodule.smul_mem _ _ (Submodule.add_mem _
        (gen _ _ ?_ (InW_one m e)) (gen _ _ (InW_one m e) ?_))))
  · exact InW_Gam m e A (Iep_sub m e _ A hA).1
  · exact InW_Gam m e B (Iep_sub m e _ B hB).1
  · exact InW_GG m e A B (Iep_sub m e _ A hA).1 (Iep_sub m e _ B hB).1
  · exact InW_GG m e A B (Iep_sub m e _ A hA).1 (Iep_sub m e _ B hB).1

lemma chi_term_supp (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (A B : Lab m)
    (h : chi (termSuper e τ) A B ≠ 0) : A ⊆ Mset e ∧ B ⊆ Mset e := by
  by_contra hc
  rw [not_and_or] at hc
  exact h (chi_supp m e _ (termTwist_LrSpan m e τ 0) A B hc)


/-! ### Parity covariance of local terms -/

lemma parOp_sq (m : ℕ) : parityOp m * parityOp m = 1 := par_sq m

lemma par_mul_Gam (m : ℕ) (A : Lab m) :
    parityOp m * Gam m A = ((-1 : ℂ) ^ A.card) • (Gam m A * parityOp m) := by
  calc parityOp m * Gam m A = parityOp m * Gam m A * parityOp m * parityOp m := by
        rw [Matrix.mul_assoc (parityOp m * Gam m A), parOp_sq, Matrix.mul_one]
    _ = ((-1 : ℂ) ^ A.card) • (Gam m A * parityOp m) := by
        rw [par_conj_Gam, Matrix.smul_mul]

lemma Gam_mul_par (m : ℕ) (A : Lab m) :
    Gam m A * parityOp m = ((-1 : ℂ) ^ A.card) • (parityOp m * Gam m A) := by
  rw [par_mul_Gam, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

lemma conj_sand (m : ℕ) (A B : Lab m) (Z : MOp m) :
    parityOp m * (Gam m A * Z * Gam m B) * parityOp m =
      ((-1 : ℂ) ^ A.card * (-1 : ℂ) ^ B.card) • (Gam m A * (parityOp m * Z * parityOp m) * Gam m B) := by
  rw [show parityOp m * (Gam m A * Z * Gam m B) * parityOp m =
    (parityOp m * Gam m A) * Z * (Gam m B * parityOp m) by simp only [Matrix.mul_assoc],
    par_mul_Gam m A, Gam_mul_par m B, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.mul_assoc]

lemma conj_comm_left (m : ℕ) (M Z : MOp m) (hM : parityOp m * M = M * parityOp m) :
    parityOp m * (M * Z) * parityOp m = M * (parityOp m * Z * parityOp m) := by
  rw [← Matrix.mul_assoc, hM]; simp only [Matrix.mul_assoc]

lemma conj_comm_right (m : ℕ) (M Z : MOp m) (hM : parityOp m * M = M * parityOp m) :
    parityOp m * (Z * M) * parityOp m = (parityOp m * Z * parityOp m) * M := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hM]; simp only [Matrix.mul_assoc]

lemma sign_same (m : ℕ) (A B : Lab m) (h : par A = par B) :
    (-1 : ℂ) ^ A.card * (-1 : ℂ) ^ B.card = 1 := by
  rw [neg_one_pow_card_par, neg_one_pow_card_par, h, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow]

lemma par_comm_GG (m : ℕ) (A B : Lab m) (h : par A = par B) :
    parityOp m * (Gam m B * Gam m A) = (Gam m B * Gam m A) * parityOp m := by
  rw [← Matrix.mul_assoc, par_mul_Gam, Matrix.smul_mul, Matrix.mul_assoc, par_mul_Gam,
    Matrix.mul_smul, smul_smul, mul_comm, sign_same m A B h, one_smul, Matrix.mul_assoc]

lemma par_comm_H (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) :
    parityOp m * termHam e τ = termHam e τ * parityOp m := by
  unfold termHam
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hp := (Iep_sub m e 0 A hA).2
  rw [Matrix.mul_smul, Matrix.smul_mul, par_mul_Gam, neg_one_pow_card_par, hp, pow_zero,
    one_smul]

lemma cov_add (m : ℕ) (L1 L2 : SOp m) (h1 : IsParityCov L1) (h2 : IsParityCov L2) :
    IsParityCov (L1 + L2) := by
  intro X; rw [app_add, app_add, h1, h2, Matrix.mul_add, Matrix.add_mul]

lemma cov_sub (m : ℕ) (L1 L2 : SOp m) (h1 : IsParityCov L1) (h2 : IsParityCov L2) :
    IsParityCov (L1 - L2) := by
  intro X; rw [app_sub, app_sub, h1, h2, Matrix.mul_sub, Matrix.sub_mul]

lemma cov_smul (m : ℕ) (c : ℂ) (L : SOp m) (h : IsParityCov L) : IsParityCov (c • L) := by
  intro X; rw [app_smul, app_smul, h, Matrix.mul_smul, Matrix.smul_mul]

lemma cov_sum (m : ℕ) {ι : Type*} (s : Finset ι) (L : ι → SOp m) (h : ∀ i ∈ s, IsParityCov (L i)) :
    IsParityCov (∑ i ∈ s, L i) := by
  intro X
  rw [app_sum, app_sum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i hi => h i hi X

lemma cov_lr (m : ℕ) (M N : MOp m) (s t : ℂ) (hM : parityOp m * M = s • (M * parityOp m))
    (hN : N * parityOp m = t • (parityOp m * N)) (hst : s * t = 1) : IsParityCov (lr M N) := by
  intro X
  rw [app_lr, app_lr, show parityOp m * (M * X * N) * parityOp m =
    (parityOp m * M) * X * (N * parityOp m) by simp only [Matrix.mul_assoc], hM, hN,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hst, one_smul]
  simp only [Matrix.mul_assoc]

lemma termTwist_cov (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (q : ℕ) :
    IsParityCov (termTwist e τ q) := by
  have h1l : parityOp m * (1 : MOp m) = (1 : ℂ) • ((1 : MOp m) * parityOp m) := by simp
  have h1r : (1 : MOp m) * parityOp m = (1 : ℂ) • (parityOp m * (1 : MOp m)) := by simp
  have hHl : parityOp m * termHam e τ = (1 : ℂ) • (termHam e τ * parityOp m) := by
    rw [one_smul]; exact par_comm_H m e τ
  have hHr : termHam e τ * parityOp m = (1 : ℂ) • (parityOp m * termHam e τ) := by
    rw [one_smul]; exact (par_comm_H m e τ).symm
  unfold termTwist hamSuper
  refine cov_add m _ _ (cov_smul m _ _ (cov_sub m _ _ (cov_lr m _ _ 1 1 hHl h1r (by ring))
    (cov_lr m _ _ 1 1 h1l hHr (by ring)))) ?_
  refine cov_sum m _ _ fun p _ => cov_sum m _ _ fun A hA => cov_sum m _ _ fun B hB => ?_
  have hAB : par A = par B := (Iep_sub m e _ A hA).2.trans (Iep_sub m e _ B hB).2.symm
  have hGl : parityOp m * (Gam m B * Gam m A) = (1 : ℂ) • ((Gam m B * Gam m A) * parityOp m) := by
    rw [one_smul]; exact par_comm_GG m A B hAB
  have hGr : (Gam m B * Gam m A) * parityOp m = (1 : ℂ) • (parityOp m * (Gam m B * Gam m A)) := by
    rw [one_smul]; exact (par_comm_GG m A B hAB).symm
  refine cov_smul m _ _ (cov_sub m _ _ (cov_smul m _ _ ?_) (cov_smul m _ _ (cov_add m _ _
    (cov_lr m _ _ 1 1 hGl h1r (by ring)) (cov_lr m _ _ 1 1 h1l hGr (by ring)))))
  exact cov_lr m _ _ _ _ (par_mul_Gam m A) (Gam_mul_par m B) (sign_same m A B hAB)

lemma gen_cov (m : ℕ) (D : Decomp m) : IsParityCov (gen D) := by
  intro X
  unfold gen
  rw [app_sum, app_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact termTwist_cov m e (D e) 0 X

/-! ### The twist through the coefficients, and trace annihilation -/

lemma twist_chi (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (X : MOp m) (c : Fin (2 * m))
    (hc : modeOf c ∉ e) :
    app (termTwist e τ 1) X = ∑ A : Lab m, ∑ B : Lab m,
      chi (termSuper e τ) A B • (((-1 : ℂ) ^ B.card) • (Gam m A * X * Gam m B)) := by
  have hdisj : Disjoint e {modeOf c} := Finset.disjoint_singleton_right.mpr hc
  have g := (graded_fact e {modeOf c} τ hdisj X (majorana m c) 1
    (maj_InAlg m c _ (Finset.mem_singleton_self _)) (maj_par m c)).1
  have e2 : app (termSuper e τ) (X * majorana m c) =
      (∑ A : Lab m, ∑ B : Lab m, chi (termSuper e τ) A B •
        (((-1 : ℂ) ^ B.card) • (Gam m A * X * Gam m B))) * majorana m c := by
    rw [chi_expand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hχ : chi (termSuper e τ) A B = 0
    · rw [hχ, zero_smul, zero_smul, Matrix.zero_mul]
    · have hB := (chi_term_supp m e τ A B hχ).2
      have hcB := not_mem_of_mode m e B hB c hc
      rw [Matrix.smul_mul, Matrix.smul_mul]
      congr 1
      rw [show Gam m A * (X * majorana m c) * Gam m B =
        Gam m A * X * (majorana m c * Gam m B) by simp only [Matrix.mul_assoc],
        maj_mul_Gam m c B hcB, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
  rw [g] at e2
  calc app (termTwist e τ 1) X = app (termTwist e τ 1) X * majorana m c * majorana m c := by
        rw [Matrix.mul_assoc, maj_sq, Matrix.mul_one]
    _ = _ := by rw [e2, Matrix.mul_assoc, maj_sq, Matrix.mul_one]

lemma tr_term (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (X : MOp m) :
    (app (termSuper e τ) X).trace = 0 := by
  rw [termSuper, app_termTwist, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm (termHam e τ) X, sub_self, smul_zero, zero_add, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add,
    mul_zero, pow_zero, one_smul, Matrix.trace_mul_comm (Gam m A * X) (Gam m B),
    Matrix.trace_mul_comm X (Gam m B * Gam m A), ← Matrix.mul_assoc]
  simp only [smul_eq_mul]
  ring

lemma sum_chi_diag (m : ℕ) (L : SOp m) :
    ∑ A : Lab m, chi L A A = (app L 1).trace / (2 : ℂ) ^ m := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [chi_expand, Matrix.trace_sum, eq_div_iff hd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Matrix.trace_sum, Finset.sum_eq_single A]
  · rw [Matrix.trace_smul, Matrix.mul_one, tr_GG, if_pos rfl, smul_eq_mul]
  · intro B _ hB
    rw [Matrix.trace_smul, Matrix.mul_one, tr_GG, if_neg (Ne.symm hB), smul_zero]
  · simp


/-! ### Word bookkeeping -/

lemma count_LA (m : ℕ) (X : Lab m) (x : Fin (2 * m)) :
    (LA m X).count x = if x ∈ X then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem (LA_nodup m X) ((mem_LA m X x).mpr h)
  · exact List.count_eq_zero_of_not_mem (fun h' => h ((mem_LA m X x).mp h'))

lemma pg_single (m : ℕ) (a : Fin (2 * m)) : majorana m a = (1 : ℂ) • pg m [a] := by
  simp [pg]

lemma tr4_zero (m : ℕ) (W1 W2 W3 W4 : List (Fin (2 * m))) (c1 c2 c3 c4 : ℂ) (x : Fin (2 * m))
    (h : Odd (W1.count x + W2.count x + W3.count x + W4.count x)) :
    ((c1 • pg m W1) * (c2 • pg m W2) * (c3 • pg m W3) * (c4 • pg m W4)).trace = 0 := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, ← pg_append]
  rw [tr_pg_odd_count m _ x, smul_zero]
  simpa [List.count_append, add_assoc] using h

lemma tr5_zero (m : ℕ) (W1 W2 W3 W4 W5 : List (Fin (2 * m))) (c1 c2 c3 c4 c5 : ℂ)
    (x : Fin (2 * m))
    (h : Odd (W1.count x + W2.count x + W3.count x + W4.count x + W5.count x)) :
    ((c1 • pg m W1) * (c2 • pg m W2) * (c3 • pg m W3) * (c4 • pg m W4) * (c5 • pg m W5)).trace
      = 0 := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, ← pg_append]
  rw [tr_pg_odd_count m _ x, smul_zero]
  simpa [List.count_append, add_assoc] using h

lemma tr6_zero (m : ℕ) (W1 W2 W3 W4 W5 W6 : List (Fin (2 * m))) (c1 c2 c3 c4 c5 c6 : ℂ)
    (x : Fin (2 * m))
    (h : Odd (W1.count x + W2.count x + W3.count x + W4.count x + W5.count x + W6.count x)) :
    ((c1 • pg m W1) * (c2 • pg m W2) * (c3 • pg m W3) * (c4 • pg m W4) * (c5 • pg m W5) *
      (c6 • pg m W6)).trace = 0 := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, ← pg_append]
  rw [tr_pg_odd_count m _ x, smul_zero]
  simpa [List.count_append, add_assoc] using h


/-! ### Termwise trace identities -/

lemma hJint (m : ℕ) (a : Fin (2 * m)) (X : Lab m) :
    Jint a X = if par X = 0 then Gam m X else Complex.I • (Gam m X * majorana m a) := rfl

lemma maj_sq' (m : ℕ) (a : Fin (2 * m)) (M : MOp m) : majorana m a * (majorana m a * M) = M := by
  rw [← Matrix.mul_assoc, maj_sq, Matrix.one_mul]

/-- Shape lemmas for the products appearing in `tr[J_C Γ_A J_D Γ_B]`. -/
lemma shape01 (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) :
    Gam m C * (Gam m A * (Complex.I • (Gam m D * majorana m a)) * Gam m B) =
      Complex.I • (Gam m C * Gam m A * Gam m D * majorana m a * Gam m B) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

lemma shape10 (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) :
    (Complex.I • (Gam m C * majorana m a)) * (Gam m A * Gam m D * Gam m B) =
      Complex.I • (Gam m C * majorana m a * Gam m A * Gam m D * Gam m B) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

lemma shape11 (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) :
    (Complex.I • (Gam m C * majorana m a)) * (Gam m A * (Complex.I • (Gam m D * majorana m a)) *
      Gam m B) = (Complex.I * Complex.I) •
        (Gam m C * majorana m a * Gam m A * Gam m D * majorana m a * Gam m B) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul]

lemma T_II (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) (haA : a ∉ A) (haB : a ∉ B) (haC : a ∉ C)
    (haD : a ∉ D) (hAB : par A = par B) :
    (Jint a C * (Gam m A * Jint a D * Gam m B)).trace =
      (-1 : ℂ) ^ (par D * par B) * (Gam m C * Gam m A * Gam m D * Gam m B).trace := by
  rw [hJint, hJint]
  rcases par_lt m C with hC | hC <;> rcases par_lt m D with hD | hD
  · rw [if_pos hC, if_pos hD, hD, zero_mul, pow_zero, one_mul]
    simp only [Matrix.mul_assoc]
  · rw [if_pos hC, if_neg (by omega), shape01, Matrix.trace_smul,
      quad_trace_odd m C A D B (by omega) hAB, mul_zero]
    rw [Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, pg_single,
      tr5_zero m _ _ _ _ _ _ _ _ _ _ a, smul_zero]
    simp [count_LA, haA, haB, haC, haD]
  · rw [if_neg (by omega), if_pos hD, shape10, Matrix.trace_smul,
      quad_trace_odd m C A D B (by omega) hAB, mul_zero]
    rw [Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, pg_single,
      tr5_zero m _ _ _ _ _ _ _ _ _ _ a, smul_zero]
    simp [count_LA, haA, haB, haC, haD]
  · rw [if_neg (by omega), if_neg (by omega), shape11, hD, one_mul, Complex.I_mul_I]
    have e2 : Gam m C * majorana m a * Gam m A * Gam m D * majorana m a * Gam m B =
        ((-1 : ℂ) ^ A.card * (-1 : ℂ) ^ D.card) • (Gam m C * Gam m A * Gam m D * Gam m B) := by
      rw [show Gam m C * majorana m a * Gam m A * Gam m D * majorana m a * Gam m B =
        Gam m C * ((majorana m a * Gam m A) * (Gam m D * (majorana m a * Gam m B))) by
          simp only [Matrix.mul_assoc], maj_mul_Gam m a A haA, Matrix.smul_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (majorana m a) (Gam m D), maj_mul_Gam m a D haD, Matrix.smul_mul,
        Matrix.mul_assoc, maj_sq']
      simp only [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [e2]
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_neg, neg_smul, one_smul]
    rw [neg_one_pow_card_par m D, hD, ← hAB, neg_one_pow_card_par m A]
    ring


lemma mode_mem_of_sub (m : ℕ) (S : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset S) (x : Fin (2 * m))
    (hx : x ∈ X) : modeOf x ∈ S := by
  have := hX hx
  simpa [Mset] using this

lemma not_mem_of_disj (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (X : Lab m)
    (hX : X ⊆ Mset e) (x : Fin (2 * m)) (hx : modeOf x ∈ R) : x ∉ X := by
  intro h
  exact Finset.disjoint_left.mp hdisj (mode_mem_of_sub m e X hX x h) hx

lemma symm_witness (m : ℕ) (C D : Lab m) (h : C ≠ D) :
    ∃ x, (x ∈ C ∧ x ∉ D) ∨ (x ∉ C ∧ x ∈ D) := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ symmDiff C D := by
    by_contra hc; push Not at hc
    exact h (Finset.symmDiff_eq_empty.mp (Finset.eq_empty_of_forall_notMem hc))
  rw [Finset.mem_symmDiff] at hx
  rcases hx with h | h
  · exact ⟨x, Or.inl h⟩
  · exact ⟨x, Or.inr ⟨h.2, h.1⟩⟩

lemma count_single_ne (m : ℕ) (a x : Fin (2 * m)) (h : x ≠ a) : [a].count x = 0 :=
  List.count_eq_zero_of_not_mem (by simp [h])

lemma T_III_b (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (a : Fin (2 * m))
    (ha : modeOf a ∈ e) (C A D B : Lab m) (hA : A ⊆ Mset e) (hB : B ⊆ Mset e)
    (hC : C ⊆ Mset R) (hD : D ⊆ Mset R) (hCD : par C ≠ par D) :
    (Jint a C * (Gam m A * Jint a D * Gam m B)).trace = 0 := by
  have hne : C ≠ D := fun h => hCD (h ▸ rfl)
  obtain ⟨x, hx⟩ := symm_witness m C D hne
  have hxR : modeOf x ∈ R := by
    rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact mode_mem_of_sub m R C hC x h1
    · exact mode_mem_of_sub m R D hD x h2
  have hxA := not_mem_of_disj m e R hdisj A hA x hxR
  have hxB := not_mem_of_disj m e R hdisj B hB x hxR
  have hxa : x ≠ a := fun h => Finset.disjoint_left.mp hdisj (h ▸ ha) hxR
  have hodd : (if x ∈ C then 1 else 0) + (if x ∈ D then 1 else 0) = 1 := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rw [hJint, hJint]
  rcases par_lt m C with hC0 | hC0 <;> rcases par_lt m D with hD0 | hD0
  · exact absurd (hC0.trans hD0.symm) hCD
  · rw [if_pos hC0, if_neg (by omega), shape01, Matrix.trace_smul, Gam_eq m C, Gam_eq m A,
      Gam_eq m D, Gam_eq m B, pg_single, tr5_zero m _ _ _ _ _ _ _ _ _ _ x, smul_zero]
    simp only [count_LA, if_neg hxA, if_neg hxB, count_single_ne m a x hxa, add_zero]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, odd_one]
  · rw [if_neg (by omega), if_pos hD0, shape10, Matrix.trace_smul, Gam_eq m C, Gam_eq m A,
      Gam_eq m D, Gam_eq m B, pg_single, tr5_zero m _ _ _ _ _ _ _ _ _ _ x, smul_zero]
    simp only [count_LA, if_neg hxA, if_neg hxB, count_single_ne m a x hxa, add_zero]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, odd_one]
  · exact absurd (hC0.trans hD0.symm) hCD


lemma T_III_c (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (a : Fin (2 * m))
    (ha : modeOf a ∈ e) (C A D B : Lab m) (hA : A ⊆ Mset e) (hB : B ⊆ Mset e)
    (hC : C ⊆ Mset R) (hD : D ⊆ Mset R) (hC1 : par C = 1) (hD1 : par D = 1) (hne : C ≠ D) :
    (Jint a C * (Gam m A * Jint a D * Gam m B)).trace = 0 ∧
      (Gam m C * Gam m A * Gam m D * Gam m B).trace = 0 := by
  obtain ⟨x, hx⟩ := symm_witness m C D hne
  have hxR : modeOf x ∈ R := by
    rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact mode_mem_of_sub m R C hC x h1
    · exact mode_mem_of_sub m R D hD x h2
  have hxA := not_mem_of_disj m e R hdisj A hA x hxR
  have hxB := not_mem_of_disj m e R hdisj B hB x hxR
  have hxa : x ≠ a := fun h => Finset.disjoint_left.mp hdisj (h ▸ ha) hxR
  constructor
  · rw [hJint, hJint, if_neg (by omega), if_neg (by omega), shape11, Matrix.trace_smul,
      Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, pg_single,
      tr6_zero m _ _ _ _ _ _ _ _ _ _ _ _ x, smul_zero]
    simp only [count_LA, if_neg hxA, if_neg hxB, count_single_ne m a x hxa, add_zero]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, odd_one]
  · rw [Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, tr4_zero m _ _ _ _ _ _ _ _ x]
    simp only [count_LA, if_neg hxA, if_neg hxB, add_zero]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, odd_one]

lemma disj_lab (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (A C : Lab m)
    (hA : A ⊆ Mset e) (hC : C ⊆ Mset R) : Disjoint A C := by
  rw [Finset.disjoint_left]
  intro x hxA hxC
  exact Finset.disjoint_left.mp hdisj (mode_mem_of_sub m e A hA x hxA)
    (mode_mem_of_sub m R C hC x hxC)

lemma T_III_d (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (a : Fin (2 * m))
    (ha : modeOf a ∈ e) (C A B : Lab m) (hA : A ⊆ Mset e) (hC : C ⊆ Mset R) (hC1 : par C = 1) :
    (Jint a C * (Gam m A * Jint a C * Gam m B)).trace =
        (-1 : ℂ) ^ A.card * (majorana m a * Gam m A * majorana m a * Gam m B).trace ∧
      (Gam m C * Gam m A * Gam m C * Gam m B).trace = (-1 : ℂ) ^ A.card * (Gam m A * Gam m B).trace := by
  have hAC := disj_lab m e R hdisj A C hA hC
  have haC : a ∉ C := fun h => Finset.disjoint_left.mp hdisj ha (mode_mem_of_sub m R C hC a h)
  have hsC : (-1 : ℂ) ^ C.card = -1 := by rw [neg_one_pow_card_par, hC1, pow_one]
  have hsAC : (-1 : ℂ) ^ (A.card * C.card) = (-1 : ℂ) ^ A.card := by
    rw [mul_comm, pow_mul, hsC]
  constructor
  · rw [hJint, if_neg (by omega), shape11]
    have e1 : Gam m C * majorana m a * Gam m A * Gam m C * majorana m a * Gam m B =
        ((-1 : ℂ) ^ (A.card * C.card) * (-1 : ℂ) ^ C.card) •
          (majorana m a * Gam m A * majorana m a * Gam m B) := by
      calc Gam m C * majorana m a * Gam m A * Gam m C * majorana m a * Gam m B
          = Gam m C * (majorana m a * ((Gam m A * Gam m C) * (majorana m a * Gam m B))) := by
            simp only [Matrix.mul_assoc]
        _ = Gam m C * (majorana m a * ((((-1 : ℂ) ^ (A.card * C.card)) • (Gam m C * Gam m A)) *
              (majorana m a * Gam m B))) := by rw [Gam_comm_disjoint m A C hAC]
        _ = ((-1 : ℂ) ^ (A.card * C.card)) • (Gam m C * ((majorana m a * Gam m C) *
              (Gam m A * (majorana m a * Gam m B)))) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ (A.card * C.card)) • (Gam m C * ((((-1 : ℂ) ^ C.card) •
              (Gam m C * majorana m a)) * (Gam m A * (majorana m a * Gam m B)))) := by
            rw [maj_mul_Gam m a C haC]
        _ = ((-1 : ℂ) ^ (A.card * C.card) * (-1 : ℂ) ^ C.card) •
              ((Gam m C * Gam m C) * (majorana m a * (Gam m A * (majorana m a * Gam m B)))) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = _ := by rw [Gam_sq, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [e1, smul_smul, Matrix.trace_smul, smul_eq_mul, hsAC, hsC, Complex.I_mul_I]
    try ring
  · have e2 : Gam m C * Gam m A * Gam m C * Gam m B =
        ((-1 : ℂ) ^ (A.card * C.card)) • (Gam m A * Gam m B) := by
      rw [show Gam m C * Gam m A * Gam m C * Gam m B = Gam m C * ((Gam m A * Gam m C) * Gam m B) by
        simp only [Matrix.mul_assoc], Gam_comm_disjoint m A C hAC, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Gam_sq, Matrix.one_mul]
    rw [e2, Matrix.trace_smul, smul_eq_mul, hsAC]


/-! ### Per-term comparison -/

lemma termSuper_cov (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) : IsParityCov (termSuper e τ) :=
  termTwist_cov m e τ 0

/-- The right side of (28), linear in `L`. -/
noncomputable def LamChi (m : ℕ) (L : SOp m) (C D : Lab m) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
    (-1 : ℂ) ^ (par D * par B) * chi L A B * (Gam m C * Gam m A * Gam m D * Gam m B).trace

lemma LamInt_expand (m : ℕ) (L : SOp m) (a : Fin (2 * m)) (C D : Lab m) :
    LamInt L a C D = ((2 : ℂ) ^ m)⁻¹ * ∑ A : Lab m, ∑ B : Lab m,
      chi L A B * (Jint a C * (Gam m A * Jint a D * Gam m B)).trace := by
  unfold LamInt
  rw [chi_expand, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

lemma LamChi_full (m : ℕ) (L : SOp m) (hL : IsParityCov L) (C D : Lab m) :
    LamChi m L C D = ((2 : ℂ) ^ m)⁻¹ * ∑ A : Lab m, ∑ B : Lab m,
      (-1 : ℂ) ^ (par D * par B) * chi L A B * (Gam m C * Gam m A * Gam m D * Gam m B).trace := by
  unfold LamChi
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rfl
  · rw [chi_par_zero m L hL A B h]; ring

lemma T00 (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) (hC : par C = 0) (hD : par D = 0) :
    (Jint a C * (Gam m A * Jint a D * Gam m B)).trace =
      (-1 : ℂ) ^ (par D * par B) * (Gam m C * Gam m A * Gam m D * Gam m B).trace := by
  rw [hJint, hJint, if_pos hC, if_pos hD, hD, zero_mul, pow_zero, one_mul]
  simp only [Matrix.mul_assoc]

lemma chi_par_eq (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (A B : Lab m)
    (h : chi (termSuper e τ) A B ≠ 0) : par A = par B := by
  by_contra hc
  exact h (chi_par_zero m _ (termTwist_cov m e τ 0) A B hc)

lemma term_II (m : ℕ) (e R : Finset (Fin m)) (τ : TermData m) (a : Fin (2 * m))
    (hx : modeOf a ∉ e) (haR : modeOf a ∉ R) (C D : Lab m) (hC : C ⊆ Mset R) (hD : D ⊆ Mset R) :
    LamInt (termSuper e τ) a C D = LamChi m (termSuper e τ) C D := by
  rw [LamInt_expand, LamChi_full m _ (termSuper_cov m e τ)]
  congr 1
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  by_cases hχ : chi (termSuper e τ) A B = 0
  · rw [hχ]; ring
  · obtain ⟨hA, hB⟩ := chi_term_supp m e τ A B hχ
    have hAB := chi_par_eq m e τ A B hχ
    have haC : a ∉ C := fun h => haR (mode_mem_of_sub m R C hC a h)
    have haD : a ∉ D := fun h => haR (mode_mem_of_sub m R D hD a h)
    rw [T_II m a C A D B (not_mem_of_mode m e A hA a hx) (not_mem_of_mode m e B hB a hx) haC haD hAB]
    ring

lemma odd_nonempty (m : ℕ) (C : Lab m) (h : par C = 1) : ∃ c, c ∈ C := by
  by_contra hc
  push Not at hc
  have : C = ∅ := Finset.eq_empty_of_forall_notMem hc
  rw [this] at h
  simp [par] at h

lemma term_III (m : ℕ) (e R : Finset (Fin m)) (τ : TermData m) (a : Fin (2 * m))
    (hx : modeOf a ∈ e) (hdisj : Disjoint e R) (C D : Lab m) (hC : C ⊆ Mset R) (hD : D ⊆ Mset R) :
    LamInt (termSuper e τ) a C D = LamChi m (termSuper e τ) C D +
      oddDiag C D * (((2 : ℂ) ^ m)⁻¹ *
        (majorana m a * app (termTwist e τ 1) (majorana m a)).trace) := by
  rw [LamInt_expand, LamChi_full m _ (termSuper_cov m e τ)]
  by_cases hCD : par C = par D
  · rcases par_lt m C with hC0 | hC1
    · -- even case
      have hD0 : par D = 0 := hCD ▸ hC0
      have hod : oddDiag C D = 0 := by simp [oddDiag, hC0]
      rw [hod, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      rw [T00 m a C A D B hC0 hD0]; ring
    · have hD1 : par D = 1 := hCD ▸ hC1
      by_cases hne : C = D
      · subst hne
        have hod : oddDiag C C = 1 := by simp [oddDiag, hC1]
        rw [hod, one_mul]
        obtain ⟨c, hc⟩ := odd_nonempty m C hC1
        have hce : modeOf c ∉ e := fun h =>
          Finset.disjoint_left.mp hdisj h (mode_mem_of_sub m R C hC c hc)
        -- the χ-side vanishes
        have hchi0 : ∑ A : Lab m, ∑ B : Lab m, (-1 : ℂ) ^ (par C * par B) * chi (termSuper e τ) A B *
            (Gam m C * Gam m A * Gam m C * Gam m B).trace = 0 := by
          have step : ∀ A : Lab m, ∑ B : Lab m, (-1 : ℂ) ^ (par C * par B) * chi (termSuper e τ) A B *
              (Gam m C * Gam m A * Gam m C * Gam m B).trace =
              chi (termSuper e τ) A A * (2 : ℂ) ^ m := by
            intro A
            rw [Finset.sum_eq_single A]
            · by_cases hχ : chi (termSuper e τ) A A = 0
              · rw [hχ]; ring
              · have hA := (chi_term_supp m e τ A A hχ).1
                rw [(T_III_d m e R hdisj a hx C A A hA hC hC1).2, tr_GG, if_pos rfl, hC1, one_mul,
                  neg_one_pow_card_par m A]
                have : ((-1 : ℂ) ^ par A) * ((-1 : ℂ) ^ par A) = 1 := by
                  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
                linear_combination (chi (termSuper e τ) A A * (2 : ℂ) ^ m) * this
            · intro B _ hB
              by_cases hχ : chi (termSuper e τ) A B = 0
              · rw [hχ]; ring
              · have hA := (chi_term_supp m e τ A B hχ).1
                rw [(T_III_d m e R hdisj a hx C A B hA hC hC1).2, tr_GG, if_neg (Ne.symm hB)]
                ring
            · simp
          simp only [step]
          rw [← Finset.sum_mul, sum_chi_diag, tr_term, zero_div, zero_mul]
        rw [hchi0, mul_zero, zero_add, twist_chi m e τ (majorana m a) c hce, Matrix.mul_sum,
          Matrix.trace_sum]
        congr 1
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        by_cases hχ : chi (termSuper e τ) A B = 0
        · rw [hχ]; simp
        · have hA := (chi_term_supp m e τ A B hχ).1
          have hAB := chi_par_eq m e τ A B hχ
          rw [(T_III_d m e R hdisj a hx C A B hA hC hC1).1, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
            neg_one_pow_card_par m A, neg_one_pow_card_par m B, hAB]
          simp only [Matrix.mul_assoc]
          try ring
      · have hod : oddDiag C D = 0 := by simp [oddDiag, hne]
        rw [hod, zero_mul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
        by_cases hχ : chi (termSuper e τ) A B = 0
        · rw [hχ]; ring
        · obtain ⟨hA, hB⟩ := chi_term_supp m e τ A B hχ
          obtain ⟨h1, h2⟩ := T_III_c m e R hdisj a hx C A D B hA hB hC hD hC1 hD1 hne
          rw [h1, h2]; ring
  · have hod : oddDiag C D = 0 := by
      simp only [oddDiag]
      rw [if_neg]
      rintro ⟨h1, h2, _⟩
      exact hCD (h1.trans h2.symm)
    rw [hod, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    by_cases hχ : chi (termSuper e τ) A B = 0
    · rw [hχ]; ring
    · obtain ⟨hA, hB⟩ := chi_term_supp m e τ A B hχ
      have hAB := chi_par_eq m e τ A B hχ
      rw [T_III_b m e R hdisj a hx C A D B hA hB hC hD hCD,
        quad_trace_odd m C A D B hCD hAB]
      ring


lemma rearr3 {α β γ : Type*} [Fintype α] [Fintype γ] (s : α → Finset β) (F : α → β → γ → ℂ) :
    ∑ x : α, ∑ y ∈ s x, ∑ z : γ, F x y z = ∑ z : γ, ∑ x : α, ∑ y ∈ s x, F x y z := by
  calc ∑ x : α, ∑ y ∈ s x, ∑ z : γ, F x y z = ∑ x : α, ∑ z : γ, ∑ y ∈ s x, F x y z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z : γ, ∑ x : α, ∑ y ∈ s x, F x y z := Finset.sum_comm

lemma LamInt_zero (m : ℕ) (a : Fin (2 * m)) (C D : Lab m) : LamInt (0 : SOp m) a C D = 0 := by
  unfold LamInt
  rw [app_zero_left, Matrix.mul_zero, Matrix.trace_zero, mul_zero]

lemma LamChi_zero (m : ℕ) (C D : Lab m) : LamChi m (0 : SOp m) C D = 0 := by
  unfold LamChi
  simp only [chi_zero, mul_zero, zero_mul, Finset.sum_const_zero]


/-! ### Coefficients of a local term -/

lemma tr_Gam_one (m : ℕ) (X : Lab m) (hX : X ≠ ∅) : (Gam m X * 1).trace = 0 := by
  rw [← Gam_empty m, tr_GG, if_neg hX]

lemma tr_Gam (m : ℕ) (X : Lab m) (hX : X ≠ ∅) : (Gam m X).trace = 0 := by
  have := tr_Gam_one m X hX; rwa [Matrix.mul_one] at this

lemma tr_Gam_GG (m : ℕ) (X A : Lab m) : (Gam m X * Gam m A).trace = if X = A then (2 : ℂ) ^ m else 0 :=
  tr_GG m X A

lemma tr_H (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (X : Lab m) :
    (Gam m X * termHam e τ).trace = if X ∈ Iep e 0 then (2 : ℂ) ^ m * (τ.h X : ℂ) else 0 := by
  unfold termHam
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, tr_GG, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs <;> ring

lemma one_trace (m : ℕ) : (1 : MOp m).trace = (2 : ℂ) ^ m := by
  rw [Matrix.trace_one, card_fock]; push_cast; ring

lemma chi_sub' (m : ℕ) (L1 L2 : SOp m) (A B : Lab m) :
    chi (L1 - L2) A B = chi L1 A B - chi L2 A B := by
  rw [sub_eq_add_neg, chi_add, ← neg_one_smul ℂ L2, chi_smul]; ring

/-- The off-identity coefficients of a local term are the Kossakowski entries. -/
lemma chi_term_K (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (A B : Lab m) (hA : A ≠ ∅)
    (hB : B ≠ ∅) :
    chi (termSuper e τ) A B = ∑ p : Fin 2,
      (if A ∈ Iep e p.val ∧ B ∈ Iep e p.val then τ.K p A B else 0) := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold termSuper termTwist hamSuper
  simp only [chi_add, chi_smul, chi_sub', chi_sum, chi_lr, tr_Gam_one m B hB, tr_Gam_one m A hA,
    mul_zero, zero_mul, zero_div, sub_zero, zero_add, add_zero, sub_self, mul_pow, pow_zero,
    one_mul, mul_one, zero_sub, neg_zero, Matrix.one_mul, tr_Gam m A hA, tr_Gam m B hB]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he : ∀ x1 x2 : Lab m, τ.K p x1 x2 *
      ((Gam m A * Gam m x1).trace * (Gam m B * Gam m x2).trace / ((2 : ℂ) ^ m) ^ 2) =
        if A = x1 then (if B = x2 then τ.K p x1 x2 else 0) else 0 := by
    intro x1 x2
    rw [tr_GG, tr_GG]
    split_ifs <;> field_simp <;> ring
  simp only [he]
  have inner : ∀ x : Lab m, (∑ x1 ∈ Iep e p.val, if A = x then (if B = x1 then τ.K p x x1 else 0) else 0) =
      if A = x then (if B ∈ Iep e p.val then τ.K p x B else 0) else 0 := by
    intro x
    by_cases h1 : A = x
    · simp only [if_pos h1]; rw [Finset.sum_ite_eq]
    · simp only [if_neg h1, Finset.sum_const_zero]
  simp only [inner]
  rw [Finset.sum_ite_eq]
  by_cases h1 : A ∈ Iep e p.val <;> by_cases h2 : B ∈ Iep e p.val <;> simp [h1, h2]


lemma phi_lr (m : ℕ) (M N : MOp m) (A : Lab m) :
    chi (lr M N) A ∅ - chi (lr M N) ∅ A =
      ((Gam m A * M).trace * N.trace - M.trace * (Gam m A * N).trace) / ((2 : ℂ) ^ m) ^ 2 := by
  rw [chi_lr, chi_lr, Gam_empty, Matrix.one_mul, Matrix.one_mul]
  ring

lemma Iep_ne (m : ℕ) (e : Finset (Fin m)) (p : ℕ) (X : Lab m) (hX : X ∈ Iep e p) : X ≠ ∅ := by
  simp only [Iep, Finset.mem_filter] at hX; exact hX.2.1

/-- The Hamiltonian coefficients are recovered from the antisymmetric identity coefficients. -/
lemma chi_term_h (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (A : Lab m) (hA : A ≠ ∅) :
    chi (termSuper e τ) A ∅ - chi (termSuper e τ) ∅ A =
      -2 * Complex.I * (if A ∈ Iep e 0 then (τ.h A : ℂ) else 0) := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have lin_add : ∀ L1 L2 : SOp m, chi (L1 + L2) A ∅ - chi (L1 + L2) ∅ A =
      (chi L1 A ∅ - chi L1 ∅ A) + (chi L2 A ∅ - chi L2 ∅ A) := by
    intro L1 L2; rw [chi_add, chi_add]; ring
  have lin_sub : ∀ L1 L2 : SOp m, chi (L1 - L2) A ∅ - chi (L1 - L2) ∅ A =
      (chi L1 A ∅ - chi L1 ∅ A) - (chi L2 A ∅ - chi L2 ∅ A) := by
    intro L1 L2; rw [chi_sub', chi_sub']; ring
  have lin_smul : ∀ (c : ℂ) (L : SOp m), chi (c • L) A ∅ - chi (c • L) ∅ A =
      c * (chi L A ∅ - chi L ∅ A) := by
    intro c L; rw [chi_smul, chi_smul]; ring
  have lin_sum : ∀ {ι : Type} (s : Finset ι) (L : ι → SOp m),
      chi (∑ i ∈ s, L i) A ∅ - chi (∑ i ∈ s, L i) ∅ A = ∑ i ∈ s, (chi (L i) A ∅ - chi (L i) ∅ A) := by
    intro ι s L; rw [chi_sum, chi_sum, Finset.sum_sub_distrib]
  unfold termSuper termTwist hamSuper
  rw [lin_add, lin_smul, lin_sub, phi_lr, phi_lr, lin_sum]
  have hdiss : ∀ p : Fin 2, ∑ x ∈ Iep e p.val, ∑ y ∈ Iep e p.val,
      (chi (τ.K p x y • (((-1 : ℂ) ^ (p.val * 0)) • lr (Gam m x) (Gam m y) -
        (1 / 2 : ℂ) • (lr (Gam m y * Gam m x) 1 + lr 1 (Gam m y * Gam m x)))) A ∅ -
       chi (τ.K p x y • (((-1 : ℂ) ^ (p.val * 0)) • lr (Gam m x) (Gam m y) -
        (1 / 2 : ℂ) • (lr (Gam m y * Gam m x) 1 + lr 1 (Gam m y * Gam m x)))) ∅ A) = 0 := by
    intro p
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    rw [lin_smul, lin_sub, lin_smul, lin_smul, lin_add, phi_lr, phi_lr, phi_lr,
      tr_Gam m x (Iep_ne m e _ x hx), tr_Gam m y (Iep_ne m e _ y hy)]
    ring
  have hsum : ∑ p : Fin 2, ∑ x ∈ Iep e p.val, ∑ y ∈ Iep e p.val,
      (chi (τ.K p x y • (((-1 : ℂ) ^ (p.val * 0)) • lr (Gam m x) (Gam m y) -
        (1 / 2 : ℂ) • (lr (Gam m y * Gam m x) 1 + lr 1 (Gam m y * Gam m x)))) A ∅ -
       chi (τ.K p x y • (((-1 : ℂ) ^ (p.val * 0)) • lr (Gam m x) (Gam m y) -
        (1 / 2 : ℂ) • (lr (Gam m y * Gam m x) 1 + lr 1 (Gam m y * Gam m x)))) ∅ A) = 0 :=
    Finset.sum_eq_zero fun p _ => hdiss p
  simp only [lin_sum]
  rw [hsum, add_zero, tr_Gam_one m A hA, one_trace, tr_H]
  split_ifs
  · field_simp; ring
  · simp


/-! ### Hilbert–Schmidt and Frobenius estimates -/

/-- The squared (unnormalized) Frobenius norm of a superoperator matrix. -/
noncomputable def frob (m : ℕ) (M : SOp m) : ℝ :=
  ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, ‖M x y‖ ^ 2

lemma frob_nonneg (m : ℕ) (M : SOp m) : 0 ≤ frob m M := by
  unfold frob; positivity

lemma hs_sq (m : ℕ) (X : MOp m) : hsNorm X ^ 2 = ∑ i : Fock m, ∑ j : Fock m, ‖X i j‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fock m, ∑ j : Fock m, Complex.normSq (X i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h1 : hsNorm X ^ 2 = ∑ i : Fock m, ∑ j : Fock m, Complex.normSq (X i j) := Real.sq_sqrt hnn
  rw [h1]
  simp only [Complex.normSq_eq_norm_sq]

lemma hs_nonneg (m : ℕ) (X : MOp m) : 0 ≤ hsNorm X := Real.sqrt_nonneg _

lemma cs_pairs (m : ℕ) (a b : Fock m × Fock m → ℂ) :
    ‖∑ y : Fock m × Fock m, a y * b y‖ ^ 2 ≤
      (∑ y : Fock m × Fock m, ‖a y‖ ^ 2) * ∑ y : Fock m × Fock m, ‖b y‖ ^ 2 := by
  have h1 : ‖∑ y : Fock m × Fock m, a y * b y‖ ≤ ∑ y : Fock m × Fock m, ‖a y‖ * ‖b y‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, le_refl]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fock m × Fock m))
    (fun y => ‖a y‖) (fun y => ‖b y‖)
  calc ‖∑ y : Fock m × Fock m, a y * b y‖ ^ 2 ≤ (∑ y : Fock m × Fock m, ‖a y‖ * ‖b y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma app_hs_le (m : ℕ) (M : SOp m) (X : MOp m) :
    hsNorm (app M X) ≤ Real.sqrt (frob m M) * hsNorm X := by
  have key : hsNorm (app M X) ^ 2 ≤ frob m M * hsNorm X ^ 2 := by
    rw [hs_sq, hs_sq]
    have hX : ∑ i : Fock m, ∑ j : Fock m, ‖X i j‖ ^ 2 =
        ∑ y : Fock m × Fock m, ‖X y.1 y.2‖ ^ 2 :=
      (Fintype.sum_prod_type (fun y : Fock m × Fock m => ‖X y.1 y.2‖ ^ 2)).symm
    rw [hX]
    have happ : ∀ i j : Fock m, app M X i j = ∑ y : Fock m × Fock m, M (i, j) y * X y.1 y.2 := by
      intro i j
      show (∑ r, ∑ s, M (i, j) (r, s) * X r s) = _
      rw [Fintype.sum_prod_type]
    simp only [happ]
    unfold frob
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => cs_pairs m (fun y => M (i, j) y) (fun y => X y.1 y.2)
  have h0 : 0 ≤ Real.sqrt (frob m M) * hsNorm X := mul_nonneg (Real.sqrt_nonneg _) (hs_nonneg m X)
  rw [← Real.sqrt_sq (hs_nonneg m (app M X)), ← Real.sqrt_sq h0]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt (frob_nonneg m M)]
  exact key

lemma hs_pos (m : ℕ) (X : MOp m) (hX : X ≠ 0) : 0 < hsNorm X := by
  unfold hsNorm
  apply Real.sqrt_pos.mpr
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hc; push Not at hc; exact hX (Matrix.ext hc)
  have h1 : 0 < Complex.normSq (X i j) := Complex.normSq_pos.mpr hij
  calc (0 : ℝ) < Complex.normSq (X i j) := h1
    _ ≤ ∑ j' : Fock m, Complex.normSq (X i j') :=
        Finset.single_le_sum (f := fun j' => Complex.normSq (X i j'))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i' : Fock m, ∑ j' : Fock m, Complex.normSq (X i' j') :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fock m, Complex.normSq (X i' j'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

lemma norm22_bound (m : ℕ) (M : SOp m) (X : MOp m) : hsNorm (app M X) ≤ norm22 M * hsNorm X := by
  by_cases hX : X = 0
  · subst hX
    have : app M (0 : MOp m) = 0 := by ext i j; simp [app, applySuper]
    rw [this]
    simp [hsNorm]
  · have hpos := hs_pos m X hX
    have hbdd : BddAbove {r : ℝ | ∃ X : MOp m, X ≠ 0 ∧ r = hsNorm (app M X) / hsNorm X} := by
      refine ⟨Real.sqrt (frob m M), ?_⟩
      rintro r ⟨Y, hY, rfl⟩
      rw [div_le_iff₀ (hs_pos m Y hY)]
      exact app_hs_le m M Y
    have hmem : hsNorm (app M X) / hsNorm X ∈
        {r : ℝ | ∃ X : MOp m, X ≠ 0 ∧ r = hsNorm (app M X) / hsNorm X} := ⟨X, hX, rfl⟩
    have := le_csSup hbdd hmem
    rw [div_le_iff₀ hpos] at this
    exact this

lemma norm22_nonneg (m : ℕ) (M : SOp m) : 0 ≤ norm22 M := by
  unfold norm22
  apply Real.sSup_nonneg
  rintro r ⟨X, _, rfl⟩
  exact div_nonneg (hs_nonneg m _) (hs_nonneg m X)

lemma frob_le (m : ℕ) (M : SOp m) : frob m M ≤ ((2 : ℝ) ^ m) ^ 2 * norm22 M ^ 2 := by
  have hcol : ∀ y : Fock m × Fock m, ∑ x : Fock m × Fock m, ‖M x y‖ ^ 2 =
      hsNorm (app M (Matrix.single y.1 y.2 1)) ^ 2 := by
    intro y
    rw [hs_sq, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    show M x y = ∑ r, ∑ s, M (x.1, x.2) (r, s) * Matrix.single y.1 y.2 (1 : ℂ) r s
    rw [Finset.sum_eq_single y.1]
    · rw [Finset.sum_eq_single y.2]
      · simp [Matrix.single_apply]
      · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro c _; simp [Matrix.single_apply, Ne.symm hb]
    · simp
  have hsingle : ∀ y : Fock m × Fock m, hsNorm (Matrix.single y.1 y.2 (1 : ℂ)) = 1 := by
    intro y
    unfold hsNorm
    rw [Real.sqrt_eq_one]
    rw [Finset.sum_eq_single y.1]
    · rw [Finset.sum_eq_single y.2]
      · simp [Matrix.single_apply]
      · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro c _; simp [Matrix.single_apply, Ne.symm hb]
    · simp
  unfold frob
  rw [Finset.sum_comm]
  calc ∑ y : Fock m × Fock m, ∑ x : Fock m × Fock m, ‖M x y‖ ^ 2
      = ∑ y : Fock m × Fock m, hsNorm (app M (Matrix.single y.1 y.2 1)) ^ 2 :=
        Finset.sum_congr rfl fun y _ => hcol y
    _ ≤ ∑ _y : Fock m × Fock m, norm22 M ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        have := norm22_bound m M (Matrix.single y.1 y.2 1)
        rw [hsingle, mul_one] at this
        exact pow_le_pow_left₀ (hs_nonneg m _) this 2
    _ = ((2 : ℝ) ^ m) ^ 2 * norm22 M ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_fock, nsmul_eq_mul]
        push_cast; ring

lemma frob_conjT (m : ℕ) (M : SOp m) : frob m Mᴴ = frob m M := by
  unfold frob
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_apply, norm_star]


lemma parseval (m : ℕ) (L : SOp m) :
    ∑ A : Lab m, ∑ B : Lab m, ‖chi L A B‖ ^ 2 = frob m L / ((2 : ℝ) ^ m) ^ 2 := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hdR : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hent : ∀ x y : Fock m × Fock m, L x y =
      ∑ A : Lab m, ∑ B : Lab m, chi L A B * (Gam m A x.1 y.1 * Gam m B y.2 x.2) := by
    intro x y
    have := congrFun (congrFun (super_expand m L) x) y
    rw [this]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, lr, leftRight]
  have key : ((2 : ℂ) ^ m) ^ 2 * ∑ A : Lab m, ∑ B : Lab m, star (chi L A B) * chi L A B =
      ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, L x y * star (L x y) := by
    have hchi : ∀ A B : Lab m, ((2 : ℂ) ^ m) ^ 2 * chi L A B = ∑ x : Fock m × Fock m,
        ∑ y : Fock m × Fock m, star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y := by
      intro A B
      rw [chi_formula]
      field_simp
    calc ((2 : ℂ) ^ m) ^ 2 * ∑ A : Lab m, ∑ B : Lab m, star (chi L A B) * chi L A B
        = ∑ A : Lab m, ∑ B : Lab m, star (chi L A B) * (((2 : ℂ) ^ m) ^ 2 * chi L A B) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          ring
      _ = ∑ A : Lab m, ∑ B : Lab m, ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m,
            star (chi L A B) * (star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y) := by
          simp only [hchi, Finset.mul_sum]
      _ = ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, ∑ A : Lab m, ∑ B : Lab m,
            star (chi L A B) * (star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y) :=
          rearr (fun _ => Finset.univ) _
      _ = ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, L x y * star (L x y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hent x y, star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← hent x y]
          simp only [star_mul]
          ring
  have hl : (∑ A : Lab m, ∑ B : Lab m, star (chi L A B) * chi L A B) =
      ((∑ A : Lab m, ∑ B : Lab m, ‖chi L A B‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hr : (∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, L x y * star (L x y)) =
      ((frob m L : ℝ) : ℂ) := by
    unfold frob
    push_cast
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hl, hr] at key
  have key' : (((2 : ℝ) ^ m) ^ 2 * ∑ A : Lab m, ∑ B : Lab m, ‖chi L A B‖ ^ 2 : ℝ) = frob m L := by
    exact_mod_cast key
  field_simp
  linarith

lemma card_lab2 (m : ℕ) : (Fintype.card (Lab m × Lab m) : ℝ) = ((4 : ℝ) ^ m) ^ 2 := by
  rw [Fintype.card_prod]
  simp only [Lab, Fintype.card_finset, Fintype.card_fin]
  push_cast
  rw [pow_mul]
  norm_num
  ring

lemma sum_norm_chi_le (m : ℕ) (L : SOp m) :
    ∑ A : Lab m, ∑ B : Lab m, ‖chi L A B‖ ≤ (4 : ℝ) ^ m * norm22 (adjHS L) := by
  have hdR : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Lab m × Lab m))
    (fun _ => (1 : ℝ)) (fun p => ‖chi L p.1 p.2‖)
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [card_lab2] at hcs
  have hS : ∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖ ^ 2 = frob m L / ((2 : ℝ) ^ m) ^ 2 := by
    rw [Fintype.sum_prod_type]; exact parseval m L
  rw [hS] at hcs
  have hfrob : frob m L ≤ ((2 : ℝ) ^ m) ^ 2 * norm22 (adjHS L) ^ 2 := by
    have := frob_le m (adjHS L)
    rwa [adjHS, frob_conjT] at this
  have hN := norm22_nonneg m (adjHS L)
  have h1 : (∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖) ^ 2 ≤ ((4 : ℝ) ^ m * norm22 (adjHS L)) ^ 2 := by
    calc (∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 * (frob m L / ((2 : ℝ) ^ m) ^ 2) := hcs
      _ ≤ ((4 : ℝ) ^ m) ^ 2 * norm22 (adjHS L) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ = ((4 : ℝ) ^ m * norm22 (adjHS L)) ^ 2 := by ring
  have hsum_nn : 0 ≤ ∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h3 : ∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖ ≤ (4 : ℝ) ^ m * norm22 (adjHS L) :=
    (pow_le_pow_iff_left₀ hsum_nn (by positivity) two_ne_zero).mp h1
  rw [← Fintype.sum_prod_type']
  exact h3


lemma mem_Iep (m : ℕ) (e : Finset (Fin m)) (p : ℕ) (A : Lab m) :
    A ∈ Iep e p ↔ A ⊆ Mset e ∧ A ≠ ∅ ∧ par A = p := by
  simp [Iep]

lemma chi_eq_K (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (p : Fin 2) (A B : Lab m)
    (hA : A ∈ Iep e p.val) (hB : B ∈ Iep e p.val) : chi (termSuper e τ) A B = τ.K p A B := by
  rw [chi_term_K m e τ A B (Iep_ne m e _ A hA) (Iep_ne m e _ B hB), Fin.sum_univ_two]
  have hpA := ((mem_Iep m e _ A).mp hA).2.2
  fin_cases p
  · have : ¬ (A ∈ Iep e (1 : Fin 2).val ∧ B ∈ Iep e (1 : Fin 2).val) := by
      rintro ⟨h1, _⟩
      have := ((mem_Iep m e _ A).mp h1).2.2
      simp at hpA this; omega
    rw [if_pos ⟨hA, hB⟩, if_neg this, add_zero]; rfl
  · have : ¬ (A ∈ Iep e (0 : Fin 2).val ∧ B ∈ Iep e (0 : Fin 2).val) := by
      rintro ⟨h1, _⟩
      have := ((mem_Iep m e _ A).mp h1).2.2
      simp at hpA this; omega
    rw [if_neg this, if_pos ⟨hA, hB⟩, zero_add]; rfl

end Maj

namespace L71

open Maj

variable {m : ℕ}

/-- the index set of `Tmap`/`Tinv` -/
def Es (k : ℕ) (A B : Lab m) : Finset (Lab m) :=
  (Mset (suppF2 A B)ᶜ).powerset.filter (fun E => (suppF2 A B ∪ suppF E).card ≤ k)

lemma Tmap_eq (k : ℕ) (y : Lab m → Lab m → ℂ) (A B : Lab m) :
    Tmap k y A B = ∑ E ∈ Es k A B, sR A B E * y (A ∪ E) (B ∪ E) := rfl

lemma Tinv_eq (k : ℕ) (y : Lab m → Lab m → ℂ) (A B : Lab m) :
    Tinv k y A B = ∑ E ∈ Es k A B, (-1 : ℂ) ^ (suppF E).card * sR A B E * y (A ∪ E) (B ∪ E) :=
  rfl

lemma suppF_union (X Y : Lab m) : suppF (X ∪ Y) = suppF X ∪ suppF Y := by
  simp [suppF, Finset.image_union]

lemma mem_suppF (X : Lab m) (j : Fin m) : j ∈ suppF X ↔ ∃ a ∈ X, modeOf a = j := by
  simp [suppF]

lemma mode_mem_suppF (X : Lab m) (a : Fin (2 * m)) (ha : a ∈ X) : modeOf a ∈ suppF X :=
  (mem_suppF X _).2 ⟨a, ha, rfl⟩

lemma mem_Es (k : ℕ) (A B E : Lab m) :
    E ∈ Es k A B ↔ (∀ e ∈ E, modeOf e ∉ suppF2 A B) ∧ (suppF2 A B ∪ suppF E).card ≤ k := by
  simp only [Es, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, h2⟩
    have := h1 he
    simpa [Mset] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, h2⟩
    simpa [Mset] using h1 e he

lemma disj_of_Es_left (k : ℕ) (A B E : Lab m) (hE : E ∈ Es k A B) : Disjoint A E := by
  rw [Finset.disjoint_left]
  intro a ha haE
  have := ((mem_Es k A B E).1 hE).1 a haE
  exact this (Finset.mem_union_left _ (mode_mem_suppF A a ha))

lemma disj_of_Es_right (k : ℕ) (A B E : Lab m) (hE : E ∈ Es k A B) : Disjoint B E := by
  rw [Finset.disjoint_left]
  intro a ha haE
  have := ((mem_Es k A B E).1 hE).1 a haE
  exact this (Finset.mem_union_right _ (mode_mem_suppF B a ha))

lemma suppF2_union (A B E : Lab m) : suppF2 (A ∪ E) (B ∪ E) = suppF2 A B ∪ suppF E := by
  simp only [suppF2, suppF_union]
  ext j; simp only [Finset.mem_union]; tauto

/-- reindexing the double sum over `(E, F)` as a sum over `G = E ∪ F` and `S = supp_f(E)` -/
lemma reindex (k : ℕ) (A B : Lab m) (φ : Lab m → Lab m → ℂ) :
    ∑ E ∈ Es k A B, ∑ F ∈ Es k (A ∪ E) (B ∪ E), φ E F =
      ∑ G ∈ Es k A B, ∑ S ∈ (suppF G).powerset,
        φ (G.filter (fun a => modeOf a ∈ S)) (G.filter (fun a => modeOf a ∉ S)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.1 ∪ x.2, suppF x.1⟩)
    (fun x => ⟨x.1.filter (fun a => modeOf a ∈ x.2), x.1.filter (fun a => modeOf a ∉ x.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨E, F⟩ hx
    simp only [Finset.mem_sigma] at hx ⊢
    obtain ⟨hE, hF⟩ := hx
    rw [mem_Es] at hE hF
    rw [suppF2_union] at hF
    refine ⟨?_, ?_⟩
    · rw [mem_Es]
      refine ⟨fun e he => ?_, ?_⟩
      · rcases Finset.mem_union.1 he with h | h
        · exact hE.1 e h
        · intro h'; exact hF.1 e h (Finset.mem_union_left _ h')
      · rw [suppF_union, ← Finset.union_assoc]; exact hF.2
    · rw [Finset.mem_powerset, suppF_union]; exact Finset.subset_union_left
  · rintro ⟨G, S⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx ⊢
    obtain ⟨hG, hS⟩ := hx
    rw [mem_Es] at hG
    have hsub : suppF (G.filter (fun a => modeOf a ∈ S)) ⊆ suppF G :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    refine ⟨?_, ?_⟩
    · rw [mem_Es]
      refine ⟨fun e he => hG.1 e (Finset.mem_filter.1 he).1, ?_⟩
      exact le_trans (Finset.card_le_card (Finset.union_subset_union (le_refl _) hsub)) hG.2
    · rw [mem_Es, suppF2_union]
      refine ⟨fun e he => ?_, ?_⟩
      · have he' := Finset.mem_filter.1 he
        intro h
        rcases Finset.mem_union.1 h with h1 | h1
        · exact hG.1 e he'.1 h1
        · obtain ⟨a, ha, hae⟩ := (mem_suppF _ _).1 h1
          have := (Finset.mem_filter.1 ha).2
          rw [hae] at this
          exact he'.2 this
      · have hu : suppF (G.filter (fun a => modeOf a ∈ S)) ∪
            suppF (G.filter (fun a => modeOf a ∉ S)) = suppF G := by
          rw [← suppF_union, Finset.filter_union_filter_not_eq]
        rw [Finset.union_assoc, hu]; exact hG.2
  · rintro ⟨E, F⟩ hx
    simp only [Finset.mem_sigma] at hx
    obtain ⟨hE, hF⟩ := hx
    rw [mem_Es, suppF2_union] at hF
    have h1 : (E ∪ F).filter (fun a => modeOf a ∈ suppF E) = E := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h2⟩
        · exact h
        · exact absurd (Finset.mem_union_right _ h2) (hF.1 a h)
      · intro h; exact ⟨Or.inl h, mode_mem_suppF E a h⟩
    have h2 : (E ∪ F).filter (fun a => modeOf a ∉ suppF E) = F := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h2⟩
        · exact absurd (mode_mem_suppF E a h) h2
        · exact h
      · intro h; exact ⟨Or.inr h, fun h' => hF.1 a h (Finset.mem_union_right _ h')⟩
    simp only [h1, h2]
  · rintro ⟨G, S⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    obtain ⟨_, hS⟩ := hx
    simp only [Finset.filter_union_filter_not_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
    ext j
    constructor
    · intro hj
      obtain ⟨a, ha, rfl⟩ := (mem_suppF _ _).1 hj
      exact (Finset.mem_filter.1 ha).2
    · intro hj
      obtain ⟨a, ha, hae⟩ := (mem_suppF _ _).1 (hS hj)
      exact (mem_suppF _ _).2 ⟨a, Finset.mem_filter.2 ⟨ha, hae ▸ hj⟩, hae⟩
  · rintro ⟨E, F⟩ hx
    simp only [Finset.mem_sigma] at hx
    obtain ⟨hE, hF⟩ := hx
    rw [mem_Es, suppF2_union] at hF
    have h1 : (E ∪ F).filter (fun a => modeOf a ∈ suppF E) = E := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h2⟩
        · exact h
        · exact absurd (Finset.mem_union_right _ h2) (hF.1 a h)
      · intro h; exact ⟨Or.inl h, mode_mem_suppF E a h⟩
    have h2 : (E ∪ F).filter (fun a => modeOf a ∉ suppF E) = F := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h2⟩
        · exact absurd (mode_mem_suppF E a h) h2
        · exact h
      · intro h; exact ⟨Or.inr h, fun h' => hF.1 a h (Finset.mem_union_right _ h')⟩
    simp only [h1, h2]


lemma nu_union_left (A E F : Lab m) (h : Disjoint A E) :
    nuCount (A ∪ E) F = nuCount A F + nuCount E F := by
  unfold nuCount
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.disjoint_product.2 (Or.inl h))

lemma nu_union_right (A E F : Lab m) (h : Disjoint E F) :
    nuCount A (E ∪ F) = nuCount A E + nuCount A F := by
  unfold nuCount
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.disjoint_product.2 (Or.inr h))

lemma parity_key (e f b : ℕ) :
    (-1 : ℂ) ^ (e * f) * (-1 : ℂ) ^ ((e % 2) * (b % 2)) * (-1 : ℂ) ^ ((f % 2) * ((b + e) % 2)) =
      (-1 : ℂ) ^ (((e + f) % 2) * (b % 2)) := by
  rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two (R := ℂ),
    neg_one_pow_eq_pow_mod_two (R := ℂ) (n := ((e + f) % 2) * (b % 2))]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one e with he | he <;>
  rcases Nat.mod_two_eq_zero_or_one f with hf | hf <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, Nat.mul_mod, he, hf, hb]

lemma cocycle (A B E F : Lab m) (hAE : Disjoint A E) (hBE : Disjoint B E) (hEF : Disjoint E F) :
    sR A B E * sR (A ∪ E) (B ∪ E) F = sR A B (E ∪ F) := by
  unfold sR omegaSgn par
  rw [nu_union_left A E F hAE, nu_union_left B E F hBE, nu_union_right A E F hEF,
    nu_union_right B E F hEF, Finset.card_union_of_disjoint hAE,
    Finset.card_union_of_disjoint hBE, Finset.card_union_of_disjoint hEF]
  have hI : (Complex.I ^ (E.card * F.card)) ^ 2 = (-1 : ℂ) ^ (E.card * F.card) := by
    rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
  have hn : ((-1 : ℂ) ^ nuCount E F) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have key := parity_key E.card F.card B.card
  calc _ = ((-1 : ℂ) ^ (nuCount A E + nuCount A F) * Complex.I ^ (A.card * (E.card + F.card)) *
        ((-1 : ℂ) ^ (nuCount B E + nuCount B F) * Complex.I ^ (B.card * (E.card + F.card)))) *
        (((-1 : ℂ) ^ nuCount E F) ^ 2 * ((Complex.I ^ (E.card * F.card)) ^ 2 *
        ((-1 : ℂ) ^ ((E.card % 2) * (B.card % 2)) *
          (-1 : ℂ) ^ ((F.card % 2) * ((B.card + E.card) % 2))))) := by ring
    _ = _ := by
      rw [hn, hI, one_mul, ← mul_assoc ((-1 : ℂ) ^ (E.card * F.card)), key]


lemma sR_empty (A B : Lab m) : sR A B ∅ = 1 := by
  simp [sR, omegaSgn, nuCount, par]

lemma filt_in (G : Lab m) (S : Finset (Fin m)) (hS : S ⊆ suppF G) :
    suppF (G.filter (fun a => modeOf a ∈ S)) = S := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := (mem_suppF _ _).1 hj
    exact (Finset.mem_filter.1 ha).2
  · intro hj
    obtain ⟨a, ha, hae⟩ := (mem_suppF _ _).1 (hS hj)
    exact (mem_suppF _ _).2 ⟨a, Finset.mem_filter.2 ⟨ha, hae ▸ hj⟩, hae⟩

lemma filt_out (G : Lab m) (S : Finset (Fin m)) :
    suppF (G.filter (fun a => modeOf a ∉ S)) = suppF G \ S := by
  ext j
  simp only [Finset.mem_sdiff]
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := (mem_suppF _ _).1 hj
    exact ⟨mode_mem_suppF G a (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩
  · rintro ⟨hj, hjS⟩
    obtain ⟨a, ha, hae⟩ := (mem_suppF _ _).1 hj
    exact (mem_suppF _ _).2 ⟨a, Finset.mem_filter.2 ⟨ha, hae ▸ hjS⟩, hae⟩

lemma sum_neg_one (T : Finset (Fin m)) :
    ∑ S ∈ T.powerset, (-1 : ℂ) ^ S.card = if T = ∅ then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (Finset.sum_powerset_neg_one_pow_card (x := T))
  push_cast at h
  rw [h]

lemma sum_neg_one' (T : Finset (Fin m)) :
    ∑ S ∈ T.powerset, (-1 : ℂ) ^ (T \ S).card = if T = ∅ then 1 else 0 := by
  have e : ∀ S ∈ T.powerset, (-1 : ℂ) ^ (T \ S).card = (-1 : ℂ) ^ T.card * (-1 : ℂ) ^ S.card := by
    intro S hS
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hS)
    have h2 : (-1 : ℂ) ^ (T \ S).card * (-1 : ℂ) ^ S.card = (-1 : ℂ) ^ T.card := by
      rw [← pow_add, h1]
    have h3 : (-1 : ℂ) ^ S.card * (-1 : ℂ) ^ S.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℂ) ^ (T \ S).card = (-1 : ℂ) ^ (T \ S).card * ((-1 : ℂ) ^ S.card * (-1 : ℂ) ^ S.card) := by
          rw [h3, mul_one]
      _ = _ := by rw [← mul_assoc, h2]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, sum_neg_one]
  split_ifs with h
  · subst h; simp
  · simp

lemma suppF_empty_L : suppF (∅ : Lab m) = ∅ := by simp [suppF]

lemma suppF_eq_empty (G : Lab m) : suppF G = ∅ ↔ G = ∅ := by
  simp [suppF]

lemma empty_mem_Es (k : ℕ) (A B : Lab m) (hk : (suppF2 A B).card ≤ k) : (∅ : Lab m) ∈ Es k A B := by
  rw [mem_Es]
  refine ⟨fun e he => absurd he (Finset.notMem_empty e), ?_⟩
  rw [suppF_empty_L, Finset.union_empty]; exact hk

/-- the common collapse of the reindexed sums -/
lemma collapse (k : ℕ) (A B : Lab m) (hk : (suppF2 A B).card ≤ k) (F : Lab m → ℂ) :
    ∑ G ∈ Es k A B, (if suppF G = ∅ then F G else 0) = F ∅ := by
  rw [Finset.sum_eq_single (∅ : Lab m)]
  · rw [suppF_empty_L, if_pos rfl]
  · intro G _ hG
    rw [if_neg (fun h => hG ((suppF_eq_empty G).1 h))]
  · intro h; exact absurd (empty_mem_Es k A B hk) h

lemma part1a (k : ℕ) (y : Lab m → Lab m → ℂ) (A B : Lab m) (hk : (suppF2 A B).card ≤ k) :
    Tinv k (Tmap k y) A B = y A B := by
  rw [Tinv_eq]
  simp only [Tmap_eq, Finset.mul_sum]
  rw [reindex k A B (fun E F => (-1 : ℂ) ^ (suppF E).card * sR A B E *
    (sR (A ∪ E) (B ∪ E) F * y (A ∪ E ∪ F) (B ∪ E ∪ F)))]
  have inner : ∀ G ∈ Es k A B, ∑ S ∈ (suppF G).powerset,
      (-1 : ℂ) ^ (suppF (G.filter (fun a => modeOf a ∈ S))).card *
        sR A B (G.filter (fun a => modeOf a ∈ S)) *
        (sR (A ∪ G.filter (fun a => modeOf a ∈ S)) (B ∪ G.filter (fun a => modeOf a ∈ S))
          (G.filter (fun a => modeOf a ∉ S)) *
          y (A ∪ G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S))
            (B ∪ G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S))) =
      if suppF G = ∅ then sR A B G * y (A ∪ G) (B ∪ G) else 0 := by
    intro G hG
    have hA := disj_of_Es_left k A B G hG
    have hB := disj_of_Es_right k A B G hG
    have e : ∀ S ∈ (suppF G).powerset,
        (-1 : ℂ) ^ (suppF (G.filter (fun a => modeOf a ∈ S))).card *
          sR A B (G.filter (fun a => modeOf a ∈ S)) *
          (sR (A ∪ G.filter (fun a => modeOf a ∈ S)) (B ∪ G.filter (fun a => modeOf a ∈ S))
            (G.filter (fun a => modeOf a ∉ S)) *
            y (A ∪ G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S))
              (B ∪ G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S))) =
        (-1 : ℂ) ^ S.card * (sR A B G * y (A ∪ G) (B ∪ G)) := by
      intro S hS
      rw [filt_in G S (Finset.mem_powerset.1 hS)]
      have hU : G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S) = G :=
        Finset.filter_union_filter_not_eq _ _
      have hc := cocycle A B (G.filter (fun a => modeOf a ∈ S)) (G.filter (fun a => modeOf a ∉ S))
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hA)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hB)
        (Finset.disjoint_filter_filter_not _ _ _)
      rw [hU] at hc
      rw [Finset.union_assoc, Finset.union_assoc, hU, ← hc]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, sum_neg_one]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl inner, collapse k A B hk (fun G => sR A B G * y (A ∪ G) (B ∪ G)),
    sR_empty, one_mul, Finset.union_empty, Finset.union_empty]

lemma part1b (k : ℕ) (y : Lab m → Lab m → ℂ) (A B : Lab m) (hk : (suppF2 A B).card ≤ k) :
    Tmap k (Tinv k y) A B = y A B := by
  rw [Tmap_eq]
  simp only [Tinv_eq, Finset.mul_sum]
  rw [reindex k A B (fun E F => sR A B E *
    ((-1 : ℂ) ^ (suppF F).card * sR (A ∪ E) (B ∪ E) F * y (A ∪ E ∪ F) (B ∪ E ∪ F)))]
  have inner : ∀ G ∈ Es k A B, ∑ S ∈ (suppF G).powerset,
      sR A B (G.filter (fun a => modeOf a ∈ S)) *
        ((-1 : ℂ) ^ (suppF (G.filter (fun a => modeOf a ∉ S))).card *
          sR (A ∪ G.filter (fun a => modeOf a ∈ S)) (B ∪ G.filter (fun a => modeOf a ∈ S))
          (G.filter (fun a => modeOf a ∉ S)) *
          y (A ∪ G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S))
            (B ∪ G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S))) =
      if suppF G = ∅ then sR A B G * y (A ∪ G) (B ∪ G) else 0 := by
    intro G hG
    have hA := disj_of_Es_left k A B G hG
    have hB := disj_of_Es_right k A B G hG
    have e : ∀ S ∈ (suppF G).powerset,
        sR A B (G.filter (fun a => modeOf a ∈ S)) *
          ((-1 : ℂ) ^ (suppF (G.filter (fun a => modeOf a ∉ S))).card *
            sR (A ∪ G.filter (fun a => modeOf a ∈ S)) (B ∪ G.filter (fun a => modeOf a ∈ S))
            (G.filter (fun a => modeOf a ∉ S)) *
            y (A ∪ G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S))
              (B ∪ G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S))) =
        (-1 : ℂ) ^ (suppF G \ S).card * (sR A B G * y (A ∪ G) (B ∪ G)) := by
      intro S hS
      rw [filt_out G S]
      have hU : G.filter (fun a => modeOf a ∈ S) ∪ G.filter (fun a => modeOf a ∉ S) = G :=
        Finset.filter_union_filter_not_eq _ _
      have hc := cocycle A B (G.filter (fun a => modeOf a ∈ S)) (G.filter (fun a => modeOf a ∉ S))
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hA)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hB)
        (Finset.disjoint_filter_filter_not _ _ _)
      rw [hU] at hc
      rw [Finset.union_assoc, Finset.union_assoc, hU, ← hc]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, sum_neg_one']
    split_ifs <;> simp
  rw [Finset.sum_congr rfl inner, collapse k A B hk (fun G => sR A B G * y (A ∪ G) (B ∪ G)),
    sR_empty, one_mul, Finset.union_empty, Finset.union_empty]


lemma norm_sR (A B E : Lab m) : ‖sR A B E‖ = 1 := by
  simp [sR, omegaSgn, norm_mul, norm_pow, Complex.norm_I]

/-- the `j`-local part of `𝓘^χ_k` -/
def Pj (k : ℕ) (j : Fin m) : Finset (Lab m × Lab m) :=
  (chiIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2)

lemma mem_Pj (k : ℕ) (j : Fin m) (p : Lab m × Lab m) :
    p ∈ Pj k j ↔ par p.1 = par p.2 ∧ 1 ≤ (suppF2 p.1 p.2).card ∧ (suppF2 p.1 p.2).card ≤ k ∧
      j ∈ suppF2 p.1 p.2 := by
  simp [Pj, chiIdx, and_assoc]

lemma par_union (A E : Lab m) (h : Disjoint A E) : par (A ∪ E) = (A.card + E.card) % 2 := by
  simp [par, Finset.card_union_of_disjoint h]

lemma maps_Pj (k : ℕ) (j : Fin m) (p : Lab m × Lab m) (hp : p ∈ Pj k j) (E : Lab m)
    (hE : E ∈ Es k p.1 p.2) : (p.1 ∪ E, p.2 ∪ E) ∈ Pj k j := by
  rw [mem_Pj] at hp ⊢
  have hA := disj_of_Es_left k p.1 p.2 E hE
  have hB := disj_of_Es_right k p.1 p.2 E hE
  simp only
  rw [suppF2_union, par_union _ _ hA, par_union _ _ hB]
  refine ⟨?_, ?_, ((mem_Es _ _ _ _).1 hE).2, Finset.mem_union_left _ hp.2.2.2⟩
  · have := hp.1
    simp only [par] at this
    omega
  · exact le_trans hp.2.1 (Finset.card_le_card Finset.subset_union_left)

lemma fiber_bound (k : ℕ) (j : Fin m) (f : Lab m → Lab m → ℝ) (hf : ∀ A B, 0 ≤ f A B) :
    ∑ p ∈ Pj k j, ∑ E ∈ Es k p.1 p.2, f (p.1 ∪ E) (p.2 ∪ E) ≤
      2 ^ k * ∑ q ∈ Pj k j, f q.1 q.2 := by
  rw [Finset.sum_sigma']
  set Sig := (Pj k j).sigma (fun p => Es k p.1 p.2)
  set φ : (Σ _ : Lab m × Lab m, Lab m) → Lab m × Lab m := fun x => (x.1.1 ∪ x.2, x.1.2 ∪ x.2)
  have hmaps : ∀ x ∈ Sig, φ x ∈ Pj k j := by
    rintro ⟨p, E⟩ hx
    rw [Finset.mem_sigma] at hx
    exact maps_Pj k j p hx.1 E hx.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hfib : ∀ x ∈ Sig.filter (fun x => φ x = q), f x.1.1 x.1.2 = f x.1.1 x.1.2 := fun _ _ => rfl
  have e : ∑ x ∈ Sig.filter (fun x => φ x = q), f (x.1.1 ∪ x.2) (x.1.2 ∪ x.2) =
      ((Sig.filter (fun x => φ x = q)).card : ℝ) * f q.1 q.2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have := (Finset.mem_filter.1 hx).2
    simp only [φ] at this
    rw [← this]; simp
  rw [e]
  have hcard : (Sig.filter (fun x => φ x = q)).card ≤ 2 ^ k := by
    have hq' := (mem_Pj k j q).1 hq
    calc (Sig.filter (fun x => φ x = q)).card ≤ (suppF2 q.1 q.2).powerset.card := by
          apply Finset.card_le_card_of_injOn (fun x => suppF x.2)
          · intro x hx
            have hx' := Finset.mem_filter.1 hx
            have h2 := hx'.2
            simp only [φ] at h2
            simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
            rw [← h2, suppF2_union]
            exact Finset.subset_union_right
          · intro x hx x' hx' hxx
            have hx1 := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
            have hx1' := Finset.mem_filter.1 (Finset.mem_coe.1 hx')
            have hs := Finset.mem_sigma.1 hx1.1
            have hs' := Finset.mem_sigma.1 hx1'.1
            simp only at hxx
            have hq1 : x.1.1 ∪ x.2 = q.1 := congrArg Prod.fst hx1.2
            have hq2 : x.1.2 ∪ x.2 = q.2 := congrArg Prod.snd hx1.2
            have hq1' : x'.1.1 ∪ x'.2 = q.1 := congrArg Prod.fst hx1'.2
            have hq2' : x'.1.2 ∪ x'.2 = q.2 := congrArg Prod.snd hx1'.2
            -- recover E from q.1 and supp_f E
            have recE : ∀ (A E : Lab m), Disjoint A E → (∀ a ∈ A, modeOf a ∉ suppF E) →
                (A ∪ E).filter (fun a => modeOf a ∈ suppF E) = E := by
              intro A E _ hAE
              ext a
              simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨h | h, h2⟩
                · exact absurd h2 (hAE a h)
                · exact h
              · intro h; exact ⟨Or.inr h, mode_mem_suppF E a h⟩
            have modeA : ∀ (A B E : Lab m), E ∈ Es k A B → ∀ a ∈ A, modeOf a ∉ suppF E := by
              intro A B E hE a ha h
              obtain ⟨e, he, hea⟩ := (mem_suppF _ _).1 h
              exact ((mem_Es k A B E).1 hE).1 e he (hea ▸ Finset.mem_union_left _ (mode_mem_suppF A a ha))
            have modeB : ∀ (A B E : Lab m), E ∈ Es k A B → ∀ b ∈ B, modeOf b ∉ suppF E := by
              intro A B E hE b hb h
              obtain ⟨e, he, heb⟩ := (mem_suppF _ _).1 h
              exact ((mem_Es k A B E).1 hE).1 e he (heb ▸ Finset.mem_union_right _ (mode_mem_suppF B b hb))
            have hE : x.2 = x'.2 := by
              have e1 := recE x.1.1 x.2 (disj_of_Es_left k _ _ _ hs.2) (modeA _ _ _ hs.2)
              have e2 := recE x'.1.1 x'.2 (disj_of_Es_left k _ _ _ hs'.2) (modeA _ _ _ hs'.2)
              rw [hq1] at e1; rw [hq1', ← hxx] at e2
              rw [← e1, ← e2]
            have hA : x.1.1 = x'.1.1 := by
              have d1 := disj_of_Es_left k _ _ _ hs.2
              have d2 := disj_of_Es_left k _ _ _ hs'.2
              rw [← hE] at d2 hq1'
              rw [← Finset.union_sdiff_cancel_right d1, hq1, ← hq1', Finset.union_sdiff_cancel_right d2]
            have hB : x.1.2 = x'.1.2 := by
              have d1 := disj_of_Es_right k _ _ _ hs.2
              have d2 := disj_of_Es_right k _ _ _ hs'.2
              rw [← hE] at d2 hq2'
              rw [← Finset.union_sdiff_cancel_right d1, hq2, ← hq2', Finset.union_sdiff_cancel_right d2]
            obtain ⟨⟨a1, a2⟩, e⟩ := x
            obtain ⟨⟨a1', a2'⟩, e'⟩ := x'
            simp only at hA hB hE
            subst hA hB hE
            rfl
      _ = 2 ^ (suppF2 q.1 q.2).card := Finset.card_powerset _
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hq'.2.2.1
  have hcard' : ((Sig.filter (fun x => φ x = q)).card : ℝ) ≤ 2 ^ k := by exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hcard' (hf _ _)


lemma locNormChi_eq (k : ℕ) (z : Lab m → Lab m → ℂ) :
    locNormChi k z = ⨆ j : Fin m, ∑ p ∈ Pj k j, ‖z p.1 p.2‖ := rfl

lemma locNormChi_nonneg (k : ℕ) (z : Lab m → Lab m → ℂ) : 0 ≤ locNormChi k z := by
  rw [locNormChi_eq]
  exact Real.iSup_nonneg (fun j => Finset.sum_nonneg (fun p _ => norm_nonneg _))

lemma le_locNormChi (k : ℕ) (z : Lab m → Lab m → ℂ) (j : Fin m) :
    ∑ p ∈ Pj k j, ‖z p.1 p.2‖ ≤ locNormChi k z := by
  rw [locNormChi_eq]
  exact le_ciSup (f := fun j : Fin m => ∑ p ∈ Pj k j, ‖z p.1 p.2‖) (Set.finite_range _).bddAbove j

lemma part2_map (k : ℕ) (z : Lab m → Lab m → ℂ) :
    locNormChi k (Tmap k z) ≤ 2 ^ k * locNormChi k z := by
  rw [locNormChi_eq (z := Tmap k z)]
  apply Real.iSup_le _ (mul_nonneg (by positivity) (locNormChi_nonneg k z))
  intro j
  calc ∑ p ∈ Pj k j, ‖Tmap k z p.1 p.2‖
      ≤ ∑ p ∈ Pj k j, ∑ E ∈ Es k p.1 p.2, ‖z (p.1 ∪ E) (p.2 ∪ E)‖ := by
        apply Finset.sum_le_sum; intro p _
        rw [Tmap_eq]
        refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro E _
        rw [norm_mul, norm_sR, one_mul]
    _ ≤ 2 ^ k * ∑ q ∈ Pj k j, ‖z q.1 q.2‖ := fiber_bound k j (fun A B => ‖z A B‖) (fun _ _ => norm_nonneg _)
    _ ≤ 2 ^ k * locNormChi k z := mul_le_mul_of_nonneg_left (le_locNormChi k z j) (by positivity)

lemma part2_inv (k : ℕ) (z : Lab m → Lab m → ℂ) :
    locNormChi k (Tinv k z) ≤ 2 ^ k * locNormChi k z := by
  rw [locNormChi_eq (z := Tinv k z)]
  apply Real.iSup_le _ (mul_nonneg (by positivity) (locNormChi_nonneg k z))
  intro j
  calc ∑ p ∈ Pj k j, ‖Tinv k z p.1 p.2‖
      ≤ ∑ p ∈ Pj k j, ∑ E ∈ Es k p.1 p.2, ‖z (p.1 ∪ E) (p.2 ∪ E)‖ := by
        apply Finset.sum_le_sum; intro p _
        rw [Tinv_eq]
        refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro E _
        rw [norm_mul, norm_mul, norm_sR, norm_pow, norm_neg, norm_one, one_pow, one_mul, one_mul]
    _ ≤ 2 ^ k * ∑ q ∈ Pj k j, ‖z q.1 q.2‖ := fiber_bound k j (fun A B => ‖z A B‖) (fun _ _ => norm_nonneg _)
    _ ≤ 2 ^ k * locNormChi k z := mul_le_mul_of_nonneg_left (le_locNormChi k z j) (by positivity)


lemma smul4' {n : Type*} [Fintype n] [DecidableEq n] (a b c : ℂ) (P Q R : Matrix n n ℂ) :
    (a • P) * (b • Q) * (c • R) = (a * b * c) • (P * Q * R) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

/-- normalized structure constant `tr(Γ_C Γ_B Γ_A)/d` -/
noncomputable def cst (A B C : Lab m) : ℂ := (Gam m C * Gam m B * Gam m A).trace / (2 : ℂ) ^ m

lemma unitary_diag {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (hM : Mᴴ * M = 1)
    (i : n) : ‖M i i‖ ≤ 1 := by
  have h := congrFun (congrFun hM i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ k, ‖M k i‖ ^ 2 = 1 := by
    have : ∑ k, (star (M k i) * M k i) = ∑ k, ((‖M k i‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl; intro k _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
    rw [this] at h
    exact_mod_cast h
  have h3 : ‖M i i‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun k => ‖M k i‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (M i i)]

lemma cst_norm (A B C : Lab m) : ‖cst A B C‖ ≤ 1 := by
  set M := Gam m C * Gam m B * Gam m A
  have hU : Mᴴ * M = 1 := by
    simp only [M, Matrix.conjTranspose_mul, Gam_herm]
    calc Gam m A * (Gam m B * Gam m C) * (Gam m C * Gam m B * Gam m A)
        = Gam m A * (Gam m B * (Gam m C * Gam m C) * Gam m B) * Gam m A := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Gam_sq, Matrix.mul_one, Gam_sq, Matrix.mul_one, Gam_sq]
  have htr : ‖M.trace‖ ≤ (2 : ℝ) ^ m := by
    calc ‖M.trace‖ ≤ ∑ i, ‖M i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fock m, (1 : ℝ) := Finset.sum_le_sum (fun i _ => unitary_diag M hU i)
      _ = (2 : ℝ) ^ m := by simp [card_fock]
  unfold cst
  rw [norm_div, norm_pow, Complex.norm_two]
  rw [div_le_one (by positivity)]
  exact htr

lemma cst_ne (A B C : Lab m) (h : cst A B C ≠ 0) : C = symmDiff A B := by
  by_contra hC
  apply h
  unfold cst
  obtain ⟨x, hx⟩ : ∃ x, x ∈ symmDiff C (symmDiff A B) := by
    by_contra hh
    push_neg at hh
    apply hC
    have : symmDiff C (symmDiff A B) = ∅ := Finset.eq_empty_of_forall_notMem hh
    exact symmDiff_eq_bot.1 this
  rw [Gam_eq m C, Gam_eq m B, Gam_eq m A, smul4', Matrix.trace_smul, ← pg_append, ← pg_append,
    tr_pg_odd_count m _ x, smul_zero, zero_div]
  rw [List.count_append, List.count_append, count_LA, count_LA, count_LA]
  simp only [Finset.mem_symmDiff] at hx
  by_cases h1 : x ∈ C <;> by_cases h2 : x ∈ B <;> by_cases h3 : x ∈ A <;> simp_all <;>
    exact ⟨1, rfl⟩


lemma tp_sum (L : SOp m) (hL : ∀ X, (app L X).trace = 0) :
    ∑ A : Lab m, ∑ B : Lab m, chi L A B • (Gam m B * Gam m A) = 0 := by
  set M := ∑ A : Lab m, ∑ B : Lab m, chi L A B • (Gam m B * Gam m A) with hM
  have key : ∀ X : MOp m, (M * X).trace = 0 := by
    intro X
    have h := hL X
    rw [chi_expand] at h
    rw [hM, Finset.sum_mul, Matrix.trace_sum]
    rw [Matrix.trace_sum] at h
    rw [← h]
    apply Finset.sum_congr rfl; intro A _
    rw [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro B _
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_assoc,
      Matrix.trace_mul_comm (Gam m B) (Gam m A * X), Matrix.mul_assoc]
  ext i j
  have := key (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq'] using this

lemma gen_tp (D : Decomp m) (X : MOp m) : (app (gen D) X).trace = 0 := by
  unfold gen
  rw [app_sum, Matrix.trace_sum]
  exact Finset.sum_eq_zero (fun e _ => tr_term m e (D e) X)

lemma suppF_sub (A : Lab m) (e : Finset (Fin m)) (h : A ⊆ Mset e) : suppF A ⊆ e := by
  intro j hj
  simp only [suppF, Finset.mem_image] at hj
  obtain ⟨a, ha, rfl⟩ := hj
  have := h ha
  simpa [Mset] using this

lemma supp_zero (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (A B : Lab m)
    (hAB : k < (suppF2 A B).card) : chi (gen D) A B = 0 := by
  unfold gen
  rw [chi_sum]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : k < e.card
  · rw [hD.1 e he, chi_zero]
  · by_contra hc
    obtain ⟨hA, hB⟩ := chi_term_supp m e (D e) A B hc
    have h1 : suppF2 A B ⊆ e := Finset.union_subset (suppF_sub A e hA) (suppF_sub B e hB)
    have := Finset.card_le_card h1
    omega

lemma cst_empty_left (B C : Lab m) : cst ∅ B C = if C = B then 1 else 0 := by
  unfold cst
  rw [Gam_empty, Matrix.mul_one, tr_GG]
  have : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  split_ifs <;> field_simp <;> ring

lemma cst_empty_right (A C : Lab m) : cst A ∅ C = if C = A then 1 else 0 := by
  unfold cst
  rw [Gam_empty, Matrix.mul_one, tr_GG]
  have : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  split_ifs <;> field_simp <;> ring

lemma cst_empty_both (C : Lab m) (hC : C ≠ ∅) : cst ∅ ∅ C = 0 := by
  unfold cst
  rw [Gam_empty, Matrix.mul_one, Matrix.mul_one, tr_Gam m C hC, zero_div]

lemma tp_coeff (L : SOp m) (hL : ∀ X, (app L X).trace = 0) (C : Lab m) (hC : C ≠ ∅) :
    chi L C ∅ + chi L ∅ C + ∑ A ∈ Finset.univ.erase ∅, ∑ B ∈ Finset.univ.erase ∅,
      cst A B C * chi L A B = 0 := by
  have h := congrArg (fun M => (Gam m C * M).trace / (2 : ℂ) ^ m) (tp_sum L hL)
  simp only [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_div, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_zero, Matrix.trace_zero, zero_div] at h
  have e : ∀ A B : Lab m, chi L A B * (Gam m C * (Gam m B * Gam m A)).trace / (2 : ℂ) ^ m =
      cst A B C * chi L A B := by
    intro A B; unfold cst; rw [Matrix.mul_assoc]; ring
  simp only [e] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Lab m))] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Lab m))] at h
  have e2 : ∀ A ∈ Finset.univ.erase (∅ : Lab m), ∑ B : Lab m, cst A B C * chi L A B =
      cst A ∅ C * chi L A ∅ + ∑ B ∈ Finset.univ.erase ∅, cst A B C * chi L A B := by
    intro A _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Lab m))]
  rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib] at h
  simp only [cst_empty_both C hC, cst_empty_left, cst_empty_right, zero_mul, zero_add, ite_mul,
    one_mul] at h
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq] at h
  simp only [Finset.mem_erase, ne_eq, hC, not_false_eq_true, Finset.mem_univ, and_true,
    if_true] at h
  linear_combination h


/-- the Majorana-coefficient array of a coefficient array (Hamiltonian part and the
trace-preservation compensation) -/
noncomputable def Psi (k : ℕ) (w : CoeffArray m) (A B : Lab m) : ℂ :=
  if A = ∅ then
    (if B = ∅ then 0 else Complex.I * w.1 B - (1 / 2) * ∑ q ∈ GIdx m k, cst q.1 q.2 B * w.2 q.1 q.2)
  else if B = ∅ then -Complex.I * w.1 A - (1 / 2) * ∑ q ∈ GIdx m k, cst q.1 q.2 A * w.2 q.1 q.2
  else w.2 A B

lemma Psi_sub (k : ℕ) (w w' : CoeffArray m) (A B : Lab m) :
    Psi k (w - w') A B = Psi k w A B - Psi k w' A B := by
  unfold Psi
  split_ifs
  · ring
  · simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  · simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  · simp only [Prod.snd_sub, Pi.sub_apply]

lemma restrict_G (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (C : Lab m) :
    ∑ A ∈ Finset.univ.erase ∅, ∑ B ∈ Finset.univ.erase ∅, cst A B C * chi (gen D) A B =
      ∑ q ∈ GIdx m k, cst q.1 q.2 C * chi (gen D) q.1 q.2 := by
  rw [← Finset.sum_product' (f := fun A B => cst A B C * chi (gen D) A B)]
  symm
  apply Finset.sum_subset
  · intro q hq
    simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨hq.1, hq.2.1⟩
  · intro q hq hq'
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hq
    simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hq'
    have := hq' hq.1 hq.2
    by_cases hp : par q.1 = par q.2
    · rw [supp_zero k D hD q.1 q.2 (this hp), mul_zero]
    · rw [chi_par_zero m (gen D) (gen_cov m D) q.1 q.2 hp, mul_zero]

lemma chi_eq_Psi (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (A B : Lab m)
    (hp : (A, B) ∈ chiIdx m k) : chi (gen D) A B = Psi k (coeffs (gen D)) A B := by
  simp only [chiIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  unfold Psi
  by_cases hA : A = ∅
  · subst hA
    have hB : B ≠ ∅ := by
      intro hB; subst hB
      simp [suppF2, suppF_empty_L] at hp
    rw [if_pos rfl, if_neg hB]
    have h := tp_coeff (gen D) (gen_tp D) B hB
    rw [restrict_G k D hD B] at h
    simp only [coeffs]
    linear_combination (1 / 2 : ℂ) * h +
      (-(1 / 2 : ℂ) * (chi (gen D) B ∅ - chi (gen D) ∅ B)) * Complex.I_sq
  · rw [if_neg hA]
    by_cases hB : B = ∅
    · subst hB
      rw [if_pos rfl]
      have h := tp_coeff (gen D) (gen_tp D) A hA
      rw [restrict_G k D hD A] at h
      simp only [coeffs]
      linear_combination (1 / 2 : ℂ) * h +
        ((1 / 2 : ℂ) * (chi (gen D) A ∅ - chi (gen D) ∅ A)) * Complex.I_sq
    · rw [if_neg hB]
      rfl


lemma suppF_symmDiff (A B : Lab m) : suppF (symmDiff A B) ⊆ suppF2 A B := by
  unfold suppF2
  rw [← suppF_union]
  exact Finset.image_subset_image (Finset.symmDiff_subset_union)

lemma Pj_cover (k : ℕ) (j : Fin m) :
    Pj k j ⊆ ((hIdx m k).filter (fun A => j ∈ suppF A)).image (fun C => (C, (∅ : Lab m))) ∪
      ((hIdx m k).filter (fun A => j ∈ suppF A)).image (fun C => ((∅ : Lab m), C)) ∪
      (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2) := by
  intro q hq
  rw [mem_Pj] at hq
  obtain ⟨hpar, h1, hk, hj⟩ := hq
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, hIdx, GIdx, Finset.mem_univ,
    true_and]
  by_cases hA : q.1 = ∅
  · have hB : q.2 ≠ ∅ := by
      intro hB; rw [hA, hB] at h1; simp [suppF2, suppF_empty_L] at h1
    left; right
    refine ⟨q.2, ⟨⟨hB, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [← hpar, hA]; simp [par]
    · rw [suppF2, hA, suppF_empty_L, Finset.empty_union] at hk; exact hk
    · rw [suppF2, hA, suppF_empty_L, Finset.empty_union] at hj; exact hj
    · rw [← hA]
  · by_cases hB : q.2 = ∅
    · left; left
      refine ⟨q.1, ⟨⟨hA, ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [hpar, hB]; simp [par]
      · rw [suppF2, hB, suppF_empty_L, Finset.union_empty] at hk; exact hk
      · rw [suppF2, hB, suppF_empty_L, Finset.union_empty] at hj; exact hj
      · rw [← hB]
    · right
      exact ⟨⟨hA, hB, hpar, hk⟩, hj⟩

lemma sum_cst_le (k : ℕ) (j : Fin m) (q : Lab m × Lab m) :
    ∑ C ∈ (hIdx m k).filter (fun A => j ∈ suppF A), ‖cst q.1 q.2 C‖ ≤
      if j ∈ suppF2 q.1 q.2 then 1 else 0 := by
  rw [← Finset.sum_filter_of_ne (p := fun C => C = symmDiff q.1 q.2)]
  · split_ifs with hj
    · calc _ ≤ ∑ C ∈ ((hIdx m k).filter (fun A => j ∈ suppF A)).filter
            (fun C => C = symmDiff q.1 q.2), (1 : ℝ) :=
            Finset.sum_le_sum (fun C _ => cst_norm _ _ _)
        _ = (((hIdx m k).filter (fun A => j ∈ suppF A)).filter
            (fun C => C = symmDiff q.1 q.2)).card := by simp
        _ ≤ 1 := by
          have : (((hIdx m k).filter (fun A => j ∈ suppF A)).filter
              (fun C => C = symmDiff q.1 q.2)).card ≤ 1 := by
            apply Finset.card_le_one.2
            intro a ha b hb
            rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
          exact_mod_cast this
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro C hC
      exfalso
      have h1 := Finset.mem_filter.1 hC
      have h2 := (Finset.mem_filter.1 h1.1).2
      rw [h1.2] at h2
      exact hj (suppF_symmDiff _ _ h2)
  · intro C _ hC
    exact cst_ne _ _ _ (fun h0 => hC (by rw [h0, norm_zero]))

lemma sum_union_le' {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (fun x (_ : x ∈ s ∩ t) => hf x)]

lemma P2 (k : ℕ) (j : Fin m) (w : CoeffArray m) :
    ∑ q ∈ Pj k j, ‖Psi k w q.1 q.2‖ ≤
      2 * ((∑ A ∈ (hIdx m k).filter (fun A => j ∈ suppF A), ‖w.1 A‖) +
        ∑ p ∈ (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2), ‖w.2 p.1 p.2‖) := by
  set H := (hIdx m k).filter (fun A => j ∈ suppF A)
  set G := (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2)
  have hnn : ∀ q : Lab m × Lab m, 0 ≤ ‖Psi k w q.1 q.2‖ := fun _ => norm_nonneg _
  have hcomp : ∀ C ∈ H, ‖∑ q ∈ GIdx m k, cst q.1 q.2 C * w.2 q.1 q.2‖ ≤
      ∑ q ∈ GIdx m k, ‖cst q.1 q.2 C‖ * ‖w.2 q.1 q.2‖ := by
    intro C _
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    simp only [norm_mul]
  have hswap : ∑ C ∈ H, ∑ q ∈ GIdx m k, ‖cst q.1 q.2 C‖ * ‖w.2 q.1 q.2‖ ≤
      ∑ p ∈ G, ‖w.2 p.1 p.2‖ := by
    rw [Finset.sum_comm]
    calc ∑ q ∈ GIdx m k, ∑ C ∈ H, ‖cst q.1 q.2 C‖ * ‖w.2 q.1 q.2‖
        = ∑ q ∈ GIdx m k, (∑ C ∈ H, ‖cst q.1 q.2 C‖) * ‖w.2 q.1 q.2‖ := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ q ∈ GIdx m k, (if j ∈ suppF2 q.1 q.2 then 1 else 0) * ‖w.2 q.1 q.2‖ :=
          Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (sum_cst_le k j q) (norm_nonneg _))
      _ = ∑ p ∈ G, ‖w.2 p.1 p.2‖ := by
          simp only [ite_mul, one_mul, zero_mul]
          rw [Finset.sum_filter]
  have hH1 : ∀ C ∈ H, ‖Psi k w C ∅‖ ≤ ‖w.1 C‖ +
      (1 / 2) * ∑ q ∈ GIdx m k, ‖cst q.1 q.2 C‖ * ‖w.2 q.1 q.2‖ := by
    intro C hC
    have hC0 : C ≠ ∅ := by
      have := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2; exact this.1
    unfold Psi
    rw [if_neg hC0, if_pos rfl]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    linarith [hcomp C hC]
  have hH2 : ∀ C ∈ H, ‖Psi k w ∅ C‖ ≤ ‖w.1 C‖ +
      (1 / 2) * ∑ q ∈ GIdx m k, ‖cst q.1 q.2 C‖ * ‖w.2 q.1 q.2‖ := by
    intro C hC
    have hC0 : C ≠ ∅ := by
      have := (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).2; exact this.1
    unfold Psi
    rw [if_pos rfl, if_neg hC0]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    linarith [hcomp C hC]
  have hG : ∀ p ∈ G, ‖Psi k w p.1 p.2‖ = ‖w.2 p.1 p.2‖ := by
    intro p hp
    have := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
    unfold Psi
    rw [if_neg this.1, if_neg this.2.1]
  calc ∑ q ∈ Pj k j, ‖Psi k w q.1 q.2‖
      ≤ ∑ q ∈ H.image (fun C => (C, (∅ : Lab m))) ∪ H.image (fun C => ((∅ : Lab m), C)) ∪ G,
          ‖Psi k w q.1 q.2‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Pj_cover k j) (fun q _ _ => hnn q)
    _ ≤ (∑ q ∈ H.image (fun C => (C, (∅ : Lab m))), ‖Psi k w q.1 q.2‖ +
          ∑ q ∈ H.image (fun C => ((∅ : Lab m), C)), ‖Psi k w q.1 q.2‖) +
          ∑ q ∈ G, ‖Psi k w q.1 q.2‖ := by
        refine le_trans (sum_union_le' _ _ _ hnn) ?_
        gcongr
        exact sum_union_le' _ _ _ hnn
    _ = (∑ C ∈ H, ‖Psi k w C ∅‖ + ∑ C ∈ H, ‖Psi k w ∅ C‖) + ∑ p ∈ G, ‖w.2 p.1 p.2‖ := by
        rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1),
          Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2), Finset.sum_congr rfl hG]
    _ ≤ (∑ C ∈ H, (‖w.1 C‖ + (1 / 2) * ∑ q ∈ GIdx m k, ‖cst q.1 q.2 C‖ * ‖w.2 q.1 q.2‖) +
          ∑ C ∈ H, (‖w.1 C‖ + (1 / 2) * ∑ q ∈ GIdx m k, ‖cst q.1 q.2 C‖ * ‖w.2 q.1 q.2‖)) +
          ∑ p ∈ G, ‖w.2 p.1 p.2‖ := by
        gcongr with C hC C hC
        · exact hH1 C hC
        · exact hH2 C hC
    _ ≤ 2 * ((∑ A ∈ H, ‖w.1 A‖) + ∑ p ∈ G, ‖w.2 p.1 p.2‖) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith [hswap]


lemma P1 (k : ℕ) (j : Fin m) (w : CoeffArray m) :
    ((Pj k j).filter (fun q => Psi k w q.1 q.2 ≠ 0)).card ≤
      3 * (((hIdx m k).filter (fun A => j ∈ suppF A ∧ w.1 A ≠ 0)).card +
        ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ w.2 p.1 p.2 ≠ 0)).card) := by
  set hn := (hIdx m k).filter (fun A => j ∈ suppF A ∧ w.1 A ≠ 0)
  set gn := (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ w.2 p.1 p.2 ≠ 0)
  have hsub : (Pj k j).filter (fun q => Psi k w q.1 q.2 ≠ 0) ⊆
      hn.image (fun C => (C, (∅ : Lab m))) ∪ hn.image (fun C => ((∅ : Lab m), C)) ∪
      gn.image (fun p => (symmDiff p.1 p.2, (∅ : Lab m))) ∪
      gn.image (fun p => ((∅ : Lab m), symmDiff p.1 p.2)) ∪ gn := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqP, hq0⟩ := hq
    have hqP' := hqP
    rw [mem_Pj] at hqP'
    obtain ⟨hpar, h1, hk, hj⟩ := hqP'
    -- the compensation case
    have comp : ∀ C : Lab m, j ∈ suppF C →
        (∑ p ∈ GIdx m k, cst p.1 p.2 C * w.2 p.1 p.2) ≠ 0 →
        ∃ p ∈ gn, symmDiff p.1 p.2 = C := by
      intro C hjC hS
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
      have hc : cst p.1 p.2 C ≠ 0 := fun h => hp0 (by rw [h, zero_mul])
      have hw : w.2 p.1 p.2 ≠ 0 := fun h => hp0 (by rw [h, mul_zero])
      have hCe := cst_ne _ _ _ hc
      refine ⟨p, Finset.mem_filter.2 ⟨hp, ?_, hw⟩, hCe.symm⟩
      rw [hCe] at hjC
      exact suppF_symmDiff _ _ hjC
    simp only [Finset.mem_union, Finset.mem_image]
    by_cases hA : q.1 = ∅
    · have hB : q.2 ≠ ∅ := by
        intro hB; rw [hA, hB] at h1; simp [suppF2, suppF_empty_L] at h1
      have hjB : j ∈ suppF q.2 := by
        rw [suppF2, hA, suppF_empty_L, Finset.empty_union] at hj; exact hj
      have hq0' : Complex.I * w.1 q.2 - (1 / 2) * ∑ p ∈ GIdx m k, cst p.1 p.2 q.2 * w.2 p.1 p.2 ≠ 0 := by
        have := hq0; unfold Psi at this; rwa [if_pos hA, if_neg hB] at this
      by_cases hw : w.1 q.2 = 0
      · have hS : (∑ p ∈ GIdx m k, cst p.1 p.2 q.2 * w.2 p.1 p.2) ≠ 0 := by
          intro h; apply hq0'; rw [hw, h]; ring
        obtain ⟨p, hp, hpe⟩ := comp q.2 hjB hS
        left; right
        exact ⟨p, hp, by rw [hpe, ← hA]⟩
      · left; left; left; right
        refine ⟨q.2, Finset.mem_filter.2 ⟨?_, hjB, hw⟩, by rw [← hA]⟩
        simp only [hIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hB, ?_, ?_⟩
        · rw [← hpar, hA]; simp [par]
        · rw [suppF2, hA, suppF_empty_L, Finset.empty_union] at hk; exact hk
    · by_cases hB : q.2 = ∅
      · have hjA : j ∈ suppF q.1 := by
          rw [suppF2, hB, suppF_empty_L, Finset.union_empty] at hj; exact hj
        have hq0' : -Complex.I * w.1 q.1 - (1 / 2) * ∑ p ∈ GIdx m k, cst p.1 p.2 q.1 * w.2 p.1 p.2 ≠ 0 := by
          have := hq0; unfold Psi at this; rwa [if_neg hA, if_pos hB] at this
        by_cases hw : w.1 q.1 = 0
        · have hS : (∑ p ∈ GIdx m k, cst p.1 p.2 q.1 * w.2 p.1 p.2) ≠ 0 := by
            intro h; apply hq0'; rw [hw, h]; ring
          obtain ⟨p, hp, hpe⟩ := comp q.1 hjA hS
          left; left; right
          exact ⟨p, hp, by rw [hpe, ← hB]⟩
        · left; left; left; left
          refine ⟨q.1, Finset.mem_filter.2 ⟨?_, hjA, hw⟩, by rw [← hB]⟩
          simp only [hIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hA, ?_, ?_⟩
          · rw [hpar, hB]; simp [par]
          · rw [suppF2, hB, suppF_empty_L, Finset.union_empty] at hk; exact hk
      · right
        have hw : w.2 q.1 q.2 ≠ 0 := by
          have := hq0; unfold Psi at this; rwa [if_neg hA, if_neg hB] at this
        refine Finset.mem_filter.2 ⟨?_, hj, hw⟩
        simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hA, hB, hpar, hk⟩
  calc _ ≤ (hn.image (fun C => (C, (∅ : Lab m))) ∪ hn.image (fun C => ((∅ : Lab m), C)) ∪
      gn.image (fun p => (symmDiff p.1 p.2, (∅ : Lab m))) ∪
      gn.image (fun p => ((∅ : Lab m), symmDiff p.1 p.2)) ∪ gn).card := Finset.card_le_card hsub
    _ ≤ hn.card + hn.card + gn.card + gn.card + gn.card := by
        set i1 := hn.image (fun C => (C, (∅ : Lab m)))
        set i2 := hn.image (fun C => ((∅ : Lab m), C))
        set i3 := gn.image (fun p => (symmDiff p.1 p.2, (∅ : Lab m)))
        set i4 := gn.image (fun p => ((∅ : Lab m), symmDiff p.1 p.2))
        have c1 := Finset.card_union_le (i1 ∪ i2 ∪ i3 ∪ i4) gn
        have c2 := Finset.card_union_le (i1 ∪ i2 ∪ i3) i4
        have c3 := Finset.card_union_le (i1 ∪ i2) i3
        have c4 := Finset.card_union_le i1 i2
        have d1 : i1.card ≤ hn.card := Finset.card_image_le
        have d2 : i2.card ≤ hn.card := Finset.card_image_le
        have d3 : i3.card ≤ gn.card := Finset.card_image_le
        have d4 : i4.card ≤ gn.card := Finset.card_image_le
        omega
    _ ≤ 3 * (hn.card + gn.card) := by omega


lemma Pj_sub (k : ℕ) (j : Fin m) : Pj k j ⊆ chiIdx m k := Finset.filter_subset _ _

lemma chi_maps (k : ℕ) (p : Lab m × Lab m) (hp : p ∈ chiIdx m k) (E : Lab m)
    (hE : E ∈ Es k p.1 p.2) : (p.1 ∪ E, p.2 ∪ E) ∈ chiIdx m k := by
  have h1 : 1 ≤ (suppF2 p.1 p.2).card := by
    simp only [chiIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2.1
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h1
  have hpj : p ∈ Pj k j := Finset.mem_filter.2 ⟨hp, hj⟩
  exact Pj_sub k j (maps_Pj k j p hpj E hE)

lemma y_split (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (xbig : CoeffArray m)
    (p : Lab m × Lab m) (hp : p ∈ chiIdx m k) :
    Tmap k (chi (gen D)) p.1 p.2 = Tmap k (Psi k xbig) p.1 p.2 +
      Tmap k (Psi k (coeffs (gen D) - xbig)) p.1 p.2 := by
  simp only [Tmap_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro E hE
  rw [chi_eq_Psi k D hD _ _ (chi_maps k p hp E hE), Psi_sub]
  ring

lemma thresh_err (ν : ℝ) (hν : 0 < ν) (yh y yb ys : ℂ) (hyh : ‖yh - y‖ ≤ ν) (hy : y = yb + ys) :
    ‖(if 2 * ν < ‖yh‖ then yh else 0) - y‖ ≤ 3 * ν * (if yb ≠ 0 then 1 else 0) + ‖ys‖ := by
  have tri : ‖y‖ ≤ ‖yh‖ + ν := by
    have := norm_sub_norm_le y yh
    rw [norm_sub_rev] at this
    linarith
  have tri2 : ‖yh‖ - ν ≤ ‖y‖ := by
    have := norm_sub_norm_le yh y
    linarith
  split_ifs with h1 h2 h2
  · nlinarith [norm_nonneg ys]
  · push_neg at h2
    rw [h2, zero_add] at hy
    rw [← hy]
    linarith
  · rw [zero_sub, norm_neg]
    push_neg at h1
    nlinarith [norm_nonneg ys]
  · push_neg at h1 h2
    rw [h2, zero_add] at hy
    rw [zero_sub, norm_neg, hy]
    linarith [norm_nonneg ys]

lemma ind_le (k : ℕ) (j : Fin m) (Ψ : Lab m → Lab m → ℂ) :
    (((Pj k j).filter (fun p => Tmap k Ψ p.1 p.2 ≠ 0)).card : ℝ) ≤
      2 ^ k * (((Pj k j).filter (fun q => Ψ q.1 q.2 ≠ 0)).card : ℝ) := by
  have h1 : (((Pj k j).filter (fun p => Tmap k Ψ p.1 p.2 ≠ 0)).card : ℝ) ≤
      ∑ p ∈ Pj k j, ∑ E ∈ Es k p.1 p.2, (if Ψ (p.1 ∪ E) (p.2 ∪ E) ≠ 0 then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum; intro p _
    split_ifs with h
    · push_cast
      rw [Tmap_eq] at h
      obtain ⟨E, hE, hE0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hΨ : Ψ (p.1 ∪ E) (p.2 ∪ E) ≠ 0 := fun h0 => hE0 (by rw [h0, mul_zero])
      calc (1 : ℝ) = if Ψ (p.1 ∪ E) (p.2 ∪ E) ≠ 0 then (1 : ℝ) else 0 := by rw [if_pos hΨ]
        _ ≤ _ := Finset.single_le_sum (f := fun E => if Ψ (p.1 ∪ E) (p.2 ∪ E) ≠ 0 then (1 : ℝ) else 0)
            (fun E _ => by split_ifs <;> norm_num) hE
    · push_cast
      exact Finset.sum_nonneg (fun E _ => by split_ifs <;> norm_num)
  refine le_trans h1 (le_trans (fiber_bound k j (fun A B => if Ψ A B ≠ 0 then (1 : ℝ) else 0)
    (fun A B => by split_ifs <;> norm_num)) (le_of_eq ?_))
  rw [Finset.card_filter, Nat.cast_sum]
  push_cast
  rfl

lemma small_le (k : ℕ) (j : Fin m) (Ψ : Lab m → Lab m → ℂ) :
    ∑ p ∈ Pj k j, ‖Tmap k Ψ p.1 p.2‖ ≤ 2 ^ k * ∑ q ∈ Pj k j, ‖Ψ q.1 q.2‖ := by
  calc ∑ p ∈ Pj k j, ‖Tmap k Ψ p.1 p.2‖
      ≤ ∑ p ∈ Pj k j, ∑ E ∈ Es k p.1 p.2, ‖Ψ (p.1 ∪ E) (p.2 ∪ E)‖ := by
        apply Finset.sum_le_sum; intro p _
        rw [Tmap_eq]
        refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro E _
        rw [norm_mul, norm_sR, one_mul]
    _ ≤ _ := fiber_bound k j (fun A B => ‖Ψ A B‖) (fun _ _ => norm_nonneg _)

lemma locNorm_eq (k : ℕ) (x : CoeffArray m) :
    locNorm k x = ⨆ j : Fin m, ((∑ A ∈ (hIdx m k).filter (fun A => j ∈ suppF A), ‖x.1 A‖) +
      ∑ p ∈ (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2), ‖x.2 p.1 p.2‖) := rfl

lemma le_locNorm (k : ℕ) (x : CoeffArray m) (j : Fin m) :
    ((∑ A ∈ (hIdx m k).filter (fun A => j ∈ suppF A), ‖x.1 A‖) +
      ∑ p ∈ (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2), ‖x.2 p.1 p.2‖) ≤ locNorm k x := by
  rw [locNorm_eq]
  exact le_ciSup (f := fun j : Fin m => ((∑ A ∈ (hIdx m k).filter (fun A => j ∈ suppF A), ‖x.1 A‖) +
      ∑ p ∈ (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2), ‖x.2 p.1 p.2‖))
    (Set.finite_range _).bddAbove j

lemma locNorm_nonneg (k : ℕ) (x : CoeffArray m) : 0 ≤ locNorm k x := by
  rw [locNorm_eq]
  exact Real.iSup_nonneg (fun j => add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

lemma le_cdeg (k : ℕ) (x : CoeffArray m) (j : Fin m) :
    ((hIdx m k).filter (fun A => j ∈ suppF A ∧ x.1 A ≠ 0)).card +
      ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ x.2 p.1 p.2 ≠ 0)).card ≤ cdeg k x := by
  unfold cdeg
  exact Finset.le_sup (f := fun j : Fin m =>
    ((hIdx m k).filter (fun A => j ∈ suppF A ∧ x.1 A ≠ 0)).card +
      ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ x.2 p.1 p.2 ≠ 0)).card) (Finset.mem_univ j)


lemma err_chi (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (d : ℕ) (b ν : ℝ) (xbig : CoeffArray m)
    (yh : Lab m → Lab m → ℂ) (hdeg : cdeg k xbig ≤ d) (hb : locNorm k (coeffs (gen D) - xbig) ≤ b)
    (hν : 0 < ν) (hyh : ∀ p ∈ chiIdx m k, ‖yh p.1 p.2 - Tmap k (chi (gen D)) p.1 p.2‖ ≤ ν) :
    locNormChi k (fun A B => thresh ν yh A B - Tmap k (chi (gen D)) A B) ≤
      9 * 2 ^ k * d * ν + 2 * 2 ^ k * b := by
  have hb0 : 0 ≤ b := le_trans (locNorm_nonneg k _) hb
  rw [locNormChi_eq]
  apply Real.iSup_le _ (by positivity)
  intro j
  set Ψb := Psi k xbig with hΨb
  set Ψs := Psi k (coeffs (gen D) - xbig) with hΨs
  have hpt : ∀ p ∈ Pj k j, ‖thresh ν yh p.1 p.2 - Tmap k (chi (gen D)) p.1 p.2‖ ≤
      3 * ν * (if Tmap k Ψb p.1 p.2 ≠ 0 then 1 else 0) + ‖Tmap k Ψs p.1 p.2‖ := by
    intro p hp
    exact thresh_err ν hν _ _ _ _ (hyh p (Pj_sub k j hp)) (y_split k D hD xbig p (Pj_sub k j hp))
  have hc1 := ind_le k j Ψb
  have hc2 : (((Pj k j).filter (fun q => Ψb q.1 q.2 ≠ 0)).card : ℝ) ≤ 3 * d := by
    have h1 := P1 k j xbig
    rw [← hΨb] at h1
    have h2 := le_cdeg k xbig j
    have : ((Pj k j).filter (fun q => Ψb q.1 q.2 ≠ 0)).card ≤ 3 * d := by omega
    exact_mod_cast this
  have hs1 := small_le k j Ψs
  have hs2 := P2 k j (coeffs (gen D) - xbig)
  have hs3 := le_locNorm k (coeffs (gen D) - xbig) j
  calc ∑ p ∈ Pj k j, ‖thresh ν yh p.1 p.2 - Tmap k (chi (gen D)) p.1 p.2‖
      ≤ ∑ p ∈ Pj k j, (3 * ν * (if Tmap k Ψb p.1 p.2 ≠ 0 then 1 else 0) + ‖Tmap k Ψs p.1 p.2‖) :=
        Finset.sum_le_sum hpt
    _ = 3 * ν * (((Pj k j).filter (fun p => Tmap k Ψb p.1 p.2 ≠ 0)).card : ℝ) +
          ∑ p ∈ Pj k j, ‖Tmap k Ψs p.1 p.2‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
        push_cast; rfl
    _ ≤ 3 * ν * (2 ^ k * (3 * d)) + 2 ^ k * (2 * b) := by
        gcongr
        · exact le_trans hc1 (mul_le_mul_of_nonneg_left hc2 (by positivity))
        · exact le_trans hs1 (mul_le_mul_of_nonneg_left (le_trans hs2 (by linarith)) (by positivity))
    _ = 9 * 2 ^ k * d * ν + 2 * 2 ^ k * b := by ring

lemma Tinv_sub (k : ℕ) (z z' : Lab m → Lab m → ℂ) (A B : Lab m) :
    Tinv k (fun A B => z A B - z' A B) A B = Tinv k z A B - Tinv k z' A B := by
  simp only [Tinv_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro E _; ring

lemma locNormChi_congr (k : ℕ) (z z' : Lab m → Lab m → ℂ)
    (h : ∀ p ∈ chiIdx m k, z p.1 p.2 = z' p.1 p.2) : locNormChi k z = locNormChi k z' := by
  rw [locNormChi_eq, locNormChi_eq]
  congr 1; funext j
  apply Finset.sum_congr rfl; intro p hp
  rw [h p (Pj_sub k j hp)]

lemma extract_sub_coeffs (z : Lab m → Lab m → ℂ) (L : SOp m) :
    extract z - coeffs L = extract (fun A B => z A B - chi L A B) := by
  unfold extract coeffs
  ext A
  · simp only [Prod.fst_sub, Pi.sub_apply]; ring
  · simp only [Prod.snd_sub, Pi.sub_apply]

lemma locNorm_extract (k : ℕ) (w : Lab m → Lab m → ℂ) : locNorm k (extract w) ≤ locNormChi k w := by
  rw [locNorm_eq]
  apply Real.iSup_le _ (locNormChi_nonneg k w)
  intro j
  refine le_trans ?_ (le_locNormChi k w j)
  set H := (hIdx m k).filter (fun A => j ∈ suppF A)
  set G := (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2)
  have h1 : ∀ A ∈ H, ‖(extract w).1 A‖ ≤ ‖w A ∅‖ + ‖w ∅ A‖ := by
    intro A _
    simp only [extract]
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_two]
    have := norm_sub_le (w A ∅) (w ∅ A)
    have h0 : 0 ≤ ‖w A ∅‖ + ‖w ∅ A‖ := by positivity
    linarith
  have hH0 : ∀ A ∈ H, A ≠ ∅ := by
    intro A hA; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hA).1).2.1
  have hsub : H.image (fun C => (C, (∅ : Lab m))) ∪ H.image (fun C => ((∅ : Lab m), C)) ∪ G ⊆ Pj k j := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hq
        have hC' := Finset.mem_filter.1 hC
        have hC'' := (Finset.mem_filter.1 hC'.1).2
        rw [mem_Pj]
        simp only [suppF2, suppF_empty_L, Finset.union_empty]
        refine ⟨by rw [hC''.2.1]; simp [par], Finset.card_pos.2 ⟨j, hC'.2⟩, hC''.2.2, hC'.2⟩
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hq
        have hC' := Finset.mem_filter.1 hC
        have hC'' := (Finset.mem_filter.1 hC'.1).2
        rw [mem_Pj]
        simp only [suppF2, suppF_empty_L, Finset.empty_union]
        refine ⟨by rw [hC''.2.1]; simp [par], Finset.card_pos.2 ⟨j, hC'.2⟩, hC''.2.2, hC'.2⟩
    · have hq' := Finset.mem_filter.1 hq
      have hq'' := (Finset.mem_filter.1 hq'.1).2
      rw [mem_Pj]
      exact ⟨hq''.2.2.1, Finset.card_pos.2 ⟨j, hq'.2⟩, hq''.2.2.2, hq'.2⟩
  have hd1 : Disjoint (H.image (fun C => (C, (∅ : Lab m)))) (H.image (fun C => ((∅ : Lab m), C))) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨C', hC', hq⟩ := Finset.mem_image.1 h2
    have := congrArg Prod.fst hq
    simp only at this
    exact hH0 C hC this.symm
  have hd2 : Disjoint (H.image (fun C => (C, (∅ : Lab m))) ∪ H.image (fun C => ((∅ : Lab m), C))) G := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hG := (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2
    rcases Finset.mem_union.1 h1 with h | h
    · obtain ⟨C, _, rfl⟩ := Finset.mem_image.1 h; exact hG.2.1 rfl
    · obtain ⟨C, _, rfl⟩ := Finset.mem_image.1 h; exact hG.1 rfl
  calc (∑ A ∈ H, ‖(extract w).1 A‖) + ∑ p ∈ G, ‖(extract w).2 p.1 p.2‖
      ≤ (∑ A ∈ H, (‖w A ∅‖ + ‖w ∅ A‖)) + ∑ p ∈ G, ‖w p.1 p.2‖ := by
        gcongr with A hA
        · exact h1 A hA
        · simp [extract]
    _ = ∑ q ∈ H.image (fun C => (C, (∅ : Lab m))) ∪ H.image (fun C => ((∅ : Lab m), C)) ∪ G,
          ‖w q.1 q.2‖ := by
        rw [Finset.sum_union hd2, Finset.sum_union hd1,
          Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1),
          Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2), Finset.sum_add_distrib]
    _ ≤ ∑ q ∈ Pj k j, ‖w q.1 q.2‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)


lemma chiIdx_card (k : ℕ) (p : Lab m × Lab m) (hp : p ∈ chiIdx m k) : (suppF2 p.1 p.2).card ≤ k := by
  simp only [chiIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2.2

lemma loc_bound (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (d : ℕ) (b ν : ℝ) (xbig : CoeffArray m)
    (yh : Lab m → Lab m → ℂ) (hdeg : cdeg k xbig ≤ d) (hb : locNorm k (coeffs (gen D) - xbig) ≤ b)
    (hν : 0 < ν) (hyh : ∀ p ∈ chiIdx m k, ‖yh p.1 p.2 - Tmap k (chi (gen D)) p.1 p.2‖ ≤ ν) :
    locNorm k (thrInvert k ν yh - coeffs (gen D)) ≤ 9 * 4 ^ k * d * ν + 2 * 4 ^ k * b := by
  unfold thrInvert
  rw [extract_sub_coeffs]
  refine le_trans (locNorm_extract k _) ?_
  have hcongr : locNormChi k (fun A B => Tinv k (thresh ν yh) A B - chi (gen D) A B) =
      locNormChi k (Tinv k (fun A B => thresh ν yh A B - Tmap k (chi (gen D)) A B)) := by
    apply locNormChi_congr
    intro p hp
    rw [Tinv_sub, part1a k (chi (gen D)) p.1 p.2 (chiIdx_card k p hp)]
  rw [hcongr]
  refine le_trans (part2_inv k _) ?_
  have h := err_chi k D hD d b ν xbig yh hdeg hb hν hyh
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  calc 2 ^ k * locNormChi k (fun A B => thresh ν yh A B - Tmap k (chi (gen D)) A B)
      ≤ 2 ^ k * (9 * 2 ^ k * d * ν + 2 * 2 ^ k * b) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 9 * 4 ^ k * d * ν + 2 * 4 ^ k * b := by rw [h4]; ring

lemma ind_le_inv (k : ℕ) (j : Fin m) (Ψ : Lab m → Lab m → ℂ) :
    (((Pj k j).filter (fun p => Tinv k Ψ p.1 p.2 ≠ 0)).card : ℝ) ≤
      2 ^ k * (((Pj k j).filter (fun q => Ψ q.1 q.2 ≠ 0)).card : ℝ) := by
  have h1 : (((Pj k j).filter (fun p => Tinv k Ψ p.1 p.2 ≠ 0)).card : ℝ) ≤
      ∑ p ∈ Pj k j, ∑ E ∈ Es k p.1 p.2, (if Ψ (p.1 ∪ E) (p.2 ∪ E) ≠ 0 then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum; intro p _
    split_ifs with h
    · push_cast
      rw [Tinv_eq] at h
      obtain ⟨E, hE, hE0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hΨ : Ψ (p.1 ∪ E) (p.2 ∪ E) ≠ 0 := fun h0 => hE0 (by rw [h0, mul_zero])
      calc (1 : ℝ) = if Ψ (p.1 ∪ E) (p.2 ∪ E) ≠ 0 then (1 : ℝ) else 0 := by rw [if_pos hΨ]
        _ ≤ _ := Finset.single_le_sum (f := fun E => if Ψ (p.1 ∪ E) (p.2 ∪ E) ≠ 0 then (1 : ℝ) else 0)
            (fun E _ => by split_ifs <;> norm_num) hE
    · push_cast
      exact Finset.sum_nonneg (fun E _ => by split_ifs <;> norm_num)
  refine le_trans h1 (le_trans (fiber_bound k j (fun A B => if Ψ A B ≠ 0 then (1 : ℝ) else 0)
    (fun A B => by split_ifs <;> norm_num)) (le_of_eq ?_))
  rw [Finset.card_filter, Nat.cast_sum]
  push_cast
  rfl

lemma thr_count (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (d : ℕ) (b ν : ℝ) (xbig : CoeffArray m)
    (yh : Lab m → Lab m → ℂ) (hdeg : cdeg k xbig ≤ d) (hb : locNorm k (coeffs (gen D) - xbig) ≤ b)
    (hν : 0 < ν) (hyh : ∀ p ∈ chiIdx m k, ‖yh p.1 p.2 - Tmap k (chi (gen D)) p.1 p.2‖ ≤ ν)
    (j : Fin m) :
    (((Pj k j).filter (fun q => thresh ν yh q.1 q.2 ≠ 0)).card : ℝ) ≤
      2 ^ k * (3 * d) + 2 ^ k * (2 * b) / ν := by
  set Ψb := Psi k xbig with hΨb
  set Ψs := Psi k (coeffs (gen D) - xbig) with hΨs
  have hsub : (Pj k j).filter (fun q => thresh ν yh q.1 q.2 ≠ 0) ⊆
      (Pj k j).filter (fun q => Tmap k Ψb q.1 q.2 ≠ 0) ∪
        (Pj k j).filter (fun q => ν < ‖Tmap k Ψs q.1 q.2‖) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqP, hq0⟩ := hq
    have hsplit := y_split k D hD xbig q (Pj_sub k j hqP)
    have hy := hyh q (Pj_sub k j hqP)
    have hbig : 2 * ν < ‖yh q.1 q.2‖ := by
      by_contra h
      apply hq0
      unfold thresh
      rw [if_neg h]
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hb0 : Tmap k Ψb q.1 q.2 = 0
    · right
      refine ⟨hqP, ?_⟩
      rw [hb0, zero_add] at hsplit
      rw [← hsplit]
      have := norm_sub_norm_le (yh q.1 q.2) (Tmap k (chi (gen D)) q.1 q.2)
      linarith
    · left; exact ⟨hqP, hb0⟩
  have hc1 := ind_le k j Ψb
  have hc2 : (((Pj k j).filter (fun q => Ψb q.1 q.2 ≠ 0)).card : ℝ) ≤ 3 * d := by
    have h1 := P1 k j xbig
    rw [← hΨb] at h1
    have h2 := le_cdeg k xbig j
    have : ((Pj k j).filter (fun q => Ψb q.1 q.2 ≠ 0)).card ≤ 3 * d := by omega
    exact_mod_cast this
  have hs1 := small_le k j Ψs
  have hs2 := P2 k j (coeffs (gen D) - xbig)
  have hs3 := le_locNorm k (coeffs (gen D) - xbig) j
  have hmark : (((Pj k j).filter (fun q => ν < ‖Tmap k Ψs q.1 q.2‖)).card : ℝ) * ν ≤
      ∑ q ∈ Pj k j, ‖Tmap k Ψs q.1 q.2‖ := by
    calc (((Pj k j).filter (fun q => ν < ‖Tmap k Ψs q.1 q.2‖)).card : ℝ) * ν
        = ∑ q ∈ (Pj k j).filter (fun q => ν < ‖Tmap k Ψs q.1 q.2‖), ν := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ (Pj k j).filter (fun q => ν < ‖Tmap k Ψs q.1 q.2‖), ‖Tmap k Ψs q.1 q.2‖ :=
          Finset.sum_le_sum (fun q hq => le_of_lt (Finset.mem_filter.1 hq).2)
      _ ≤ ∑ q ∈ Pj k j, ‖Tmap k Ψs q.1 q.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)
  have hmark2 : (((Pj k j).filter (fun q => ν < ‖Tmap k Ψs q.1 q.2‖)).card : ℝ) ≤
      2 ^ k * (2 * b) / ν := by
    rw [le_div_iff₀ hν]
    refine le_trans hmark (le_trans hs1 (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    linarith
  calc (((Pj k j).filter (fun q => thresh ν yh q.1 q.2 ≠ 0)).card : ℝ)
      ≤ (((Pj k j).filter (fun q => Tmap k Ψb q.1 q.2 ≠ 0) ∪
          (Pj k j).filter (fun q => ν < ‖Tmap k Ψs q.1 q.2‖)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (((Pj k j).filter (fun q => Tmap k Ψb q.1 q.2 ≠ 0)).card : ℝ) +
          (((Pj k j).filter (fun q => ν < ‖Tmap k Ψs q.1 q.2‖)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ 2 ^ k * (3 * d) + 2 ^ k * (2 * b) / ν := by
        gcongr
        exact le_trans hc1 (mul_le_mul_of_nonneg_left hc2 (by positivity))


/-- the local count entering `cdeg` -/
noncomputable def cnt (k : ℕ) (x : CoeffArray m) (j : Fin m) : ℕ :=
  ((hIdx m k).filter (fun A => j ∈ suppF A ∧ x.1 A ≠ 0)).card +
    ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ x.2 p.1 p.2 ≠ 0)).card

lemma cdeg_eq (k : ℕ) (x : CoeffArray m) : cdeg k x = Finset.univ.sup (cnt k x) := rfl

lemma cdeg_le_real (k : ℕ) (x : CoeffArray m) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ j, (cnt k x j : ℝ) ≤ r) : (cdeg k x : ℝ) ≤ r := by
  have h1 : cdeg k x ≤ ⌊r⌋₊ := by
    rw [cdeg_eq]
    apply Finset.sup_le
    intro j _
    exact Nat.le_floor (h j)
  calc (cdeg k x : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ r := Nat.floor_le hr

lemma cnt_extract (k : ℕ) (z : Lab m → Lab m → ℂ) (j : Fin m) :
    cnt k (extract z) j ≤ 3 * ((Pj k j).filter (fun q => z q.1 q.2 ≠ 0)).card := by
  unfold cnt
  set Z := (Pj k j).filter (fun q => z q.1 q.2 ≠ 0)
  have hA : ((hIdx m k).filter (fun A => j ∈ suppF A ∧ (extract z).1 A ≠ 0)) ⊆
      (hIdx m k).filter (fun A => j ∈ suppF A ∧ z A ∅ ≠ 0) ∪
        (hIdx m k).filter (fun A => j ∈ suppF A ∧ z ∅ A ≠ 0) := by
    intro A hA
    rw [Finset.mem_filter] at hA
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : z A ∅ = 0
    · right
      refine ⟨hA.1, hA.2.1, ?_⟩
      intro h2; apply hA.2.2; simp only [extract]; rw [h, h2]; ring
    · left; exact ⟨hA.1, hA.2.1, h⟩
  have hmemP : ∀ A ∈ hIdx m k, j ∈ suppF A → (A, (∅ : Lab m)) ∈ Pj k j ∧ ((∅ : Lab m), A) ∈ Pj k j := by
    intro A hA hj
    have hA' := (Finset.mem_filter.1 hA).2
    constructor
    · rw [mem_Pj]; simp only [suppF2, suppF_empty_L, Finset.union_empty]
      exact ⟨by rw [hA'.2.1]; simp [par], Finset.card_pos.2 ⟨j, hj⟩, hA'.2.2, hj⟩
    · rw [mem_Pj]; simp only [suppF2, suppF_empty_L, Finset.empty_union]
      exact ⟨by rw [hA'.2.1]; simp [par], Finset.card_pos.2 ⟨j, hj⟩, hA'.2.2, hj⟩
  have c1 : ((hIdx m k).filter (fun A => j ∈ suppF A ∧ z A ∅ ≠ 0)).card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (fun A => (A, (∅ : Lab m)))
    · intro A hA
      have hA' := Finset.mem_filter.1 (Finset.mem_coe.1 hA)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hmemP A hA'.1 hA'.2.1).1, hA'.2.2⟩)
    · intro a _ b _ h; exact (Prod.mk.inj h).1
  have c2 : ((hIdx m k).filter (fun A => j ∈ suppF A ∧ z ∅ A ≠ 0)).card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (fun A => ((∅ : Lab m), A))
    · intro A hA
      have hA' := Finset.mem_filter.1 (Finset.mem_coe.1 hA)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hmemP A hA'.1 hA'.2.1).2, hA'.2.2⟩)
    · intro a _ b _ h; exact (Prod.mk.inj h).2
  have c3 : ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ (extract z).2 p.1 p.2 ≠ 0)).card ≤
      Z.card := by
    apply Finset.card_le_card
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    have hG := (Finset.mem_filter.1 hp'.1).2
    refine Finset.mem_filter.2 ⟨?_, hp'.2.2⟩
    rw [mem_Pj]
    exact ⟨hG.2.2.1, Finset.card_pos.2 ⟨j, hp'.2.1⟩, hG.2.2.2, hp'.2.1⟩
  have c0 := Finset.card_le_card hA
  have c4 := Finset.card_union_le ((hIdx m k).filter (fun A => j ∈ suppF A ∧ z A ∅ ≠ 0))
    ((hIdx m k).filter (fun A => j ∈ suppF A ∧ z ∅ A ≠ 0))
  omega

lemma deg_bound (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (d : ℕ) (b ν : ℝ) (xbig : CoeffArray m)
    (yh : Lab m → Lab m → ℂ) (hdeg : cdeg k xbig ≤ d) (hb : locNorm k (coeffs (gen D) - xbig) ≤ b)
    (hν : 0 < ν) (hyh : ∀ p ∈ chiIdx m k, ‖yh p.1 p.2 - Tmap k (chi (gen D)) p.1 p.2‖ ≤ ν)
    (j : Fin m) :
    (cnt k (thrInvert k ν yh) j : ℝ) ≤ 9 * 4 ^ k * (d + b / ν) := by
  have hb0 : 0 ≤ b := le_trans (locNorm_nonneg k _) hb
  have h1 := cnt_extract k (Tinv k (thresh ν yh)) j
  have h2 := ind_le_inv k j (thresh ν yh)
  have h3 := thr_count k D hD d b ν xbig yh hdeg hb hν hyh j
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have h1' : (cnt k (thrInvert k ν yh) j : ℝ) ≤
      3 * (((Pj k j).filter (fun q => Tinv k (thresh ν yh) q.1 q.2 ≠ 0)).card : ℝ) := by
    exact_mod_cast h1
  have hbν : 0 ≤ b / ν := div_nonneg hb0 hν.le
  calc (cnt k (thrInvert k ν yh) j : ℝ)
      ≤ 3 * (2 ^ k * (2 ^ k * (3 * d) + 2 ^ k * (2 * b) / ν)) := by
        refine le_trans h1' ?_
        gcongr
        exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = 4 ^ k * (9 * d + 6 * (b / ν)) := by rw [h4]; ring
    _ ≤ 4 ^ k * (9 * d + 9 * (b / ν)) := by gcongr; norm_num
    _ = 9 * 4 ^ k * (d + b / ν) := by ring


lemma coeffs_real (D : Decomp m) (A : Lab m) :
    (coeffs (gen D)).1 A = (((coeffs (gen D)).1 A).re : ℂ) := by
  by_cases hA : A = ∅
  · subst hA
    simp [coeffs]
  · have h : (coeffs (gen D)).1 A =
        ((∑ e : Finset (Fin m), (if A ∈ Iep e 0 then (D e).h A else 0) : ℝ) : ℂ) := by
      simp only [coeffs]
      unfold gen
      rw [chi_sum, chi_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      push_cast
      apply Finset.sum_congr rfl; intro e _
      have := chi_term_h m e (D e) A hA
      simp only [Decomp.term]
      rw [this]
      split_ifs
      · rw [mul_comm (-2 : ℂ), ← mul_assoc, ← mul_assoc, show Complex.I / 2 * Complex.I = -1 / 2 by
          rw [div_mul_eq_mul_div, Complex.I_mul_I]]
        ring
      · simp
    rw [h, Complex.ofReal_re]

lemma coeffs_herm (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (A B : Lab m) (hA : A ≠ ∅)
    (hB : B ≠ ∅) : (coeffs (gen D)).2 A B = star ((coeffs (gen D)).2 B A) := by
  simp only [coeffs]
  unfold gen
  rw [chi_sum, chi_sum, star_sum]
  apply Finset.sum_congr rfl; intro e _
  simp only [Decomp.term]
  rw [chi_term_K m e (D e) A B hA hB, chi_term_K m e (D e) B A hB hA, star_sum]
  apply Finset.sum_congr rfl; intro p _
  by_cases h : A ∈ Iep e p.val ∧ B ∈ Iep e p.val
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    have hH := (hD.2 e p).isHermitian
    have := hH.apply ⟨A, h.1⟩ ⟨B, h.2⟩
    simp only [Matrix.of_apply] at this
    exact this.symm
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩), star_zero]

lemma G_swap (k : ℕ) (j : Fin m) (p : Lab m × Lab m)
    (hp : p ∈ (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2)) :
    p.swap ∈ (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2) := by
  simp only [GIdx, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
    Prod.snd_swap] at hp ⊢
  have hs : suppF2 p.2 p.1 = suppF2 p.1 p.2 := by simp only [suppF2]; exact Finset.union_comm _ _
  rw [hs]
  exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.1.symm, hp.1.2.2.2⟩, hp.2⟩

lemma sum_swap (k : ℕ) (j : Fin m) (f : Lab m × Lab m → ℝ) :
    ∑ p ∈ (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2), f p.swap =
      ∑ p ∈ (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2), f p := by
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => G_swap k j p hp)
    (fun p hp => G_swap k j p hp) (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) ?_
  intro p _; rfl

lemma rh_loc (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (xh : CoeffArray m) :
    locNorm k (realHerm xh - coeffs (gen D)) ≤ locNorm k (xh - coeffs (gen D)) := by
  rw [locNorm_eq (x := realHerm xh - coeffs (gen D))]
  apply Real.iSup_le _ (locNorm_nonneg k _)
  intro j
  refine le_trans ?_ (le_locNorm k (xh - coeffs (gen D)) j)
  set x := coeffs (gen D)
  set G := (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2)
  have hh : ∀ A, ‖(realHerm xh - x).1 A‖ ≤ ‖(xh - x).1 A‖ := by
    intro A
    simp only [realHerm, Prod.fst_sub, Pi.sub_apply]
    rw [coeffs_real D A]
    rw [← Complex.ofReal_sub, Complex.norm_real]
    have : (xh.1 A).re - (x.1 A).re = (xh.1 A - ((x.1 A).re : ℂ)).re := by
      simp
    rw [this]
    exact Complex.abs_re_le_norm _
  have hg : ∀ p ∈ G, ‖(realHerm xh - x).2 p.1 p.2‖ ≤
      (1 / 2) * ‖(xh - x).2 p.1 p.2‖ + (1 / 2) * ‖(xh - x).2 p.swap.1 p.swap.2‖ := by
    intro p hp
    have hG := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
    simp only [realHerm, Prod.snd_sub, Pi.sub_apply, Prod.fst_swap, Prod.snd_swap]
    have hx := coeffs_herm k D hD p.1 p.2 hG.1 hG.2.1
    have e : (xh.2 p.1 p.2 + star (xh.2 p.2 p.1)) / 2 - x.2 p.1 p.2 =
        (1 / 2 : ℂ) * (xh.2 p.1 p.2 - x.2 p.1 p.2) +
          (1 / 2 : ℂ) * star (xh.2 p.2 p.1 - x.2 p.2 p.1) := by
      rw [star_sub, ← hx]
      ring
    rw [e]
    refine le_trans (norm_add_le _ _) (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_star]
    norm_num
  calc (∑ A ∈ (hIdx m k).filter (fun A => j ∈ suppF A), ‖(realHerm xh - x).1 A‖) +
        ∑ p ∈ G, ‖(realHerm xh - x).2 p.1 p.2‖
      ≤ (∑ A ∈ (hIdx m k).filter (fun A => j ∈ suppF A), ‖(xh - x).1 A‖) +
        ∑ p ∈ G, ((1 / 2) * ‖(xh - x).2 p.1 p.2‖ + (1 / 2) * ‖(xh - x).2 p.swap.1 p.swap.2‖) := by
        gcongr with A _ p hp
        · exact hh A
        · exact hg p hp
    _ = (∑ A ∈ (hIdx m k).filter (fun A => j ∈ suppF A), ‖(xh - x).1 A‖) +
        ∑ p ∈ G, ‖(xh - x).2 p.1 p.2‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_swap k j (fun p => ‖(xh - x).2 p.1 p.2‖)]
        ring

lemma rh_cnt (k : ℕ) (xh : CoeffArray m) (j : Fin m) : cnt k (realHerm xh) j ≤ 2 * cnt k xh j := by
  unfold cnt
  set G := (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2)
  have h1 : ((hIdx m k).filter (fun A => j ∈ suppF A ∧ (realHerm xh).1 A ≠ 0)).card ≤
      ((hIdx m k).filter (fun A => j ∈ suppF A ∧ xh.1 A ≠ 0)).card := by
    apply Finset.card_le_card
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    refine ⟨hA.1, hA.2.1, fun h => hA.2.2 ?_⟩
    simp [realHerm, h]
  have h2 : ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ (realHerm xh).2 p.1 p.2 ≠ 0)) ⊆
      ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ xh.2 p.1 p.2 ≠ 0)) ∪
        ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ xh.2 p.2 p.1 ≠ 0)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : xh.2 p.1 p.2 = 0
    · right
      refine ⟨hp.1, hp.2.1, fun h' => hp.2.2 ?_⟩
      simp [realHerm, h, h']
    · left; exact ⟨hp.1, hp.2.1, h⟩
  have h3 : ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ xh.2 p.2 p.1 ≠ 0)).card =
      ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ xh.2 p.1 p.2 ≠ 0)).card := by
    have e1 : (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ xh.2 p.2 p.1 ≠ 0) =
        G.filter (fun p => xh.2 p.2 p.1 ≠ 0) := by
      rw [Finset.filter_filter]
    have e2 : (GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ xh.2 p.1 p.2 ≠ 0) =
        G.filter (fun p => xh.2 p.1 p.2 ≠ 0) := by
      rw [Finset.filter_filter]
    rw [e1, e2]
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun p _ => Prod.swap_swap p)
      (fun p _ => Prod.swap_swap p)
    · intro p hp
      have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨G_swap k j p hp'.1, hp'.2⟩)
    · intro p hp
      have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨G_swap k j p hp'.1, hp'.2⟩)
  have h4 := Finset.card_le_card h2
  have h5 := Finset.card_union_le ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ xh.2 p.1 p.2 ≠ 0))
    ((GIdx m k).filter (fun p => j ∈ suppF2 p.1 p.2 ∧ xh.2 p.2 p.1 ≠ 0))
  omega

end L71

open L71 in
theorem solL71 (k : ℕ) (hk : 1 ≤ k) :
    (∀ {m : ℕ} (y : Lab m → Lab m → ℂ), ∀ p ∈ chiIdx m k,
      Tinv k (Tmap k y) p.1 p.2 = y p.1 p.2 ∧ Tmap k (Tinv k y) p.1 p.2 = y p.1 p.2) ∧
    (∀ {m : ℕ} (z : Lab m → Lab m → ℂ),
      locNormChi k (Tmap k z) ≤ 2 ^ k * locNormChi k z ∧
      locNormChi k (Tinv k z) ≤ 2 ^ k * locNormChi k z) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (D : Decomp m), IsWitness k D →
      ∀ (d : ℕ) (b ν : ℝ) (xbig : CoeffArray m) (yh : Lab m → Lab m → ℂ),
        cdeg k xbig ≤ d → locNorm k (coeffs (gen D) - xbig) ≤ b → 0 < ν →
        (∀ p ∈ chiIdx m k, ‖yh p.1 p.2 - Tmap k (chi (gen D)) p.1 p.2‖ ≤ ν) →
        locNorm k (thrInvert k ν yh - coeffs (gen D)) ≤ 9 * 4 ^ k * d * ν + 2 * 4 ^ k * b ∧
        (cdeg k (thrInvert k ν yh) : ℝ) ≤ C * (d + b / ν) ∧
        locNorm k (realHerm (thrInvert k ν yh) - coeffs (gen D)) ≤
          9 * 4 ^ k * d * ν + 2 * 4 ^ k * b ∧
        (cdeg k (realHerm (thrInvert k ν yh)) : ℝ) ≤ 2 * C * (d + b / ν) := by
  refine ⟨fun y p hp => ⟨part1a k y p.1 p.2 (chiIdx_card k p hp),
    part1b k y p.1 p.2 (chiIdx_card k p hp)⟩, fun z => ⟨part2_map k z, part2_inv k z⟩,
    9 * 4 ^ k, by positivity, ?_⟩
  intro m D hD d b ν xbig yh hdeg hb hν hyh
  have hb0 : 0 ≤ b := le_trans (locNorm_nonneg k _) hb
  have hpos : 0 ≤ 9 * 4 ^ k * ((d : ℝ) + b / ν) := by
    have : 0 ≤ b / ν := div_nonneg hb0 hν.le
    positivity
  have hloc := loc_bound k D hD d b ν xbig yh hdeg hb hν hyh
  refine ⟨hloc, ?_, le_trans (rh_loc k D hD _) hloc, ?_⟩
  · exact cdeg_le_real k _ _ hpos (fun j => deg_bound k D hD d b ν xbig yh hdeg hb hν hyh j)
  · apply cdeg_le_real k _ _ (by linarith)
    intro j
    have h1 := rh_cnt k (thrInvert k ν yh) j
    have h2 := deg_bound k D hD d b ν xbig yh hdeg hb hν hyh j
    have h1' : (cnt k (realHerm (thrInvert k ν yh)) j : ℝ) ≤ 2 * (cnt k (thrInvert k ν yh) j : ℝ) := by
      exact_mod_cast h1
    calc (cnt k (realHerm (thrInvert k ν yh)) j : ℝ) ≤ 2 * (cnt k (thrInvert k ν yh) j : ℝ) := h1'
      _ ≤ 2 * (9 * 4 ^ k * (d + b / ν)) := by linarith
      _ = 2 * (9 * 4 ^ k) * (d + b / ν) := by ring

/-- Lemma 7.1 (Signed inversion with local coefficient control), arXiv:2610.00448v1, p. 25.
(i) The inverse of `T` on `𝓘^χ_k` is
`χ_{A,B} = Σ_{E ⊆ ℳ(Rᶜ), |R ∪ supp_f(E)| ≤ k} (−1)^{|supp_f(E)|} s_R(A,B;E) y_{A⊔E,B⊔E}` (79).
(ii) Both `T` and `T^{−1}` have induced local coefficient one-norm at most `2^k`.
(iii) There is `C_k` such that for `L ∈ L_k` with coefficients `x = (h, G)` satisfying (78)
(`deg(x^{big}) ≤ d`, `‖x − x^{big}‖_{loc,1} ≤ b`), every `ν > 0` and every `ŷ` with
`‖ŷ − y‖_∞ ≤ ν` (`y = Tχ`), the thresholded `ỹ_{A,B} = ŷ_{A,B} 1{|ŷ_{A,B}| > 2ν}` (80) and
`x̂` extracted from `T^{−1}ỹ` by (19)–(20) satisfy `‖x̂ − x‖_{loc,1} ≤ 9·4^k dν + 2·4^k b` (81) and
`deg(x̂) ≤ C_k(d + b/ν)`; taking the real part of `ĥ` and the Hermitian part of `Ĝ` preserves the
error bound and changes this degree bound by at most the factor `2`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    (∀ {m : ℕ} (y : Lab m → Lab m → ℂ), ∀ p ∈ chiIdx m k,
      Tinv k (Tmap k y) p.1 p.2 = y p.1 p.2 ∧ Tmap k (Tinv k y) p.1 p.2 = y p.1 p.2) ∧
    (∀ {m : ℕ} (z : Lab m → Lab m → ℂ),
      locNormChi k (Tmap k z) ≤ 2 ^ k * locNormChi k z ∧
      locNormChi k (Tinv k z) ≤ 2 ^ k * locNormChi k z) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (D : Decomp m), IsWitness k D →
      ∀ (d : ℕ) (b ν : ℝ) (xbig : CoeffArray m) (yh : Lab m → Lab m → ℂ),
        cdeg k xbig ≤ d → locNorm k (coeffs (gen D) - xbig) ≤ b → 0 < ν →
        (∀ p ∈ chiIdx m k, ‖yh p.1 p.2 - Tmap k (chi (gen D)) p.1 p.2‖ ≤ ν) →
        locNorm k (thrInvert k ν yh - coeffs (gen D)) ≤ 9 * 4 ^ k * d * ν + 2 * 4 ^ k * b ∧
        (cdeg k (thrInvert k ν yh) : ℝ) ≤ C * (d + b / ν) ∧
        locNorm k (realHerm (thrInvert k ν yh) - coeffs (gen D)) ≤
          9 * 4 ^ k * d * ν + 2 * 4 ^ k * b ∧
        (cdeg k (realHerm (thrInvert k ν yh)) : ℝ) ≤ 2 * C * (d + b / ν) :=
  solL71 k hk
