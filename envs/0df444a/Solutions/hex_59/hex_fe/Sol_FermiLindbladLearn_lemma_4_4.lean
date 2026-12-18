-- Prove2me | solution 1 for FermiLindbladLearn.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:48:30.563676+00:00
-- url     : https://prove2.me/submissions/a84e7174-ead9-46f1-97a3-c2e97cb89c03

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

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

end Maj

open Maj in
/-- **Lemma 4.4** (Signed dressed inversion), arXiv:2610.00448v1, p. 10. -/
theorem solution {m : ℕ} (hm : 1 ≤ m) (L : SOp m) (hL : IsParityCov L) (A B : Lab m) :
    chi L A B = (((2 : ℂ) ^ m) ^ 3)⁻¹ *
      ∑ C : Lab m, ∑ D : Lab m,
        (-1 : ℂ) ^ (par D * par B) * Lam L C D * (Gam m C * Gam m B * Gam m D * Gam m A).trace := by
  have hd0 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hLam : ∀ C D : Lab m, Lam L C D = ((2 : ℂ) ^ m)⁻¹ *
      ∑ A' : Lab m, ∑ B' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B'),
        (-1 : ℂ) ^ (par D * par B') * chi L A' B' *
          (Gam m C * Gam m A' * Gam m D * Gam m B').trace := fun C D => (eq28 hm L hL C D).1
  simp only [hLam]
  have e1 : ∑ C : Lab m, ∑ D : Lab m, (-1 : ℂ) ^ (par D * par B) *
      (((2 : ℂ) ^ m)⁻¹ * ∑ A' : Lab m, ∑ B' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B'),
        (-1 : ℂ) ^ (par D * par B') * chi L A' B' *
          (Gam m C * Gam m A' * Gam m D * Gam m B').trace) *
      (Gam m C * Gam m B * Gam m D * Gam m A).trace =
      ((2 : ℂ) ^ m)⁻¹ * ∑ A' : Lab m, ∑ B' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B'),
        chi L A' B' * ∑ C : Lab m, ∑ D : Lab m, (-1 : ℂ) ^ (par D * par B) *
          (-1 : ℂ) ^ (par D * par B') * (Gam m C * Gam m A' * Gam m D * Gam m B').trace *
            (Gam m C * Gam m B * Gam m D * Gam m A).trace := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [rearr (fun A' : Lab m => Finset.univ.filter (fun B' : Lab m => par A' = par B'))]
    refine Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun B' _ =>
      Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
    ring
  rw [e1]
  simp only [S_eval]
  have hsum : ∑ A' : Lab m, ∑ B' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B'),
      chi L A' B' * (((2 : ℂ) ^ m) ^ 4 * (if A' = A ∧ B' = B then 1 else 0)) =
      ((2 : ℂ) ^ m) ^ 4 * chi L A B := by
    by_cases hAB : par A = par B
    · rw [Finset.sum_eq_single A]
      · rw [Finset.sum_eq_single B]
        · simp; ring
        · intro B' _ hB'; simp [hB']
        · intro hB; exfalso; apply hB; simp [hAB]
      · intro A' _ hA'
        apply Finset.sum_eq_zero
        intro B' _
        simp [hA']
      · intro h; exact absurd (Finset.mem_univ A) h
    · rw [chi_par_zero m L hL A B hAB, mul_zero]
      apply Finset.sum_eq_zero
      intro A' _
      apply Finset.sum_eq_zero
      intro B' hB'
      rw [Finset.mem_filter] at hB'
      by_cases h : A' = A ∧ B' = B
      · obtain ⟨rfl, rfl⟩ := h
        exact absurd hB'.2 hAB
      · simp [h]
  rw [hsum]
  field_simp
