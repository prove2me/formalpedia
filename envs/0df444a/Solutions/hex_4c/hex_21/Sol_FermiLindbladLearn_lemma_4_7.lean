-- Prove2me | solution 1 for FermiLindbladLearn.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:33:50.974593+00:00
-- url     : https://prove2.me/submissions/8f340a53-8428-4ac3-8565-dc84cfa809cb

import Mathlib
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


/-! ### Relabelling invariance of word traces -/

lemma split_first {α : Type*} [DecidableEq α] (a : α) (L : List α) (h : a ∈ L) :
    ∃ U V : List α, L = U ++ a :: V ∧ a ∉ U := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    by_cases hb : b = a
    · exact ⟨[], L, by simp [hb], by simp⟩
    · have : a ∈ L := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact absurd h1.symm hb
        · exact h1
      obtain ⟨U, V, hL, hU⟩ := ih this
      refine ⟨b :: U, V, by simp [hL], ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h' => hb h'.symm, hU⟩

lemma pg_cancel (n : ℕ) (a : Fin (2 * n)) (U V : List (Fin (2 * n))) (hU : a ∉ U) :
    pg n (a :: (U ++ a :: V)) = ((-1 : ℂ) ^ U.length) • pg n (U ++ V) := by
  rw [pg_cons, pg_append, pg_cons, pg_append, ← Matrix.mul_assoc (pg n U), pg_mul_gam_notin n a U hU,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, maj_sq, Matrix.one_mul]

lemma trace_relabel (n n' : ℕ) (f : Fin (2 * n) → Fin (2 * n')) (hf : Function.Injective f) :
    ∀ W : List (Fin (2 * n)),
      (pg n' (W.map f)).trace * (2 : ℂ) ^ n = (pg n W).trace * (2 : ℂ) ^ n' := by
  intro W
  induction h : W.length using Nat.strong_induction_on generalizing W with
  | _ k ih =>
    cases W with
    | nil =>
      simp only [List.map_nil, pg, List.prod_nil, Matrix.trace_one, card_fock]
      push_cast; ring
    | cons a W' =>
      by_cases ha : a ∈ W'
      · obtain ⟨U, V, rfl, hU⟩ := split_first a W' ha
        have hfU : f a ∉ U.map f := by
          intro hm
          obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hm
          exact hU (hf hfx ▸ hx)
        have e1 : (a :: (U ++ a :: V)).map f = f a :: (U.map f ++ f a :: V.map f) := by simp
        rw [e1, pg_cancel n' (f a) _ _ hfU, pg_cancel n a U V hU, Matrix.trace_smul,
          Matrix.trace_smul, List.length_map, smul_eq_mul, smul_eq_mul, ← List.map_append]
        have hlt : (U ++ V).length < k := by
          rw [← h]; simp
        rw [mul_assoc, ih _ hlt (U ++ V) rfl, mul_assoc]
      · have hfa : f a ∉ W'.map f := by
          intro hm
          obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hm
          exact ha (hf hfx ▸ hx)
        rw [List.map_cons, tr_pg_odd_count n' _ (f a), tr_pg_odd_count n _ a]
        · simp
        · rw [List.count_cons_self, List.count_eq_zero_of_not_mem ha]; exact odd_one
        · rw [List.count_cons_self, List.count_eq_zero_of_not_mem hfa]; exact odd_one


/-! ### The abstract `|R|`-mode algebra -/

lemma liftLab_val (m : ℕ) (R : Finset (Fin m)) (b : Fin (2 * R.card)) :
    (liftLab R b).val = 2 * (R.orderEmbOfFin rfl ⟨b.val / 2, by have := b.isLt; omega⟩).val +
      b.val % 2 := rfl

lemma liftLab_strictMono (m : ℕ) (R : Finset (Fin m)) : StrictMono (liftLab R) := by
  intro b b' hbb'
  rw [Fin.lt_def, liftLab_val, liftLab_val]
  have hlt : b.val < b'.val := hbb'
  by_cases hq : b.val / 2 < b'.val / 2
  · have h1 : (R.orderEmbOfFin rfl ⟨b.val / 2, by have := b.isLt; omega⟩) <
        (R.orderEmbOfFin rfl ⟨b'.val / 2, by have := b'.isLt; omega⟩) :=
      (R.orderEmbOfFin rfl).strictMono (by simp only [Fin.mk_lt_mk]; exact hq)
    rw [Fin.lt_def] at h1
    omega
  · have hq' : b.val / 2 = b'.val / 2 := by omega
    have h1 : (⟨b.val / 2, by have := b.isLt; omega⟩ : Fin R.card) =
        ⟨b'.val / 2, by have := b'.isLt; omega⟩ := Fin.ext hq'
    rw [h1]
    omega

lemma liftLab_inj (m : ℕ) (R : Finset (Fin m)) : Function.Injective (liftLab R) :=
  (liftLab_strictMono m R).injective

lemma modeOf_liftLab (m : ℕ) (R : Finset (Fin m)) (b : Fin (2 * R.card)) :
    modeOf (liftLab R b) ∈ R := by
  have h : modeOf (liftLab R b) = R.orderEmbOfFin rfl ⟨b.val / 2, by have := b.isLt; omega⟩ := by
    apply Fin.ext
    simp only [modeOf, liftLab_val]
    omega
  rw [h]
  exact Finset.orderEmbOfFin_mem R rfl _

lemma liftLab_surj (m : ℕ) (R : Finset (Fin m)) (x : Fin (2 * m)) (hx : modeOf x ∈ R) :
    ∃ b, liftLab R b = x := by
  have hr : modeOf x ∈ Set.range (R.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := hr
  refine ⟨⟨2 * i.val + x.val % 2, by have := i.isLt; omega⟩, ?_⟩
  apply Fin.ext
  rw [liftLab_val]
  have h1 : (⟨(2 * i.val + x.val % 2) / 2, by have := i.isLt; omega⟩ : Fin R.card) = i :=
    Fin.ext (by simp only; omega)
  simp only [h1, hi, modeOf]
  omega

lemma mem_relabel (m : ℕ) (R : Finset (Fin m)) (X : Lab m) (b : Fin (2 * R.card)) :
    b ∈ relabel R X ↔ liftLab R b ∈ X := by
  simp [relabel]

lemma LA_relabel (m : ℕ) (R : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset R) :
    LA m X = (LA R.card (relabel R X)).map (liftLab R) := by
  have hs1 : (LA m X).Pairwise (· < ·) :=
    ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))).filter _
  have hs2 : ((LA R.card (relabel R X)).map (liftLab R)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    have h0 : (LA R.card (relabel R X)).Pairwise (· < ·) :=
      ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))).filter _
    exact h0.imp fun hab => liftLab_strictMono m R hab
  refine hs1.eq_of_mem_iff hs2 ?_
  intro x
  rw [mem_LA, List.mem_map]
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := liftLab_surj m R x (mode_mem_of_sub m R X hX x hx)
    exact ⟨b, (mem_LA _ _ b).mpr ((mem_relabel m R X b).mpr (hb ▸ hx)), hb⟩
  · rintro ⟨b, hb, rfl⟩
    exact (mem_relabel m R X b).mp ((mem_LA _ _ b).mp hb)

lemma card_relabel (m : ℕ) (R : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset R) :
    (relabel R X).card = X.card := by
  rw [← length_LA, ← length_LA, LA_relabel m R X hX, List.length_map]

lemma Gam_lift (m : ℕ) (R : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset R) :
    Gam m X = (Complex.I ^ (X.card * (X.card - 1) / 2)) •
      pg m ((LA R.card (relabel R X)).map (liftLab R)) := by
  rw [Gam_eq, LA_relabel m R X hX]

lemma GamR_eq (m : ℕ) (R : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset R) :
    GamR R X = (Complex.I ^ (X.card * (X.card - 1) / 2)) • pg R.card (LA R.card (relabel R X)) := by
  rw [GamR, Gam_eq, card_relabel m R X hX]

lemma trace4_restrict (m : ℕ) (R : Finset (Fin m)) (X1 X2 X3 X4 : Lab m) (h1 : X1 ⊆ Mset R)
    (h2 : X2 ⊆ Mset R) (h3 : X3 ⊆ Mset R) (h4 : X4 ⊆ Mset R) :
    (Gam m X1 * Gam m X2 * Gam m X3 * Gam m X4).trace * (2 : ℂ) ^ R.card =
      (GamR R X1 * GamR R X2 * GamR R X3 * GamR R X4).trace * (2 : ℂ) ^ m := by
  rw [Gam_lift m R X1 h1, Gam_lift m R X2 h2, Gam_lift m R X3 h3, Gam_lift m R X4 h4,
    GamR_eq m R X1 h1, GamR_eq m R X2 h2, GamR_eq m R X3 h3, GamR_eq m R X4 h4, smul4, smul4,
    Matrix.trace_smul, Matrix.trace_smul, ← pg_append, ← pg_append, ← pg_append, ← pg_append,
    ← pg_append, ← pg_append, ← List.map_append, ← List.map_append, ← List.map_append,
    smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc,
    trace_relabel R.card m (liftLab R) (liftLab_inj m R)]
  ring


/-! ### Merging monomials: `Γ_{A ⊔ E} = ω(A, E) Γ_A Γ_E` -/

lemma LA_pairwise (m : ℕ) (X : Lab m) : (LA m X).Pairwise (· < ·) :=
  ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))).filter _

lemma LA_insert_split (m : ℕ) (X : Lab m) (e0 : Fin (2 * m)) (he : e0 ∉ X) :
    LA m (insert e0 X) = LA m (X.filter (· < e0)) ++ e0 :: LA m (X.filter (e0 < ·)) := by
  refine (LA_pairwise m _).eq_of_mem_iff ?_ ?_
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨LA_pairwise m _, ⟨fun b hb => ?_, LA_pairwise m _⟩, fun a ha b hb => ?_⟩
    · rw [mem_LA, Finset.mem_filter] at hb; exact hb.2
    · rw [mem_LA, Finset.mem_filter] at ha
      rcases List.mem_cons.mp hb with h | h
      · rw [h]; exact ha.2
      · rw [mem_LA, Finset.mem_filter] at h; exact ha.2.trans h.2
  · intro x
    simp only [mem_LA, List.mem_append, List.mem_cons, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · rcases lt_trichotomy x e0 with h | h | h
        · exact Or.inl ⟨hx, h⟩
        · exact absurd (h ▸ hx) he
        · exact Or.inr (Or.inr ⟨hx, h⟩)
    · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
      · exact Or.inr hx
      · exact Or.inl rfl
      · exact Or.inr hx

lemma LA_split (m : ℕ) (X : Lab m) (e0 : Fin (2 * m)) (he : e0 ∉ X) :
    LA m X = LA m (X.filter (· < e0)) ++ LA m (X.filter (e0 < ·)) := by
  refine (LA_pairwise m _).eq_of_mem_iff ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨LA_pairwise m _, LA_pairwise m _, fun a ha b hb => ?_⟩
    rw [mem_LA, Finset.mem_filter] at ha hb
    exact ha.2.trans hb.2
  · intro x
    simp only [mem_LA, List.mem_append, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x e0 with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact absurd (h ▸ hx) he
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

lemma pg_insert (m : ℕ) (X : Lab m) (e0 : Fin (2 * m)) (he : e0 ∉ X) :
    pg m (LA m (insert e0 X)) =
      ((-1 : ℂ) ^ (X.filter (e0 < ·)).card) • (pg m (LA m X) * majorana m e0) := by
  have hnot : e0 ∉ LA m (X.filter (e0 < ·)) := by
    rw [mem_LA, Finset.mem_filter]; exact fun h => lt_irrefl _ h.2
  rw [LA_insert_split m X e0 he, LA_split m X e0 he, pg_append, pg_cons, pg_append,
    Matrix.mul_assoc]
  have h2 := pg_mul_gam_notin m e0 _ hnot
  rw [length_LA] at h2
  have h3 : majorana m e0 * pg m (LA m (X.filter (e0 < ·))) =
      ((-1 : ℂ) ^ (X.filter (e0 < ·)).card) • (pg m (LA m (X.filter (e0 < ·))) * majorana m e0) := by
    rw [h2, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [h3, Matrix.mul_smul]

lemma nuCount_insert (m : ℕ) (A E : Lab m) (e0 : Fin (2 * m)) (he : e0 ∉ E) :
    nuCount A (insert e0 E) = nuCount A E + (A.filter (e0 < ·)).card := by
  unfold nuCount
  rw [Finset.insert_eq, Finset.product_union, Finset.filter_union,
    Finset.card_union_of_disjoint, add_comm]
  · congr 1
    rw [Finset.product_singleton, Finset.filter_map, Finset.card_map]
    rfl
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
    exact he (hp1.1.2 ▸ hp2.1.2)

lemma pg_merge (m : ℕ) (A E : Lab m) (hAE : Disjoint A E) :
    pg m (LA m (A ∪ E)) = ((-1 : ℂ) ^ nuCount A E) • (pg m (LA m A) * pg m (LA m E)) := by
  induction E using Finset.induction_on_max with
  | empty =>
    have : LA m ∅ = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [length_LA]; simp
    simp [this, pg, nuCount]
  | insert e0 E hmax ih =>
    have he0E : e0 ∉ E := fun h => lt_irrefl _ (hmax e0 h)
    have he0A : e0 ∉ A := fun h => Finset.disjoint_left.mp hAE h (Finset.mem_insert_self _ _)
    have hAE' : Disjoint A E := Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hAE
    have hu : e0 ∉ A ∪ E := by simp [he0A, he0E]
    rw [Finset.union_insert, pg_insert m _ e0 hu, ih hAE', pg_insert m E e0 he0E,
      nuCount_insert m A E e0 he0E]
    have hf1 : (A ∪ E).filter (e0 < ·) = A.filter (e0 < ·) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, h⟩
        · exact ⟨hx, h⟩
        · exact absurd (hmax x hx) (not_lt.mpr h.le)
      · rintro ⟨hx, h⟩; exact ⟨Or.inl hx, h⟩
    have hf2 : E.filter (e0 < ·) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx h
      exact absurd (hmax x hx) (not_lt.mpr h.le)
    rw [hf1, hf2, Finset.card_empty, pow_zero, one_smul, Matrix.smul_mul, smul_smul, pow_add,
      mul_comm ((-1 : ℂ) ^ (A.filter (e0 < ·)).card)]
    simp only [Matrix.mul_assoc]

lemma choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_one_right, ih, Nat.choose_succ_succ',
      Nat.choose_one_right]
    ring

lemma Gam_union (m : ℕ) (A E : Lab m) (hAE : Disjoint A E) :
    Gam m (A ∪ E) = omegaSgn A E • (Gam m A * Gam m E) := by
  rw [Gam_eq, Gam_eq m A, Gam_eq m E, pg_merge m A E hAE, Finset.card_union_of_disjoint hAE,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, omegaSgn]
  congr 1
  rw [← Nat.choose_two_right, ← Nat.choose_two_right, ← Nat.choose_two_right, choose_two_add,
    pow_add, pow_add]
  ring


/-! ### Splitting off the outside part -/

lemma disj_in_out (m : ℕ) (R : Finset (Fin m)) (X Y : Lab m) (hX : X ⊆ Mset R) (hY : Y ⊆ Mset Rᶜ) :
    Disjoint X Y := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h1 := mode_mem_of_sub m R X hX x hx
  have h2 := mode_mem_of_sub m Rᶜ Y hY x hy
  rw [Finset.mem_compl] at h2
  exact h2 h1

lemma trace_split (m : ℕ) (R : Finset (Fin m)) (C A1 D B1 E1 E2 : Lab m) (hC : C ⊆ Mset R)
    (hA1 : A1 ⊆ Mset R) (hD : D ⊆ Mset R) (hB1 : B1 ⊆ Mset R) (hE1 : E1 ⊆ Mset Rᶜ)
    (hE2 : E2 ⊆ Mset Rᶜ) :
    (Gam m C * Gam m (A1 ∪ E1) * Gam m D * Gam m (B1 ∪ E2)).trace =
      if E1 = E2 then omegaSgn A1 E1 * omegaSgn B1 E1 * (-1 : ℂ) ^ (E1.card * (D.card + B1.card)) *
        (Gam m C * Gam m A1 * Gam m D * Gam m B1).trace else 0 := by
  rw [Gam_union m A1 E1 (disj_in_out m R A1 E1 hA1 hE1),
    Gam_union m B1 E2 (disj_in_out m R B1 E2 hB1 hE2)]
  split_ifs with hE
  · subst hE
    have hED : Disjoint E1 D := (disj_in_out m R D E1 hD hE1).symm
    have hEB : Disjoint E1 B1 := (disj_in_out m R B1 E1 hB1 hE1).symm
    have e1 : Gam m C * (omegaSgn A1 E1 • (Gam m A1 * Gam m E1)) * Gam m D *
        (omegaSgn B1 E1 • (Gam m B1 * Gam m E1)) =
        (omegaSgn A1 E1 * omegaSgn B1 E1) •
          (Gam m C * Gam m A1 * ((Gam m E1 * Gam m D) * Gam m B1) * Gam m E1) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      congr 1; ring
    rw [e1, Gam_comm_disjoint m E1 D hED, Matrix.smul_mul, Matrix.mul_assoc (Gam m D) (Gam m E1),
      Gam_comm_disjoint m E1 B1 hEB]
    have e2 : Gam m C * Gam m A1 * ((-1 : ℂ) ^ (E1.card * D.card) •
        (Gam m D * ((-1 : ℂ) ^ (E1.card * B1.card) • (Gam m B1 * Gam m E1)))) * Gam m E1 =
        ((-1 : ℂ) ^ (E1.card * D.card) * (-1 : ℂ) ^ (E1.card * B1.card)) •
          (Gam m C * Gam m A1 * Gam m D * Gam m B1 * (Gam m E1 * Gam m E1)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [e2, Gam_sq, Matrix.mul_one, smul_smul, Matrix.trace_smul, smul_eq_mul, mul_add, pow_add]
    try ring
  · obtain ⟨x, hx⟩ := symm_witness m E1 E2 hE
    have hxR : modeOf x ∉ R := by
      rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := mode_mem_of_sub m Rᶜ E1 hE1 x h1; rwa [Finset.mem_compl] at this
      · have := mode_mem_of_sub m Rᶜ E2 hE2 x h2; rwa [Finset.mem_compl] at this
    have hn : ∀ X : Lab m, X ⊆ Mset R → x ∉ X := fun X hX hxX =>
      hxR (mode_mem_of_sub m R X hX x hxX)
    have e1 : Gam m C * (omegaSgn A1 E1 • (Gam m A1 * Gam m E1)) * Gam m D *
        (omegaSgn B1 E2 • (Gam m B1 * Gam m E2)) =
        (omegaSgn A1 E1 * omegaSgn B1 E2) •
          (Gam m C * Gam m A1 * Gam m E1 * Gam m D * Gam m B1 * Gam m E2) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      congr 1; ring
    rw [e1, Matrix.trace_smul, Gam_eq m C, Gam_eq m A1, Gam_eq m E1, Gam_eq m D, Gam_eq m B1,
      Gam_eq m E2, tr6_zero m _ _ _ _ _ _ _ _ _ _ _ _ x, smul_zero]
    simp only [count_LA, if_neg (hn C hC), if_neg (hn A1 hA1), if_neg (hn D hD),
      if_neg (hn B1 hB1), zero_add, add_zero]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, odd_one]


/-! ### Reindexing subsets of `ℳ(R)` by the abstract labels -/

/-- The image of an abstract label set in the `m`-mode labels. -/
def liftSet (m : ℕ) (R : Finset (Fin m)) (c : Lab R.card) : Lab m :=
  c.map ⟨liftLab R, liftLab_inj m R⟩

lemma liftSet_sub (m : ℕ) (R : Finset (Fin m)) (c : Lab R.card) : liftSet m R c ⊆ Mset R := by
  intro x hx
  simp only [liftSet, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
  obtain ⟨b, _, rfl⟩ := hx
  simp [Mset, modeOf_liftLab]

lemma relabel_liftSet (m : ℕ) (R : Finset (Fin m)) (c : Lab R.card) :
    relabel R (liftSet m R c) = c := by
  ext b
  rw [mem_relabel]
  simp only [liftSet, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨b', hb', h⟩; rw [← liftLab_inj m R h]; exact hb'
  · intro hb; exact ⟨b, hb, rfl⟩

lemma liftSet_relabel (m : ℕ) (R : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset R) :
    liftSet m R (relabel R X) = X := by
  ext x
  simp only [liftSet, Finset.mem_map, Function.Embedding.coeFn_mk, mem_relabel]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact hb
  · intro hx
    obtain ⟨b, hb⟩ := liftLab_surj m R x (mode_mem_of_sub m R X hX x hx)
    exact ⟨b, hb ▸ hx, hb⟩

lemma par_liftSet (m : ℕ) (R : Finset (Fin m)) (c : Lab R.card) : par (liftSet m R c) = par c := by
  simp [par, liftSet]

lemma par_relabel (m : ℕ) (R : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset R) :
    par (relabel R X) = par X := by
  simp [par, card_relabel m R X hX]

lemma sum_powerset_lift (m : ℕ) (R : Finset (Fin m)) (F : Lab m → ℂ) :
    ∑ C ∈ (Mset R).powerset, F C = ∑ c : Lab R.card, F (liftSet m R c) := by
  refine Finset.sum_nbij' (fun C => relabel R C) (fun c => liftSet m R c) ?_ ?_ ?_ ?_ ?_
  · intro C _; exact Finset.mem_univ _
  · intro c _; exact Finset.mem_powerset.mpr (liftSet_sub m R c)
  · intro C hC; exact liftSet_relabel m R C (Finset.mem_powerset.mp hC)
  · intro c _; exact relabel_liftSet m R c
  · intro C hC; rw [liftSet_relabel m R C (Finset.mem_powerset.mp hC)]

lemma GamR_liftSet (m : ℕ) (R : Finset (Fin m)) (c : Lab R.card) :
    GamR R (liftSet m R c) = Gam R.card c := by
  rw [GamR, relabel_liftSet]

lemma SR_eval (m : ℕ) (R : Finset (Fin m)) (A B A1 B1 : Lab m) (hA : A ⊆ Mset R) (hB : B ⊆ Mset R)
    (hA1 : A1 ⊆ Mset R) (hB1 : B1 ⊆ Mset R) :
    ∑ C ∈ (Mset R).powerset, ∑ D ∈ (Mset R).powerset,
      (-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B1) *
        (Gam m C * Gam m A1 * Gam m D * Gam m B1).trace * trR R C B D A =
      (2 : ℂ) ^ m * ((2 : ℂ) ^ R.card) ^ 3 * (if A1 = A ∧ B1 = B then 1 else 0) := by
  have hdR : ((2 : ℂ) ^ R.card) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [sum_powerset_lift]
  simp only [sum_powerset_lift]
  have e1 : ∀ c d : Lab R.card,
      (-1 : ℂ) ^ (par (liftSet m R d) * par B) * (-1 : ℂ) ^ (par (liftSet m R d) * par B1) *
        (Gam m (liftSet m R c) * Gam m A1 * Gam m (liftSet m R d) * Gam m B1).trace *
          trR R (liftSet m R c) B (liftSet m R d) A =
      ((2 : ℂ) ^ m / (2 : ℂ) ^ R.card) *
        ((-1 : ℂ) ^ (par d * par (relabel R B)) * (-1 : ℂ) ^ (par d * par (relabel R B1)) *
          (Gam R.card c * Gam R.card (relabel R A1) * Gam R.card d * Gam R.card (relabel R B1)).trace *
            (Gam R.card c * Gam R.card (relabel R B) * Gam R.card d * Gam R.card (relabel R A)).trace) := by
    intro c d
    have ht := trace4_restrict m R (liftSet m R c) A1 (liftSet m R d) B1 (liftSet_sub m R c) hA1
      (liftSet_sub m R d) hB1
    rw [GamR_liftSet, GamR_liftSet] at ht
    have ht' : (Gam m (liftSet m R c) * Gam m A1 * Gam m (liftSet m R d) * Gam m B1).trace =
        ((2 : ℂ) ^ m / (2 : ℂ) ^ R.card) *
          (Gam R.card c * GamR R A1 * Gam R.card d * GamR R B1).trace := by
      field_simp
      linear_combination ht
    rw [ht', trR, GamR_liftSet, GamR_liftSet, par_liftSet, par_relabel m R B hB,
      par_relabel m R B1 hB1]
    simp only [GamR]
    try ring
  simp only [e1]
  rw [show (∑ c : Lab R.card, ∑ d : Lab R.card, ((2 : ℂ) ^ m / (2 : ℂ) ^ R.card) *
      ((-1 : ℂ) ^ (par d * par (relabel R B)) * (-1 : ℂ) ^ (par d * par (relabel R B1)) *
        (Gam R.card c * Gam R.card (relabel R A1) * Gam R.card d * Gam R.card (relabel R B1)).trace *
          (Gam R.card c * Gam R.card (relabel R B) * Gam R.card d * Gam R.card (relabel R A)).trace)) =
      ((2 : ℂ) ^ m / (2 : ℂ) ^ R.card) * ∑ c : Lab R.card, ∑ d : Lab R.card,
      ((-1 : ℂ) ^ (par d * par (relabel R B)) * (-1 : ℂ) ^ (par d * par (relabel R B1)) *
        (Gam R.card c * Gam R.card (relabel R A1) * Gam R.card d * Gam R.card (relabel R B1)).trace *
          (Gam R.card c * Gam R.card (relabel R B) * Gam R.card d * Gam R.card (relabel R A)).trace) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]]
  rw [S_eval]
  have hiff : (relabel R A1 = relabel R A ∧ relabel R B1 = relabel R B) ↔ (A1 = A ∧ B1 = B) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [← liftSet_relabel m R A1 hA1, h1, liftSet_relabel m R A hA]
      · rw [← liftSet_relabel m R B1 hB1, h2, liftSet_relabel m R B hB]
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  by_cases h : A1 = A ∧ B1 = B
  · rw [if_pos (hiff.mpr h), if_pos h]
    field_simp
    try ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    ring


/-! ### Inside and outside parts of a label set -/

def inR (m : ℕ) (R : Finset (Fin m)) (X : Lab m) : Lab m := X.filter (fun x => modeOf x ∈ R)
def outR (m : ℕ) (R : Finset (Fin m)) (X : Lab m) : Lab m := X.filter (fun x => modeOf x ∉ R)

lemma inR_sub (m : ℕ) (R : Finset (Fin m)) (X : Lab m) : inR m R X ⊆ Mset R := by
  intro x hx; simp only [inR, Finset.mem_filter] at hx; simp [Mset, hx.2]

lemma outR_sub (m : ℕ) (R : Finset (Fin m)) (X : Lab m) : outR m R X ⊆ Mset Rᶜ := by
  intro x hx; simp only [outR, Finset.mem_filter] at hx; simp [Mset, hx.2]

lemma inR_union_outR (m : ℕ) (R : Finset (Fin m)) (X : Lab m) : inR m R X ∪ outR m R X = X := by
  ext x; simp only [inR, outR, Finset.mem_union, Finset.mem_filter]; tauto

lemma inR_union (m : ℕ) (R : Finset (Fin m)) (A E : Lab m) (hA : A ⊆ Mset R) (hE : E ⊆ Mset Rᶜ) :
    inR m R (A ∪ E) = A := by
  ext x
  simp only [inR, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, h⟩
    · exact hx
    · have := mode_mem_of_sub m Rᶜ E hE x hx; rw [Finset.mem_compl] at this; exact absurd h this
  · intro hx; exact ⟨Or.inl hx, mode_mem_of_sub m R A hA x hx⟩

lemma outR_union (m : ℕ) (R : Finset (Fin m)) (A E : Lab m) (hA : A ⊆ Mset R) (hE : E ⊆ Mset Rᶜ) :
    outR m R (A ∪ E) = E := by
  ext x
  simp only [outR, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, h⟩
    · exact absurd (mode_mem_of_sub m R A hA x hx) h
    · exact hx
  · intro hx
    have := mode_mem_of_sub m Rᶜ E hE x hx; rw [Finset.mem_compl] at this
    exact ⟨Or.inr hx, this⟩

lemma neg_one_pow_par_mul (m : ℕ) (X : Lab m) (y : ℕ) :
    (-1 : ℂ) ^ (par X * y) = (-1 : ℂ) ^ (X.card * y) := by
  rw [pow_mul, pow_mul, ← neg_one_pow_card_par]

lemma T_eval (m : ℕ) (R : Finset (Fin m)) (A B A' B' : Lab m) (hA : A ⊆ Mset R) (hB : B ⊆ Mset R) :
    ∑ C ∈ (Mset R).powerset, ∑ D ∈ (Mset R).powerset,
      (-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B') *
        (Gam m C * Gam m A' * Gam m D * Gam m B').trace * trR R C B D A =
      if inR m R A' = A ∧ inR m R B' = B ∧ outR m R A' = outR m R B' then
        (2 : ℂ) ^ m * ((2 : ℂ) ^ R.card) ^ 3 * sR A B (outR m R A') else 0 := by
  set A1 := inR m R A'
  set B1 := inR m R B'
  set E1 := outR m R A'
  set E2 := outR m R B'
  have hA' : A' = A1 ∪ E1 := (inR_union_outR m R A').symm
  have hB' : B' = B1 ∪ E2 := (inR_union_outR m R B').symm
  have hcard : B'.card = B1.card + E2.card := by
    rw [hB', Finset.card_union_of_disjoint (disj_in_out m R B1 E2 (inR_sub m R B') (outR_sub m R B'))]
  have step : ∀ C ∈ (Mset R).powerset, ∀ D ∈ (Mset R).powerset,
      (-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B') *
        (Gam m C * Gam m A' * Gam m D * Gam m B').trace * trR R C B D A =
      if E1 = E2 then omegaSgn A1 E1 * omegaSgn B1 E1 * (-1 : ℂ) ^ (E1.card * B1.card) *
        ((-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B1) *
          (Gam m C * Gam m A1 * Gam m D * Gam m B1).trace * trR R C B D A) else 0 := by
    intro C hC D hD
    rw [Finset.mem_powerset] at hC hD
    rw [hA', hB', trace_split m R C A1 D B1 E1 E2 hC (inR_sub m R A') hD (inR_sub m R B')
      (outR_sub m R A') (outR_sub m R B')]
    split_ifs with hE
    · rw [← hB', neg_one_pow_par_mul m D (par B'), neg_one_pow_par_mul m D (par B1),
        mul_comm D.card (par B'), mul_comm D.card (par B1), neg_one_pow_par_mul m B' D.card,
        neg_one_pow_par_mul m B1 D.card, hcard, ← hE, mul_add, pow_add, add_mul, pow_add]
      have h2 : ∀ x : ℕ, (-1 : ℂ) ^ x * (-1 : ℂ) ^ x = 1 := fun x => by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have h3 := h2 (E1.card * D.card)
      rw [mul_comm E1.card D.card] at h3 ⊢
      linear_combination (omegaSgn A1 E1 * omegaSgn B1 E1 * (-1 : ℂ) ^ (par D * par B) *
        (-1 : ℂ) ^ (B1.card * D.card) * (-1 : ℂ) ^ (E1.card * B1.card) *
        (Gam m C * Gam m A1 * Gam m D * Gam m B1).trace * trR R C B D A) * h3
    · simp
  rw [Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun D hD => step C hC D hD]
  by_cases hE : E1 = E2
  · simp only [if_pos hE]
    rw [show (∑ C ∈ (Mset R).powerset, ∑ D ∈ (Mset R).powerset,
        omegaSgn A1 E1 * omegaSgn B1 E1 * (-1 : ℂ) ^ (E1.card * B1.card) *
          ((-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B1) *
            (Gam m C * Gam m A1 * Gam m D * Gam m B1).trace * trR R C B D A)) =
        omegaSgn A1 E1 * omegaSgn B1 E1 * (-1 : ℂ) ^ (E1.card * B1.card) *
          ∑ C ∈ (Mset R).powerset, ∑ D ∈ (Mset R).powerset,
            ((-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B1) *
              (Gam m C * Gam m A1 * Gam m D * Gam m B1).trace * trR R C B D A) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun C _ => by rw [Finset.mul_sum]]
    rw [SR_eval m R A B A1 B1 hA hB (inR_sub m R A') (inR_sub m R B')]
    by_cases h : A1 = A ∧ B1 = B
    · obtain ⟨h1, h2⟩ := h
      rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2, hE⟩, sR, h1, h2, mul_comm E1.card B.card,
        ← neg_one_pow_par_mul m B E1.card, mul_comm (par B) E1.card, neg_one_pow_par_mul m E1 (par B)]
      ring
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
      ring
  · simp only [if_neg hE, Finset.sum_const_zero]
    rw [if_neg (fun h' => hE h'.2.2)]


lemma rearrF {α β : Type*} [Fintype β] (S : Finset α) (s : β → Finset β) (f : α → α → β → β → ℂ) :
    ∑ C ∈ S, ∑ D ∈ S, ∑ A' : β, ∑ B' ∈ s A', f C D A' B' =
      ∑ A' : β, ∑ B' ∈ s A', ∑ C ∈ S, ∑ D ∈ S, f C D A' B' := by
  calc ∑ C ∈ S, ∑ D ∈ S, ∑ A' : β, ∑ B' ∈ s A', f C D A' B'
      = ∑ C ∈ S, ∑ A' : β, ∑ D ∈ S, ∑ B' ∈ s A', f C D A' B' :=
        Finset.sum_congr rfl fun C _ => Finset.sum_comm
    _ = ∑ C ∈ S, ∑ A' : β, ∑ B' ∈ s A', ∑ D ∈ S, f C D A' B' :=
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun A' _ => Finset.sum_comm
    _ = ∑ A' : β, ∑ C ∈ S, ∑ B' ∈ s A', ∑ D ∈ S, f C D A' B' := Finset.sum_comm
    _ = ∑ A' : β, ∑ B' ∈ s A', ∑ C ∈ S, ∑ D ∈ S, f C D A' B' :=
        Finset.sum_congr rfl fun A' _ => Finset.sum_comm

lemma reindexE (m : ℕ) (R : Finset (Fin m)) (A B : Lab m) (hA : A ⊆ Mset R) (hB : B ⊆ Mset R)
    (hAB : par A = par B) (g : Lab m → Lab m → ℂ) :
    ∑ A' : Lab m, ∑ B' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B'),
      (if inR m R A' = A ∧ inR m R B' = B ∧ outR m R A' = outR m R B' then g A' B' else 0) =
      ∑ E ∈ (Mset Rᶜ).powerset, g (A ∪ E) (B ∪ E) := by
  have inner : ∀ A' : Lab m, ∑ B' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B'),
      (if inR m R A' = A ∧ inR m R B' = B ∧ outR m R A' = outR m R B' then g A' B' else 0) =
      if inR m R A' = A then g A' (B ∪ outR m R A') else 0 := by
    intro A'
    by_cases hin : inR m R A' = A
    · rw [if_pos hin]
      have hmem : B ∪ outR m R A' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B') := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : A'.card = A.card + (outR m R A').card := by
          conv_lhs => rw [← inR_union_outR m R A']
          rw [Finset.card_union_of_disjoint (disj_in_out m R _ _ (inR_sub m R A') (outR_sub m R A')),
            hin]
        have h2 : (B ∪ outR m R A').card = B.card + (outR m R A').card :=
          Finset.card_union_of_disjoint (disj_in_out m R _ _ hB (outR_sub m R A'))
        unfold par at hAB ⊢
        rw [h1, h2]
        omega
      rw [Finset.sum_eq_single (B ∪ outR m R A')]
      · rw [if_pos ⟨hin, inR_union m R B _ hB (outR_sub m R A'),
          (outR_union m R B _ hB (outR_sub m R A')).symm⟩]
      · intro B' _ hne
        rw [if_neg]
        rintro ⟨_, h2, h3⟩
        apply hne
        rw [← inR_union_outR m R B', h2, h3]
      · intro h; exact absurd hmem h
    · rw [if_neg hin]
      apply Finset.sum_eq_zero
      intro B' _
      rw [if_neg (fun h => hin h.1)]
  simp only [inner]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun A' => outR m R A') (fun E => A ∪ E) ?_ ?_ ?_ ?_ ?_
  · intro A' _; exact Finset.mem_powerset.mpr (outR_sub m R A')
  · intro E hE
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, inR_union m R A E hA (Finset.mem_powerset.mp hE)⟩
  · intro A' hA'
    rw [Finset.mem_filter] at hA'
    show A ∪ outR m R A' = A'
    rw [← hA'.2, inR_union_outR]
  · intro E hE
    exact outR_union m R A E hA (Finset.mem_powerset.mp hE)
  · intro A' hA'
    rw [Finset.mem_filter] at hA'
    show g A' (B ∪ outR m R A') = g (A ∪ outR m R A') (B ∪ outR m R A')
    have hA'eq : A' = A ∪ outR m R A' := by rw [← hA'.2, inR_union_outR]
    exact congrArg (fun X => g X (B ∪ outR m R A')) hA'eq



lemma thm45 {m : ℕ} (hm : 1 ≤ m) (L : SOp m) (hL : IsParityCov L) (R : Finset (Fin m)) :
    (∀ A B : Lab m, A ⊆ Mset R → B ⊆ Mset R → par A = par B →
      chiR (Lam L) R A B = ∑ E ∈ (Mset Rᶜ).powerset, sR A B E * chi L (A ∪ E) (B ∪ E)) ∧
    ∀ k : ℕ, InLk k L → ∀ A B : Lab m, A ⊆ Mset R → B ⊆ Mset R → par A = par B →
      ∀ E ⊆ Mset Rᶜ, k < (suppF2 A B ∪ suppF E).card →
        sR A B E * chi L (A ∪ E) (B ∪ E) = 0 := by
  constructor
  · intro A B hA hB hAB
    unfold chiR
    have hLam : ∀ C D : Lab m, Lam L C D = ((2 : ℂ) ^ m)⁻¹ *
        ∑ A' : Lab m, ∑ B' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B'),
          (-1 : ℂ) ^ (par D * par B') * chi L A' B' *
            (Gam m C * Gam m A' * Gam m D * Gam m B').trace := fun C D => (eq28 hm L hL C D).1
    simp only [hLam]
    have e1 : ∑ C ∈ (Mset R).powerset, ∑ D ∈ (Mset R).powerset, (-1 : ℂ) ^ (par D * par B) *
        (((2 : ℂ) ^ m)⁻¹ * ∑ A' : Lab m, ∑ B' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B'),
          (-1 : ℂ) ^ (par D * par B') * chi L A' B' *
            (Gam m C * Gam m A' * Gam m D * Gam m B').trace) * trR R C B D A =
        ((2 : ℂ) ^ m)⁻¹ * ∑ A' : Lab m, ∑ B' ∈ Finset.univ.filter (fun B' : Lab m => par A' = par B'),
          chi L A' B' * ∑ C ∈ (Mset R).powerset, ∑ D ∈ (Mset R).powerset,
            (-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B') *
              (Gam m C * Gam m A' * Gam m D * Gam m B').trace * trR R C B D A := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [rearrF]
      refine Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun B' _ =>
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
      ring
    rw [e1]
    simp only [T_eval m R A B _ _ hA hB]
    have e2 : ∀ A' B' : Lab m, chi L A' B' *
        (if inR m R A' = A ∧ inR m R B' = B ∧ outR m R A' = outR m R B' then
          (2 : ℂ) ^ m * ((2 : ℂ) ^ R.card) ^ 3 * sR A B (outR m R A') else 0) =
        (2 : ℂ) ^ m * ((2 : ℂ) ^ R.card) ^ 3 *
          (if inR m R A' = A ∧ inR m R B' = B ∧ outR m R A' = outR m R B' then
            sR A B (outR m R A') * chi L A' B' else 0) := by
      intro A' B'; split_ifs <;> ring
    simp only [e2, ← Finset.mul_sum]
    rw [reindexE m R A B hA hB hAB (fun A' B' => sR A B (outR m R A') * chi L A' B')]
    have e3 : ∑ E ∈ (Mset Rᶜ).powerset, sR A B (outR m R (A ∪ E)) * chi L (A ∪ E) (B ∪ E) =
        ∑ E ∈ (Mset Rᶜ).powerset, sR A B E * chi L (A ∪ E) (B ∪ E) := by
      refine Finset.sum_congr rfl fun E hE => ?_
      rw [outR_union m R A E hA (Finset.mem_powerset.mp hE)]
    rw [e3]
    have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hdR : ((2 : ℂ) ^ R.card) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  · intro k hk A B hA hB hAB E hE hcard
    obtain ⟨D, hDw, rfl⟩ := hk
    unfold gen
    rw [chi_sum, Finset.sum_eq_zero, mul_zero]
    intro e _
    by_contra hne
    have hne' : D.term e ≠ 0 := fun h0 => hne (by rw [h0, chi_zero])
    have hek : e.card ≤ k := by
      by_contra h
      push Not at h
      exact hne' (hDw.1 e h)
    obtain ⟨h1, h2⟩ := chi_term_supp m e (D e) (A ∪ E) (B ∪ E) hne
    have hsub : suppF2 A B ∪ suppF E ⊆ e := by
      intro j hj
      simp only [suppF2, suppF, Finset.mem_union, Finset.mem_image] at hj
      rcases hj with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · exact mode_mem_of_sub m e _ h1 x (Finset.mem_union_left _ hx)
      · exact mode_mem_of_sub m e _ h2 x (Finset.mem_union_left _ hx)
      · exact mode_mem_of_sub m e _ h1 x (Finset.mem_union_right _ hx)
    have := Finset.card_le_card hsub
    omega

/-! ### Counting extensions -/

lemma card_Mset_le (m : ℕ) (S : Finset (Fin m)) : (Mset S).card ≤ 2 * S.card := by
  have h := Finset.card_le_card_of_injOn (s := Mset S) (t := S ×ˢ (Finset.univ : Finset (Fin 2)))
    (fun x => (modeOf x, (⟨x.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2))) ?_ ?_
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
    linarith
  · intro x hx
    simp only [Mset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    simp [hx]
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq, modeOf, Fin.ext_iff] at hxy
    apply Fin.ext
    omega

lemma sum_inv_pow_le (m : ℕ) :
    ∑ S : Finset (Fin m), ((4 : ℝ) / (m + 1)) ^ S.card ≤ Real.exp 4 := by
  have h := Finset.sum_pow_mul_eq_add_pow ((4 : ℝ) / (m + 1)) 1 (Finset.univ : Finset (Fin m))
  simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at h
  rw [Finset.powerset_univ] at h
  rw [h]
  have hx : (0 : ℝ) ≤ 4 / (m + 1) := by positivity
  calc ((4 : ℝ) / (m + 1) + 1) ^ m ≤ (Real.exp (4 / (m + 1))) ^ m :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m
    _ = Real.exp (m * (4 / (m + 1))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 4 := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith


lemma sub_Mset_suppF2_left (m : ℕ) (A B : Lab m) : A ⊆ Mset (suppF2 A B) := by
  intro x hx
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, suppF2, suppF, Finset.mem_union,
    Finset.mem_image]
  exact Or.inl ⟨x, hx, rfl⟩

lemma sub_Mset_suppF2_right (m : ℕ) (A B : Lab m) : B ⊆ Mset (suppF2 A B) := by
  intro x hx
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, suppF2, suppF, Finset.mem_union,
    Finset.mem_image]
  exact Or.inr ⟨x, hx, rfl⟩

lemma mem_ext (m k : ℕ) (A B E : Lab m) :
    E ∈ extLabels k (fun _ => True) A B ↔
      E ⊆ Mset (suppF2 A B)ᶜ ∧ E ≠ ∅ ∧ (suppF2 A B ∪ suppF E).card ≤ k := by
  simp [extLabels]

lemma suppF_sub_compl (m : ℕ) (R : Finset (Fin m)) (E : Lab m) (hE : E ⊆ Mset Rᶜ) :
    Disjoint R (suppF E) := by
  rw [Finset.disjoint_left]
  intro j hj hjE
  simp only [suppF, Finset.mem_image] at hjE
  obtain ⟨x, hx, rfl⟩ := hjE
  have := mode_mem_of_sub m Rᶜ E hE x hx
  rw [Finset.mem_compl] at this
  exact this hj

lemma suppF_union (m : ℕ) (X Y : Lab m) : suppF (X ∪ Y) = suppF X ∪ suppF Y := by
  simp [suppF, Finset.image_union]

lemma suppF2_child (m : ℕ) (A B E : Lab m) :
    suppF2 (A ∪ E) (B ∪ E) = suppF2 A B ∪ suppF E := by
  simp only [suppF2, suppF_union]
  ext j; simp only [Finset.mem_union]; tauto

lemma suppF_nonempty (m : ℕ) (E : Lab m) (hE : E ≠ ∅) : 1 ≤ (suppF E).card := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
  exact Finset.card_pos.mpr ⟨modeOf x, Finset.mem_image_of_mem _ hx⟩

lemma fiber_card (m k : ℕ) (A B : Lab m) (S : Finset (Fin m)) :
    ((extLabels k (fun _ => True) A B).filter (fun E => suppF E = S)).card ≤ 4 ^ S.card := by
  have hsub : (extLabels k (fun _ => True) A B).filter (fun E => suppF E = S) ⊆ (Mset S).powerset := by
    intro E hE
    rw [Finset.mem_filter] at hE
    rw [Finset.mem_powerset]
    intro x hx
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hE.2]
    exact Finset.mem_image_of_mem _ hx
  calc _ ≤ ((Mset S).powerset).card := Finset.card_le_card hsub
    _ = 2 ^ (Mset S).card := Finset.card_powerset _
    _ ≤ 2 ^ (2 * S.card) := Nat.pow_le_pow_right (by norm_num) (card_Mset_le m S)
    _ = 4 ^ S.card := by rw [pow_mul]; norm_num

lemma ext_sum_bound (m k : ℕ) (A B : Lab m) :
    ∑ E ∈ extLabels k (fun _ => True) A B,
      ((m : ℝ) + 1) ^ (k - (suppF2 (A ∪ E) (B ∪ E)).card) ≤
      Real.exp 4 * ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  simp only [suppF2_child]
  rw [← Finset.sum_fiberwise' (extLabels k (fun _ => True) A B) suppF
    (fun S => ((m : ℝ) + 1) ^ (k - (suppF2 A B ∪ S).card))]
  have hS : ∀ S : Finset (Fin m),
      ∑ E ∈ (extLabels k (fun _ => True) A B).filter (fun E => suppF E = S),
        ((m : ℝ) + 1) ^ (k - (suppF2 A B ∪ S).card) ≤
      ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) * ((4 : ℝ) / (m + 1)) ^ S.card := by
    intro S
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hne : ((extLabels k (fun _ => True) A B).filter (fun E => suppF E = S)).Nonempty
    · obtain ⟨E, hE⟩ := hne
      rw [Finset.mem_filter, mem_ext] at hE
      obtain ⟨⟨hEsub, _, hEk⟩, hES⟩ := hE
      have hdisj := suppF_sub_compl m (suppF2 A B) E hEsub
      rw [hES] at hdisj hEk
      have hcard : (suppF2 A B ∪ S).card = (suppF2 A B).card + S.card :=
        Finset.card_union_of_disjoint hdisj
      have hexp : k - (suppF2 A B ∪ S).card + S.card = k - (suppF2 A B).card := by omega
      have hfc := fiber_card m k A B S
      have e1 : ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) =
          ((m : ℝ) + 1) ^ (k - (suppF2 A B ∪ S).card) * ((m : ℝ) + 1) ^ S.card := by
        rw [← pow_add, hexp]
      have e2 : ((m : ℝ) + 1) ^ S.card * ((4 : ℝ) / (m + 1)) ^ S.card = 4 ^ S.card := by
        rw [← mul_pow, mul_div_cancel₀ _ hpos.ne']
      have hc : (((extLabels k (fun _ => True) A B).filter (fun E => suppF E = S)).card : ℝ) ≤
          4 ^ S.card := by exact_mod_cast hfc
      rw [e1, mul_assoc, e2, mul_comm (((m : ℝ) + 1) ^ (k - (suppF2 A B ∪ S).card))]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  calc ∑ S : Finset (Fin m), ∑ E ∈ (extLabels k (fun _ => True) A B).filter (fun E => suppF E = S),
        ((m : ℝ) + 1) ^ (k - (suppF2 A B ∪ S).card)
      ≤ ∑ S : Finset (Fin m), ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) *
          ((4 : ℝ) / (m + 1)) ^ S.card :=
        Finset.sum_le_sum fun S _ => hS S
    _ = ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) *
          ∑ S : Finset (Fin m), ((4 : ℝ) / (m + 1)) ^ S.card := by
        rw [Finset.mul_sum]
    _ ≤ ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) * Real.exp 4 :=
        mul_le_mul_of_nonneg_left (sum_inv_pow_le m) (by positivity)
    _ = _ := by ring


/-! ### The exact recursion and error propagation -/

lemma sR_empty (m : ℕ) (A B : Lab m) : sR A B ∅ = 1 := by
  simp [sR, omegaSgn, nuCount, par]

lemma norm_sR (m : ℕ) (A B E : Lab m) : ‖sR A B E‖ = 1 := by
  simp [sR, omegaSgn, norm_pow, Complex.norm_I]

lemma exact_rec {k : ℕ} (m : ℕ) (hm : 1 ≤ m) (D : Decomp m) (hD : IsWitness k D) (A B : Lab m)
    (hAB : par A = par B) :
    chi (gen D) A B = chiR (Lam (gen D)) (suppF2 A B) A B -
      ∑ E ∈ extLabels k (fun _ => True) A B, sR A B E * chi (gen D) (A ∪ E) (B ∪ E) := by
  have h45 := thm45 hm (gen D) (gen_cov m D) (suppF2 A B)
  have hA := sub_Mset_suppF2_left m A B
  have hB := sub_Mset_suppF2_right m A B
  rw [h45.1 A B hA hB hAB]
  set P := (Mset (suppF2 A B)ᶜ).powerset
  set f : Lab m → ℂ := fun E => sR A B E * chi (gen D) (A ∪ E) (B ∪ E)
  have split : ∀ E ∈ P, f E = (if E = ∅ then f E else 0) +
      (if E ≠ ∅ ∧ (suppF2 A B ∪ suppF E).card ≤ k then f E else 0) +
      (if E ≠ ∅ ∧ ¬ (suppF2 A B ∪ suppF E).card ≤ k then f E else 0) := by
    intro E _
    by_cases h1 : E = ∅
    · simp [h1]
    · by_cases h2 : (suppF2 A B ∪ suppF E).card ≤ k <;> simp [h1, h2]
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have t1 : ∑ E ∈ P, (if E = ∅ then f E else 0) = chi (gen D) A B := by
    rw [Finset.sum_ite_eq' P ∅ f, if_pos (Finset.empty_mem_powerset _)]
    simp [f, sR_empty]
  have t3 : ∑ E ∈ P, (if E ≠ ∅ ∧ ¬ (suppF2 A B ∪ suppF E).card ≤ k then f E else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro E hE
    split_ifs with h
    · exact h45.2 k ⟨D, hD, rfl⟩ A B hA hB hAB E (Finset.mem_powerset.mp hE) (by omega)
    · rfl
  have t2 : ∑ E ∈ P, (if E ≠ ∅ ∧ (suppF2 A B ∪ suppF E).card ≤ k then f E else 0) =
      ∑ E ∈ extLabels k (fun _ => True) A B, f E := by
    rw [← Finset.sum_filter]
    congr 1
    ext E
    simp [extLabels, P]
  rw [t1, t2, t3]
  ring

lemma child_par (m : ℕ) (A B E : Lab m) (hAB : par A = par B) (hE : E ⊆ Mset (suppF2 A B)ᶜ) :
    par (A ∪ E) = par (B ∪ E) := by
  have h1 := disj_in_out m (suppF2 A B) A E (sub_Mset_suppF2_left m A B) hE
  have h2 := disj_in_out m (suppF2 A B) B E (sub_Mset_suppF2_right m A B) hE
  unfold par at hAB ⊢
  rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2]
  omega

lemma child_card (m k : ℕ) (A B E : Lab m) (hE : E ∈ extLabels k (fun _ => True) A B) :
    (suppF2 (A ∪ E) (B ∪ E)).card ≤ k ∧
      (suppF2 A B).card + 1 ≤ (suppF2 (A ∪ E) (B ∪ E)).card := by
  rw [mem_ext] at hE
  obtain ⟨hEsub, hne, hk⟩ := hE
  rw [suppF2_child]
  refine ⟨hk, ?_⟩
  rw [Finset.card_union_of_disjoint (suppF_sub_compl m _ E hEsub)]
  have := suppF_nonempty m E hne
  omega

lemma err_bound {k : ℕ} (m : ℕ) (hm : 1 ≤ m) (D : Decomp m) (hD : IsWitness k D) (εL : ℝ)
    (hε : 0 ≤ εL) (y : Lab m → Lab m → ℂ)
    (hy : ∀ A B : Lab m, par A = par B → (suppF2 A B).card ≤ k →
      ‖y A B - chiR (Lam (gen D)) (suppF2 A B) A B‖ ≤ εL) :
    ∀ n : ℕ, ∀ A B : Lab m, par A = par B → (suppF2 A B).card ≤ k →
      k - (suppF2 A B).card ≤ n →
      ‖descRec k (fun _ => True) y n A B - chi (gen D) A B‖ ≤
        εL * (1 + Real.exp 4) ^ (k - (suppF2 A B).card) *
          ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) := by
  have hQ : (1 : ℝ) ≤ 1 + Real.exp 4 := by have := Real.exp_pos 4; linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  intro n
  induction n with
  | zero =>
    intro A B hAB hk hn
    have hext : extLabels k (fun _ => True) A B = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro E hE
      have := child_card m k A B E hE
      omega
    have hd : k - (suppF2 A B).card = 0 := by omega
    rw [hd, pow_zero, pow_zero, mul_one, mul_one]
    have hx := exact_rec m hm D hD A B hAB
    rw [hext, Finset.sum_empty, sub_zero] at hx
    simp only [descRec]
    rw [hx]
    exact hy A B hAB hk
  | succ n ih =>
    intro A B hAB hk hn
    set d := k - (suppF2 A B).card with hd
    have hx := exact_rec m hm D hD A B hAB
    have hdiff : descRec k (fun _ => True) y (n + 1) A B - chi (gen D) A B =
        (y A B - chiR (Lam (gen D)) (suppF2 A B) A B) -
          ∑ E ∈ extLabels k (fun _ => True) A B, sR A B E *
            (descRec k (fun _ => True) y n (A ∪ E) (B ∪ E) - chi (gen D) (A ∪ E) (B ∪ E)) := by
      simp only [descRec]
      rw [hx]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    by_cases hd0 : d = 0
    · have hext : extLabels k (fun _ => True) A B = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro E hE
        have := child_card m k A B E hE
        omega
      rw [hext, Finset.sum_empty, sub_zero, hd0, pow_zero, pow_zero, mul_one, mul_one]
      exact hy A B hAB hk
    have hchild : ∀ E ∈ extLabels k (fun _ => True) A B,
        ‖sR A B E * (descRec k (fun _ => True) y n (A ∪ E) (B ∪ E) - chi (gen D) (A ∪ E) (B ∪ E))‖ ≤
          εL * (1 + Real.exp 4) ^ (d - 1) *
            ((m : ℝ) + 1) ^ (k - (suppF2 (A ∪ E) (B ∪ E)).card) := by
      intro E hE
      have hc := child_card m k A B E hE
      have hEsub := ((mem_ext m k A B E).mp hE).1
      rw [norm_mul, norm_sR, one_mul]
      refine (ih (A ∪ E) (B ∪ E) (child_par m A B E hAB hEsub) hc.1 (by omega)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hε
      exact pow_le_pow_right₀ hQ (by omega)
    calc ‖(y A B - chiR (Lam (gen D)) (suppF2 A B) A B) -
          ∑ E ∈ extLabels k (fun _ => True) A B, sR A B E *
            (descRec k (fun _ => True) y n (A ∪ E) (B ∪ E) - chi (gen D) (A ∪ E) (B ∪ E))‖
        ≤ ‖y A B - chiR (Lam (gen D)) (suppF2 A B) A B‖ +
          ‖∑ E ∈ extLabels k (fun _ => True) A B, sR A B E *
            (descRec k (fun _ => True) y n (A ∪ E) (B ∪ E) - chi (gen D) (A ∪ E) (B ∪ E))‖ :=
          norm_sub_le _ _
      _ ≤ εL + ∑ E ∈ extLabels k (fun _ => True) A B,
            εL * (1 + Real.exp 4) ^ (d - 1) * ((m : ℝ) + 1) ^ (k - (suppF2 (A ∪ E) (B ∪ E)).card) :=
          add_le_add (hy A B hAB hk) ((norm_sum_le _ _).trans (Finset.sum_le_sum hchild))
      _ = εL + εL * (1 + Real.exp 4) ^ (d - 1) * ∑ E ∈ extLabels k (fun _ => True) A B,
            ((m : ℝ) + 1) ^ (k - (suppF2 (A ∪ E) (B ∪ E)).card) := by rw [Finset.mul_sum]
      _ ≤ εL + εL * (1 + Real.exp 4) ^ (d - 1) * (Real.exp 4 * ((m : ℝ) + 1) ^ d) := by
          gcongr
          exact ext_sum_bound m k A B
      _ ≤ εL * (1 + Real.exp 4) ^ d * ((m : ℝ) + 1) ^ d := by
          · have hdd : d = (d - 1) + 1 := by omega
            have h1 : (1 : ℝ) ≤ (1 + Real.exp 4) ^ (d - 1) * ((m : ℝ) + 1) ^ d :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ) (one_le_pow₀ hm1)
            have e : (1 + Real.exp 4) ^ d = (1 + Real.exp 4) ^ (d - 1) * (1 + Real.exp 4) := by
              conv_lhs => rw [hdd]
              rw [pow_succ]
            rw [e]
            nlinarith [Real.exp_pos 4]


end Maj

open Maj in
/-- **Lemma 4.7** (Worst-case stability), arXiv:2610.00448v1, p. 12. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ D : Decomp m, IsWitness k D →
      ∀ (εL : ℝ), 0 ≤ εL → ∀ y : Lab m → Lab m → ℂ,
        (∀ A B : Lab m, par A = par B → (suppF2 A B).card ≤ k →
          ‖y A B - chiR (Lam (gen D)) (suppF2 A B) A B‖ ≤ εL) →
        (∀ A B : Lab m, par A = par B → (suppF2 A B).card ≤ k →
          ‖recover k (fun _ => True) y A B - chi (gen D) A B‖ ≤ C * (m : ℝ) ^ k * εL) ∧
        (∀ A B : Lab m, par A = par B → 1 ≤ (suppF2 A B).card → (suppF2 A B).card ≤ k →
          ‖recover k (fun _ => True) y A B - chi (gen D) A B‖ ≤ C * (m : ℝ) ^ (k - 1) * εL) := by
  have hQ : (1 : ℝ) ≤ 1 + Real.exp 4 := by have := Real.exp_pos 4; linarith
  refine ⟨(1 + Real.exp 4) ^ k * 2 ^ k, by positivity, ?_⟩
  intro m hm D hD εL hε y hy
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m : (m : ℝ) + 1 ≤ 2 * m := by linarith
  have key : ∀ A B : Lab m, par A = par B → (suppF2 A B).card ≤ k →
      ‖recover k (fun _ => True) y A B - chi (gen D) A B‖ ≤
        εL * (1 + Real.exp 4) ^ (k - (suppF2 A B).card) *
          ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) :=
    fun A B hAB hkAB => err_bound m hm D hD εL hε y hy k A B hAB hkAB (by omega)
  refine ⟨fun A B hAB hkAB => ?_, fun A B hAB h1 hkAB => ?_⟩
  · refine (key A B hAB hkAB).trans ?_
    have e1 : (1 + Real.exp 4) ^ (k - (suppF2 A B).card) ≤ (1 + Real.exp 4) ^ k :=
      pow_le_pow_right₀ hQ (by omega)
    have e2 : ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) ≤ (2 * (m : ℝ)) ^ k :=
      (pow_le_pow_left₀ (by positivity) h2m _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    rw [mul_pow] at e2
    calc εL * (1 + Real.exp 4) ^ (k - (suppF2 A B).card) * ((m : ℝ) + 1) ^ (k - (suppF2 A B).card)
        ≤ εL * (1 + Real.exp 4) ^ k * (2 ^ k * (m : ℝ) ^ k) := by gcongr
      _ = (1 + Real.exp 4) ^ k * 2 ^ k * (m : ℝ) ^ k * εL := by ring
  · refine (key A B hAB hkAB).trans ?_
    have e1 : (1 + Real.exp 4) ^ (k - (suppF2 A B).card) ≤ (1 + Real.exp 4) ^ k :=
      pow_le_pow_right₀ hQ (by omega)
    have e2 : ((m : ℝ) + 1) ^ (k - (suppF2 A B).card) ≤ (2 * (m : ℝ)) ^ (k - 1) :=
      (pow_le_pow_left₀ (by positivity) h2m _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    rw [mul_pow] at e2
    have e3 : (2 : ℝ) ^ (k - 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    calc εL * (1 + Real.exp 4) ^ (k - (suppF2 A B).card) * ((m : ℝ) + 1) ^ (k - (suppF2 A B).card)
        ≤ εL * (1 + Real.exp 4) ^ k * (2 ^ (k - 1) * (m : ℝ) ^ (k - 1)) := by gcongr
      _ ≤ εL * (1 + Real.exp 4) ^ k * (2 ^ k * (m : ℝ) ^ (k - 1)) := by gcongr
      _ = (1 + Real.exp 4) ^ k * 2 ^ k * (m : ℝ) ^ (k - 1) * εL := by ring
