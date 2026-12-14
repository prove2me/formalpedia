-- Prove2me | solution 1 for PIT.determinant_berkowitz_circuit_size
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:14:46.294945+00:00
-- url     : https://prove2.me/submissions/a84ac39e-3b01-4f02-a523-6f0729b76609

import Mathlib
import Definitions.hex_a7.hex_c4.Def_PIT_StraightLineCircuit
import Definitions.hex_71.hex_45.Def_PIT_Permanent

open PIT

namespace P2M_81db3f6a

section Sam
open Polynomial Matrix
variable {R : Type*} [CommRing R]



lemma coeff_divX_iter (p : R[X]) (l k : ℕ) : (divX^[l] p).coeff k = p.coeff (k + l) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

lemma coeff_charpoly_gt {m : ℕ} (M : Matrix (Fin m) (Fin m) R) {i : ℕ} (h : m < i) :
    M.charpoly.coeff i = 0 := by
  nontriviality R
  apply coeff_eq_zero_of_natDegree_lt
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin]; exact h

lemma coeff_charpoly_dim {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    M.charpoly.coeff m = 1 := by
  nontriviality R
  have h := charpoly_monic M
  rw [Monic, leadingCoeff, charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  exact h

lemma divX_iter_dim {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    divX^[m] M.charpoly = 1 := by
  ext k
  rw [coeff_divX_iter, coeff_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff_charpoly_dim]
  · rw [coeff_charpoly_gt M (by omega), if_neg (by omega)]

lemma det_bordered {m : ℕ} (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    N.det = N 0 0 * (N.submatrix Fin.succ Fin.succ).det -
      ∑ j : Fin m, ∑ i : Fin m,
        N 0 j.succ * adjugate (N.submatrix Fin.succ Fin.succ) j i * N i.succ 0 := by
  cases m with
  | zero =>
    rw [det_succ_row_zero]
    simp
  | succ m =>
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [det_succ_column_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [submatrix_apply, Fin.succ_succAbove_zero, submatrix_submatrix]
    have hcomp : ((Fin.succ j).succAbove ∘ Fin.succ) = Fin.succ ∘ j.succAbove := by
      funext k; simp [Fin.succ_succAbove_succ]
    rw [hcomp, Fin.val_succ, pow_succ, pow_add]
    ring

lemma charmatrix_submatrix_succ {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (charmatrix B).submatrix Fin.succ Fin.succ = charmatrix (B.submatrix Fin.succ Fin.succ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [charmatrix_apply_eq]
  · have h' : Fin.succ i ≠ Fin.succ j := fun e => h (Fin.succ_injective _ e)
    simp [charmatrix_apply_ne _ _ _ h, charmatrix_apply_ne _ _ _ h']

lemma adj_charmatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    adjugate (charmatrix M) =
      ∑ l ∈ Finset.range m, (divX^[l + 1] M.charpoly) • (M.map C) ^ l := by
  have hMC : charmatrix M = (X : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) - M.map C := by
    ext i j
    by_cases h : i = j
    · subst h; simp [charmatrix_apply_eq]
    · simp [h]
  have hX : ∀ l, (X : R[X]) * divX^[l + 1] M.charpoly =
      divX^[l] M.charpoly - C (M.charpoly.coeff l) := by
    intro l
    have := divX_mul_X_add (divX^[l] M.charpoly)
    rw [← Function.iterate_succ_apply' divX l M.charpoly, coeff_divX_iter, zero_add] at this
    rw [mul_comm]
    linear_combination this
  have hCH : (M.map C) ^ m + ∑ l ∈ Finset.range m, C (M.charpoly.coeff l) • (M.map C) ^ l = 0 := by
    have h0 := aeval_self_charpoly M
    nontriviality R
    rw [aeval_eq_sum_range' (n := m + 1) (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)]
      at h0
    have h1 := congrArg (C : R →+* R[X]).mapMatrix h0
    rw [map_zero, map_sum, Finset.sum_range_succ, coeff_charpoly_dim, one_smul] at h1
    have hmap : ∀ (c : R) (l : ℕ), (C : R →+* R[X]).mapMatrix (c • M ^ l) = C c • (M.map C) ^ l := by
      intro c l
      rw [← Matrix.map_pow]
      ext i j : 2
      simp [Matrix.smul_apply]
    have hmap' : (C : R →+* R[X]).mapMatrix (M ^ m) = (M.map C) ^ m := by
      rw [← Matrix.map_pow]; rfl
    rw [← h1, add_comm, hmap']
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [hmap]
  have key : charmatrix M * (∑ l ∈ Finset.range m, (divX^[l + 1] M.charpoly) • (M.map C) ^ l) =
      M.charpoly • (1 : Matrix (Fin m) (Fin m) R[X]) := by
    rw [hMC, sub_mul, smul_mul_assoc, one_mul, Finset.smul_sum, Finset.mul_sum]
    have e1 : ∀ l ∈ Finset.range m, (X : R[X]) • ((divX^[l + 1] M.charpoly) • (M.map C) ^ l) =
        (divX^[l] M.charpoly) • (M.map C) ^ l - C (M.charpoly.coeff l) • (M.map C) ^ l := by
      intro l _; rw [smul_smul, hX, sub_smul]
    have e2 : ∀ l ∈ Finset.range m, M.map C * ((divX^[l + 1] M.charpoly) • (M.map C) ^ l) =
        (divX^[l + 1] M.charpoly) • (M.map C) ^ (l + 1) := by
      intro l _; rw [mul_smul_comm, pow_succ']
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_sub_distrib]
    have tele : ∑ l ∈ Finset.range m, ((divX^[l] M.charpoly) • (M.map C) ^ l -
        (divX^[l + 1] M.charpoly) • (M.map C) ^ (l + 1)) =
        (divX^[0] M.charpoly) • (M.map C) ^ 0 - (divX^[m] M.charpoly) • (M.map C) ^ m :=
      Finset.sum_range_sub' (fun l => (divX^[l] M.charpoly) • (M.map C) ^ l) m
    rw [divX_iter_dim, one_smul, Function.iterate_zero, id, pow_zero] at tele
    have h3 : ∑ l ∈ Finset.range m, (divX^[l] M.charpoly) • (M.map C) ^ l -
        ∑ l ∈ Finset.range m, (divX^[l + 1] M.charpoly) • (M.map C) ^ (l + 1) =
        M.charpoly • (1 : Matrix (Fin m) (Fin m) R[X]) - (M.map C) ^ m := by
      rw [← Finset.sum_sub_distrib]; exact tele
    calc _ = (∑ l ∈ Finset.range m, (divX^[l] M.charpoly) • (M.map C) ^ l -
          ∑ l ∈ Finset.range m, (divX^[l + 1] M.charpoly) • (M.map C) ^ (l + 1)) -
          ∑ l ∈ Finset.range m, C (M.charpoly.coeff l) • (M.map C) ^ l := by abel
      _ = M.charpoly • (1 : Matrix (Fin m) (Fin m) R[X]) - ((M.map C) ^ m +
          ∑ l ∈ Finset.range m, C (M.charpoly.coeff l) • (M.map C) ^ l) := by rw [h3]; abel
      _ = _ := by rw [hCH, sub_zero]
  have h1 := adjugate_mul (charmatrix M)
  have h2 : M.charpoly • adjugate (charmatrix M) =
      M.charpoly • (∑ l ∈ Finset.range m, (divX^[l + 1] M.charpoly) • (M.map C) ^ l) := by
    calc M.charpoly • adjugate (charmatrix M)
        = adjugate (charmatrix M) * (M.charpoly • (1 : Matrix (Fin m) (Fin m) R[X])) := by
          rw [mul_smul_comm, mul_one]
      _ = adjugate (charmatrix M) *
          (charmatrix M * (∑ l ∈ Finset.range m, (divX^[l + 1] M.charpoly) • (M.map C) ^ l)) := by
          rw [key]
      _ = (adjugate (charmatrix M) * charmatrix M) *
          (∑ l ∈ Finset.range m, (divX^[l + 1] M.charpoly) • (M.map C) ^ l) := by rw [mul_assoc]
      _ = _ := by rw [h1]; rw [smul_mul_assoc, one_mul]; rfl
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact (charpoly_monic M).isRegular.left this

theorem samuelson {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    B.charpoly = (X - C (B 0 0)) * (B.submatrix Fin.succ Fin.succ).charpoly -
      ∑ l ∈ Finset.range m, divX^[l + 1] (B.submatrix Fin.succ Fin.succ).charpoly *
        C (∑ j : Fin m, B 0 j.succ *
          ∑ i : Fin m, ((B.submatrix Fin.succ Fin.succ) ^ l) j i * B i.succ 0) := by
  rw [charpoly, det_bordered, charmatrix_submatrix_succ, adj_charmatrix, charmatrix_apply_eq]
  congr 1
  set M := B.submatrix Fin.succ Fin.succ with hM
  have hent : ∀ j i : Fin m, (∑ l ∈ Finset.range m,
      (divX^[l + 1] M.charpoly) • (M.map C) ^ l) j i =
      ∑ l ∈ Finset.range m, divX^[l + 1] M.charpoly * C ((M ^ l) j i) := by
    intro j i
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.smul_apply, smul_eq_mul, ← Matrix.map_pow, map_apply]
  simp_rw [hent]
  simp only [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _).symm,
    charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _)]
  have lhs : ∀ j i : Fin m, -C (B 0 j.succ) *
      (∑ l ∈ Finset.range m, divX^[l + 1] M.charpoly * C ((M ^ l) j i)) * -C (B i.succ 0) =
      ∑ l ∈ Finset.range m, divX^[l + 1] M.charpoly *
        (C (B 0 j.succ) * C ((M ^ l) j i) * C (B i.succ 0)) := by
    intro j i
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have rhs : ∀ l, divX^[l + 1] M.charpoly * C (∑ j : Fin m, B 0 j.succ *
        ∑ i : Fin m, (M ^ l) j i * B i.succ 0) =
      ∑ j : Fin m, ∑ i : Fin m, divX^[l + 1] M.charpoly *
        (C (B 0 j.succ) * C ((M ^ l) j i) * C (B i.succ 0)) := by
    intro l
    simp only [map_sum, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => lhs j i)),
    Finset.sum_congr rfl (fun l _ => rhs l)]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

theorem samuelson_coeff {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (k : ℕ) :
    B.charpoly.coeff k =
      (if k = 0 then 0 else (B.submatrix Fin.succ Fin.succ).charpoly.coeff (k - 1)) -
      B 0 0 * (B.submatrix Fin.succ Fin.succ).charpoly.coeff k -
      ∑ l ∈ Finset.range m, (∑ j : Fin m, B 0 j.succ *
          ∑ i : Fin m, ((B.submatrix Fin.succ Fin.succ) ^ l) j i * B i.succ 0) *
        (B.submatrix Fin.succ Fin.succ).charpoly.coeff (k + l + 1) := by
  rw [samuelson, coeff_sub, sub_mul, coeff_sub, finsetSum_coeff, coeff_C_mul]
  congr 1
  · congr 1
    rcases k with _ | k
    · simp
    · simp [coeff_X_mul]
  · apply Finset.sum_congr rfl
    intro l _
    rw [coeff_mul_C, coeff_divX_iter, mul_comm]
    congr 2


end Sam

section Circ
open scoped Matrix
variable {K ν : Type} [CommRing K]

inductive Gen : List (MvPolynomial ν K) → Prop
  | nil : Gen []
  | const {vs : List (MvPolynomial ν K)} (c : K) : Gen vs → Gen (vs ++ [MvPolynomial.C c])
  | var {vs : List (MvPolynomial ν K)} (v : ν) : Gen vs → Gen (vs ++ [MvPolynomial.X v])
  | add {vs : List (MvPolynomial ν K)} {a b : MvPolynomial ν K} :
      Gen vs → a ∈ vs → b ∈ vs → Gen (vs ++ [a + b])
  | mul {vs : List (MvPolynomial ν K)} {a b : MvPolynomial ν K} :
      Gen vs → a ∈ vs → b ∈ vs → Gen (vs ++ [a * b])

def SemOK (vs : List (MvPolynomial ν K)) (i : ℕ) : Step K ν → Prop
  | .const c => vs[i]? = some (MvPolynomial.C c)
  | .var v => vs[i]? = some (MvPolynomial.X v)
  | .add j k => j < i ∧ k < i ∧ ∃ a b, vs[j]? = some a ∧ vs[k]? = some b ∧ vs[i]? = some (a + b)
  | .mul j k => j < i ∧ k < i ∧ ∃ a b, vs[j]? = some a ∧ vs[k]? = some b ∧ vs[i]? = some (a * b)

lemma SemOK.append {vs ws : List (MvPolynomial ν K)} {i : ℕ} {s : Step K ν}
    (h : SemOK vs i s) (hi : i < vs.length) : SemOK (vs ++ ws) i s := by
  cases s with
  | const c =>
    simp only [SemOK] at h ⊢
    rw [List.getElem?_append_left hi]; exact h
  | var v =>
    simp only [SemOK] at h ⊢
    rw [List.getElem?_append_left hi]; exact h
  | add j k =>
    obtain ⟨hj, hk, a, b, ha, hb, hab⟩ := h
    exact ⟨hj, hk, a, b, by rw [List.getElem?_append_left (by omega)]; exact ha,
      by rw [List.getElem?_append_left (by omega)]; exact hb,
      by rw [List.getElem?_append_left hi]; exact hab⟩
  | mul j k =>
    obtain ⟨hj, hk, a, b, ha, hb, hab⟩ := h
    exact ⟨hj, hk, a, b, by rw [List.getElem?_append_left (by omega)]; exact ha,
      by rw [List.getElem?_append_left (by omega)]; exact hb,
      by rw [List.getElem?_append_left hi]; exact hab⟩

lemma gen_semOK {vs : List (MvPolynomial ν K)} (hg : Gen vs) :
    ∀ i, i < vs.length → ∃ s : Step K ν, SemOK vs i s := by
  induction hg with
  | nil => intro i hi; simp at hi
  | @const vs c hg ih =>
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · obtain ⟨s, hs⟩ := ih i hi; exact ⟨s, hs.append hi⟩
    · exact ⟨.const c, by simp [SemOK]⟩
  | @var vs v hg ih =>
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · obtain ⟨s, hs⟩ := ih i hi; exact ⟨s, hs.append hi⟩
    · exact ⟨.var v, by simp [SemOK]⟩
  | @add vs a b hg ha hb ih =>
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · obtain ⟨s, hs⟩ := ih i hi; exact ⟨s, hs.append hi⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
      refine ⟨.add j k, hj, hk, vs[j], vs[k], ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left hj]; simp
      · rw [List.getElem?_append_left hk]; simp
      · simp
  | @mul vs a b hg ha hb ih =>
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · obtain ⟨s, hs⟩ := ih i hi; exact ⟨s, hs.append hi⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
      refine ⟨.mul j k, hj, hk, vs[j], vs[k], ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left hj]; simp
      · rw [List.getElem?_append_left hk]; simp
      · simp

theorem circuit_of_gen {vs : List (MvPolynomial ν K)} (hg : Gen vs) {p : MvPolynomial ν K}
    (hp : p ∈ vs) : ∃ C : Circuit K ν, C.size = vs.length ∧ C.eval = p := by
  classical
  have hstep : ∀ i : Fin vs.length, ∃ s : Step K ν, SemOK vs i s := fun i => gen_semOK hg i i.2
  choose st hst using hstep
  obtain ⟨o, ho, hop⟩ := List.mem_iff_getElem.mp hp
  let C : Circuit K ν :=
    { nGates := vs.length
      step := st
      output := ⟨o, ho⟩
      earlier := by
        intro q i j h
        have := hst q
        rcases h with h | h <;> rw [h] at this <;> exact ⟨this.1, this.2.1⟩ }
  refine ⟨C, rfl, ?_⟩
  have key : ∀ q (hq : q < vs.length), C.gatePoly q = vs[q] := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq
      rw [Circuit.gatePoly, dif_pos (show q < C.nGates from hq)]
      have hs := hst ⟨q, hq⟩
      split
      · rename_i c heq
        change st ⟨q, hq⟩ = _ at heq
        rw [heq] at hs
        simp only [SemOK] at hs
        rw [List.getElem?_eq_getElem hq] at hs
        exact (Option.some.inj hs).symm
      · rename_i v heq
        change st ⟨q, hq⟩ = _ at heq
        rw [heq] at hs
        simp only [SemOK] at hs
        rw [List.getElem?_eq_getElem hq] at hs
        exact (Option.some.inj hs).symm
      · rename_i j k heq
        change st ⟨q, hq⟩ = _ at heq
        rw [heq] at hs
        obtain ⟨hj, hk, a, b, ha, hb, hab⟩ := hs
        rw [dif_pos hj, dif_pos hk, ih j hj (by omega), ih k hk (by omega)]
        rw [List.getElem?_eq_getElem (by omega)] at ha hb
        rw [List.getElem?_eq_getElem hq] at hab
        rw [Option.some.inj ha, Option.some.inj hb, Option.some.inj hab]
      · rename_i j k heq
        change st ⟨q, hq⟩ = _ at heq
        rw [heq] at hs
        obtain ⟨hj, hk, a, b, ha, hb, hab⟩ := hs
        rw [dif_pos hj, dif_pos hk, ih j hj (by omega), ih k hk (by omega)]
        rw [List.getElem?_eq_getElem (by omega)] at ha hb
        rw [List.getElem?_eq_getElem hq] at hab
        rw [Option.some.inj ha, Option.some.inj hb, Option.some.inj hab]
  rw [← hop]
  exact key o ho

def Comp (k : ℕ) (S : Set (MvPolynomial ν K)) : Prop :=
  ∃ vs : List (MvPolynomial ν K), Gen vs ∧ vs.length ≤ k ∧ ∀ p ∈ S, p ∈ vs

lemma Comp.mono {k k' : ℕ} {S T : Set (MvPolynomial ν K)} (h : Comp k S) (hk : k ≤ k')
    (hT : T ⊆ S) : Comp k' T := by
  obtain ⟨vs, hg, hl, hm⟩ := h
  exact ⟨vs, hg, le_trans hl hk, fun p hp => hm p (hT hp)⟩

lemma Comp.empty : Comp (K := K) (ν := ν) 0 ∅ := ⟨[], Gen.nil, le_refl _, by simp⟩

lemma Comp.const {k : ℕ} {S : Set (MvPolynomial ν K)} (h : Comp k S) (c : K) :
    Comp (k + 1) (insert (MvPolynomial.C c) S) := by
  obtain ⟨vs, hg, hl, hm⟩ := h
  refine ⟨vs ++ [MvPolynomial.C c], Gen.const c hg, by simp; omega, ?_⟩
  intro p hp
  rcases hp with rfl | hp
  · simp
  · simp [hm p hp]

lemma Comp.var {k : ℕ} {S : Set (MvPolynomial ν K)} (h : Comp k S) (v : ν) :
    Comp (k + 1) (insert (MvPolynomial.X v) S) := by
  obtain ⟨vs, hg, hl, hm⟩ := h
  refine ⟨vs ++ [MvPolynomial.X v], Gen.var v hg, by simp; omega, ?_⟩
  intro p hp
  rcases hp with rfl | hp
  · simp
  · simp [hm p hp]

lemma Comp.add {k : ℕ} {S : Set (MvPolynomial ν K)} {a b : MvPolynomial ν K} (h : Comp k S)
    (ha : a ∈ S) (hb : b ∈ S) : Comp (k + 1) (insert (a + b) S) := by
  obtain ⟨vs, hg, hl, hm⟩ := h
  refine ⟨vs ++ [a + b], Gen.add hg (hm a ha) (hm b hb), by simp; omega, ?_⟩
  intro p hp
  rcases hp with rfl | hp
  · simp
  · simp [hm p hp]

lemma Comp.mul {k : ℕ} {S : Set (MvPolynomial ν K)} {a b : MvPolynomial ν K} (h : Comp k S)
    (ha : a ∈ S) (hb : b ∈ S) : Comp (k + 1) (insert (a * b) S) := by
  obtain ⟨vs, hg, hl, hm⟩ := h
  refine ⟨vs ++ [a * b], Gen.mul hg (hm a ha) (hm b hb), by simp; omega, ?_⟩
  intro p hp
  rcases hp with rfl | hp
  · simp
  · simp [hm p hp]

lemma Comp.family {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → MvPolynomial ν K)
    (cost : ℕ) {k : ℕ} {S : Set (MvPolynomial ν K)} (h : Comp k S)
    (step : ∀ (k' : ℕ) (S' : Set (MvPolynomial ν K)), Comp k' S' → S ⊆ S' →
      ∀ i ∈ s, Comp (k' + cost) (insert (g i) S')) :
    Comp (k + s.card * cost) (S ∪ g '' s) := by
  revert step
  induction s using Finset.induction_on with
  | empty => intro _; simpa using h
  | insert a s ha ih =>
    intro step
    have ih' := ih (fun k' S' h1 h2 i hi => step k' S' h1 h2 i (Finset.mem_insert_of_mem hi))
    have := step _ _ ih' Set.subset_union_left a (Finset.mem_insert_self a s)
    refine this.mono (by rw [Finset.card_insert_of_notMem ha]; ring_nf; omega) ?_
    intro p hp
    rcases hp with hp | ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl hp)
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

lemma Comp.sumRange (f : ℕ → MvPolynomial ν K) : ∀ (m : ℕ) {k : ℕ} {S : Set (MvPolynomial ν K)},
    Comp k S → (∀ l < m, f l ∈ S) →
    Comp (k + m + 1) (insert (∑ l ∈ Finset.range m, f l) S) := by
  intro m
  induction m with
  | zero =>
    intro k S h hf
    have := h.const 0
    simpa using this
  | succ m ih =>
    intro k S h hf
    have h1 := ih h (fun l hl => hf l (by omega))
    have h2 := h1.add (a := ∑ l ∈ Finset.range m, f l) (b := f m) (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (hf m (by omega)))
    rw [← Finset.sum_range_succ] at h2
    exact h2.mono (by omega) (Set.insert_subset_insert (Set.subset_insert _ _))

lemma Comp.dotRange (f g : ℕ → MvPolynomial ν K) (m : ℕ) {k : ℕ} {S : Set (MvPolynomial ν K)}
    (h : Comp k S) (hf : ∀ l < m, f l ∈ S) (hg : ∀ l < m, g l ∈ S) :
    Comp (k + 2 * m + 1) (insert (∑ l ∈ Finset.range m, f l * g l) S) := by
  have h1 := Comp.family (Finset.range m) (fun l => f l * g l) 1 h
    (fun k' S' h' hSS' l hl => h'.mul (hSS' (hf l (Finset.mem_range.mp hl)))
      (hSS' (hg l (Finset.mem_range.mp hl))))
  rw [Finset.card_range] at h1
  have h2 := Comp.sumRange (fun l => f l * g l) m h1
    (fun l hl => Or.inr ⟨l, Finset.mem_range.mpr hl, rfl⟩)
  exact h2.mono (by omega) (Set.insert_subset_insert Set.subset_union_left)

lemma Comp.dotFin (m : ℕ) (a b : Fin m → MvPolynomial ν K) {k : ℕ} {S : Set (MvPolynomial ν K)}
    (h : Comp k S) (ha : ∀ j, a j ∈ S) (hb : ∀ j, b j ∈ S) :
    Comp (k + 2 * m + 1) (insert (∑ j, a j * b j) S) := by
  have := Comp.dotRange (fun l => if hl : l < m then a ⟨l, hl⟩ else 0)
    (fun l => if hl : l < m then b ⟨l, hl⟩ else 0) m h
    (fun l hl => by simp only [hl, dif_pos]; exact ha _)
    (fun l hl => by simp only [hl, dif_pos]; exact hb _)
  have e : ∑ l ∈ Finset.range m, (if hl : l < m then a ⟨l, hl⟩ else 0) *
      (if hl : l < m then b ⟨l, hl⟩ else 0) = ∑ j, a j * b j := by
    rw [Finset.sum_range]
    simp
  rw [e] at this
  exact this

lemma Comp.matvec (m : ℕ) (M : Matrix (Fin m) (Fin m) (MvPolynomial ν K)) (v : Fin m → MvPolynomial ν K)
    {k : ℕ} {S : Set (MvPolynomial ν K)}
    (h : Comp k S) (hM : ∀ i j, M i j ∈ S) (hv : ∀ j, v j ∈ S) :
    Comp (k + m * (2 * m + 1)) (S ∪ Set.range (M *ᵥ v)) := by
  have := Comp.family (Finset.univ : Finset (Fin m)) (M *ᵥ v) (2 * m + 1) h
    (fun k' S' h' hSS' i _ => by
      have := Comp.dotFin m (fun j => M i j) v h' (fun j => hSS' (hM i j)) (fun j => hSS' (hv j))
      have e : (M *ᵥ v) i = ∑ j, M i j * v j := rfl
      rw [e]
      exact this.mono (by omega) (Set.Subset.refl _))
  rw [Finset.card_univ, Fintype.card_fin, Finset.coe_univ, Set.image_univ] at this
  exact this

lemma Comp.powers (m : ℕ) (M : Matrix (Fin m) (Fin m) (MvPolynomial ν K)) (s : Fin m → MvPolynomial ν K)
    {k : ℕ} {S : Set (MvPolynomial ν K)}
    (h : Comp k S) (hM : ∀ i j, M i j ∈ S) (hs : ∀ j, s j ∈ S) :
    ∀ L, Comp (k + L * (m * (2 * m + 1))) (S ∪ {p | ∃ l ≤ L, ∃ i, p = (M ^ l *ᵥ s) i}) := by
  intro L
  induction L with
  | zero =>
    refine h.mono (by simp) ?_
    rintro p (hp | ⟨l, hl, i, rfl⟩)
    · exact hp
    · have : l = 0 := by omega
      subst this
      simp [hs]
  | succ L ih =>
    have := Comp.matvec m M (M ^ L *ᵥ s) ih (fun i j => Or.inl (hM i j))
      (fun j => Or.inr ⟨L, le_refl _, j, rfl⟩)
    refine this.mono (le_of_eq (by ring)) ?_
    rintro p (hp | ⟨l, hl, i, rfl⟩)
    · exact Or.inl (Or.inl hp)
    · rcases Nat.lt_or_ge l (L + 1) with hl' | hl'
      · exact Or.inl (Or.inr ⟨l, by omega, i, rfl⟩)
      · have : l = L + 1 := by omega
        subst this
        refine Or.inr ⟨i, ?_⟩
        rw [Matrix.mulVec_mulVec, ← pow_succ']

end Circ

section Alg
open scoped Matrix
variable {K ν : Type} [CommRing K]

def F : ℕ → ℕ
  | 0 => 1
  | m + 1 => F m + m * (m * (2 * m + 1)) + m * (2 * m + 1) + (m + 2) * (2 * m + 6)

lemma main_rec (m : ℕ) : ∀ (B : Matrix (Fin m) (Fin m) (MvPolynomial ν K))
    (S : Set (MvPolynomial ν K)) (k : ℕ),
    Comp k S → (∀ i j, B i j ∈ S) → (0 : MvPolynomial ν K) ∈ S → MvPolynomial.C (-1) ∈ S →
    Comp (k + F m) (S ∪ Set.range (fun i => B.charpoly.coeff i)) := by
  induction m with
  | zero =>
    intro B S k hS hB h0 hm1
    have := hS.const 1
    refine this.mono (by simp [F]) ?_
    rintro p (hp | ⟨i, rfl⟩)
    · exact Or.inr hp
    · simp only [Matrix.charpoly_isEmpty, Polynomial.coeff_one]
      split_ifs
      · left; simp
      · exact Or.inr h0
  | succ m ih =>
    intro B S k hS hB h0 hm1
    set M := B.submatrix Fin.succ Fin.succ with hM
    set s : Fin m → MvPolynomial ν K := fun i => B i.succ 0 with hs
    set r : Fin m → MvPolynomial ν K := fun j => B 0 j.succ with hr
    have h1 := ih M S k hS (fun i j => hB _ _) h0 hm1
    have h2 := Comp.powers m M s h1 (fun i j => Or.inl (hB _ _)) (fun j => Or.inl (hB _ _)) m
    set β : ℕ → MvPolynomial ν K := fun l => ∑ j : Fin m, r j * (M ^ l *ᵥ s) j with hβ
    have h3 := Comp.family (Finset.range m) β (2 * m + 1) h2 (fun k' S' h' hSS' l hl => by
      have := Comp.dotFin m r (M ^ l *ᵥ s) h' (fun j => hSS' (Or.inl (Or.inl (hB _ _))))
        (fun j => hSS' (Or.inr ⟨l, by simp at hl; omega, j, rfl⟩))
      exact this)
    rw [Finset.card_range] at h3
    have h4 := Comp.family (Finset.range (m + 2)) (fun kk => B.charpoly.coeff kk) (2 * m + 6) h3
      (fun k' S' h' hSS' kk hkk => by
        have mem_c : ∀ i, M.charpoly.coeff i ∈ S' := fun i =>
          hSS' (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
        have mem_β : ∀ l < m, β l ∈ S' := fun l hl =>
          hSS' (Or.inr ⟨l, Finset.mem_range.mpr hl, rfl⟩)
        have mem_a : B 0 0 ∈ S' := hSS' (Or.inl (Or.inl (Or.inl (hB 0 0))))
        have mem_m1 : MvPolynomial.C (-1) ∈ S' := hSS' (Or.inl (Or.inl (Or.inl hm1)))
        have mem_e0 : (if kk = 0 then 0 else M.charpoly.coeff (kk - 1)) ∈ S' := by
          split_ifs
          · exact hSS' (Or.inl (Or.inl (Or.inl h0)))
          · exact mem_c _
        have t1 := Comp.dotRange β (fun l => M.charpoly.coeff (kk + l + 1)) m h' mem_β
          (fun l _ => mem_c _)
        have t2 := t1.mul (a := B 0 0) (b := M.charpoly.coeff kk)
          (Set.mem_insert_of_mem _ mem_a) (Set.mem_insert_of_mem _ (mem_c _))
        have t3 := t2.mul (a := MvPolynomial.C (-1)) (b := B 0 0 * M.charpoly.coeff kk)
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ mem_m1)) (Set.mem_insert _ _)
        have t4 := t3.mul (a := MvPolynomial.C (-1))
          (b := ∑ l ∈ Finset.range m, β l * M.charpoly.coeff (kk + l + 1))
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ mem_m1)))
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        have t5 := t4.add (a := MvPolynomial.C (-1) * (B 0 0 * M.charpoly.coeff kk))
          (b := MvPolynomial.C (-1) * ∑ l ∈ Finset.range m, β l * M.charpoly.coeff (kk + l + 1))
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
        have t6 := t5.add (a := (if kk = 0 then 0 else M.charpoly.coeff (kk - 1)))
          (b := MvPolynomial.C (-1) * (B 0 0 * M.charpoly.coeff kk) +
            MvPolynomial.C (-1) * ∑ l ∈ Finset.range m, β l * M.charpoly.coeff (kk + l + 1))
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ mem_e0)))))
          (Set.mem_insert _ _)
        have hval : (if kk = 0 then 0 else M.charpoly.coeff (kk - 1)) +
            (MvPolynomial.C (-1) * (B 0 0 * M.charpoly.coeff kk) +
              MvPolynomial.C (-1) * ∑ l ∈ Finset.range m, β l * M.charpoly.coeff (kk + l + 1)) =
            B.charpoly.coeff kk := by
          rw [samuelson_coeff B kk]
          simp only [map_neg, map_one, neg_one_mul, hβ, hr, hs, hM, Matrix.mulVec, dotProduct]
          ring
        rw [hval] at t6
        refine t6.mono (by omega) ?_
        exact Set.insert_subset_insert (fun p hp => by simp [hp]))
    rw [Finset.card_range] at h4
    refine h4.mono (le_of_eq (by simp only [F]; ring)) ?_
    rintro p (hp | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
    · show B.charpoly.coeff i ∈ _
      rcases Nat.lt_or_ge i (m + 2) with hi | hi
      · exact Or.inr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      · rw [coeff_charpoly_gt B (show m + 1 < i by omega)]
        exact Or.inl (Or.inl (Or.inl (Or.inl h0)))

lemma F_le (m : ℕ) : F m ≤ 10 * (m + 1) ^ 4 := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    simp only [F]
    have h : m * (m * (2 * m + 1)) + m * (2 * m + 1) + (m + 2) * (2 * m + 6) +
        10 * (m + 1) ^ 4 ≤ 10 * (m + 1 + 1) ^ 4 := by
      ring_nf; omega
    omega

lemma det_eq (n : ℕ) : PIT.det K n =
    (Matrix.of fun i j : Fin n => (MvPolynomial.X (j, i) : MvPolynomial (Fin n × Fin n) K)).det := by
  rw [Matrix.det_apply', PIT.det]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply]
  rw [MvPolynomial.smul_eq_C_mul]
  congr 1

theorem exists_circuit (n : ℕ) :
    ∃ C : Circuit K (Fin n × Fin n), C.size ≤ n * n + 4 + F n ∧ C.eval = PIT.det K n := by
  classical
  set A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    Matrix.of fun i j => MvPolynomial.X (j, i) with hA
  have h0 := Comp.family (Finset.univ : Finset (Fin n × Fin n)) (fun v => MvPolynomial.X v) 1
    (Comp.empty (K := K) (ν := Fin n × Fin n)) (fun k' S' h' _ v _ => h'.var v)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h0
  have h1 := (h0.const 0).const (-1)
  have h2 := main_rec n A _ _ h1
    (fun i j => by
      apply Set.mem_insert_of_mem; apply Set.mem_insert_of_mem
      right
      exact ⟨(j, i), by simp, rfl⟩)
    (by apply Set.mem_insert_of_mem; rw [map_zero]; exact Set.mem_insert _ _)
    (Set.mem_insert _ _)
  have h3 := (h2.const ((-1) ^ n)).mul (a := MvPolynomial.C ((-1) ^ n)) (b := A.charpoly.coeff 0)
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Or.inr ⟨0, rfl⟩))
  obtain ⟨vs, hg, hl, hm⟩ := h3
  have hdet : MvPolynomial.C ((-1) ^ n) * A.charpoly.coeff 0 = PIT.det K n := by
    rw [det_eq, ← hA, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
    simp
  obtain ⟨C, hCs, hCe⟩ := circuit_of_gen hg (hm _ (Set.mem_insert _ _))
  refine ⟨C, ?_, by rw [hCe, hdet]⟩
  rw [hCs]
  omega

end Alg

end P2M_81db3f6a

theorem solution (K : Type) [CommRing K] :
    ∃ (c : ℕ) (C : (n : ℕ) → Circuit K (Fin n × Fin n)),
      (∀ n, Circuit.size (C n) ≤ c * n ^ 4 + c) ∧
      ∀ n, Circuit.eval (C n) = det K n := by
  refine ⟨200, fun n => (P2M_81db3f6a.exists_circuit (K := K) n).choose, ?_, ?_⟩
  · intro n
    show (P2M_81db3f6a.exists_circuit (K := K) n).choose.size ≤ 200 * n ^ 4 + 200
    have h1 := (P2M_81db3f6a.exists_circuit (K := K) n).choose_spec.1
    have h2 := P2M_81db3f6a.F_le n
    have h3 : (n + 1) ^ 4 ≤ 16 * n ^ 4 + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : n + 1 ≤ 2 * n := by omega
        calc (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left this 4
          _ = 16 * n ^ 4 := by ring
          _ ≤ 16 * n ^ 4 + 1 := by omega
    have h4 : n * n ≤ n ^ 4 + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : n * n ≤ n ^ 4 := by
          calc n * n = n ^ 2 := by ring
            _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
        omega
    omega
  · intro n
    exact (P2M_81db3f6a.exists_circuit (K := K) n).choose_spec.2
