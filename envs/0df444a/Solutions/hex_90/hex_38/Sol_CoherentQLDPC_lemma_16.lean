-- Prove2me | solution 1 for CoherentQLDPC.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:24:20.615607+00:00
-- url     : https://prove2.me/submissions/2b0c806b-a500-4cab-871d-b6282189cfa6

import Mathlib
import Definitions.hex_d1.hex_7e.Def_CoherentQLDPC_MinWeight

open Matrix

open CoherentQLDPC

set_option linter.unusedSectionVars false

namespace CQAux39

/-- The phase in `σ_a σ_b = ph a b • σ_{a ⊕ b}`. -/
def ph (a b : Fin 4) : ℂ :=
  (![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]] : Fin 4 → Fin 4 → ℂ) a b

/-- The Klein-group product of Pauli labels (bitwise xor of the 2-bit codes). -/
def pxor (a b : Fin 4) : Fin 4 :=
  (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) a b

/-- The commutation sign of two Pauli labels. -/
def eps (a b : Fin 4) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

lemma sigma_mul (a b : Fin 4) : sigma a * sigma b = ph a b • sigma (pxor a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, ph, pxor, Matrix.mul_apply, Fin.sum_univ_two]

lemma sigma_comm (a b : Fin 4) : sigma a * sigma b = eps a b • (sigma b * sigma a) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, eps, Matrix.mul_apply, Fin.sum_univ_two]

lemma eps_sq (a b : Fin 4) : eps a b * eps a b = 1 := by
  unfold eps; split_ifs <;> norm_num

lemma eps_zero_left (b : Fin 4) : eps 0 b = 1 := by simp [eps]
lemma eps_zero_right (a : Fin 4) : eps a 0 = 1 := by simp [eps]
lemma ph_zero_right (a : Fin 4) : ph a 0 = 1 := by fin_cases a <;> rfl
lemma ph_zero_left (b : Fin 4) : ph 0 b = 1 := by fin_cases b <;> rfl
lemma pxor_zero_right (a : Fin 4) : pxor a 0 = a := by fin_cases a <;> rfl
lemma pxor_zero_left (b : Fin 4) : pxor 0 b = b := by fin_cases b <;> rfl

lemma sigma_conjTranspose (a : Fin 4) : (sigma a)ᴴ = sigma a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigma]

lemma sigma_zero : sigma 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma]

/-- Product of operators given qubit-wise. -/
def tens {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

lemma pauliOp_eq_tens {n : ℕ} (p : PauliWord n) : pauliOp p = tens (fun i => sigma (p i)) := rfl

lemma tens_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens M * tens N = tens (fun i => M i * N i) := by
  ext x y
  simp only [tens, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tens_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens (fun i => c i • M i) = (∏ i, c i) • tens M := by
  ext x y
  simp only [tens, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma tens_one {n : ℕ} : tens (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tens, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma pauliOp_mul {n : ℕ} (p q : PauliWord n) :
    pauliOp p * pauliOp q = (∏ i, ph (p i) (q i)) • pauliOp (fun i => pxor (p i) (q i)) := by
  rw [pauliOp_eq_tens, pauliOp_eq_tens, tens_mul, pauliOp_eq_tens, ← tens_smul]
  congr 1
  funext i
  exact sigma_mul _ _

/-- The commutation sign of two Pauli words. -/
def sgn {n : ℕ} (p q : PauliWord n) : ℂ := ∏ i, eps (p i) (q i)

lemma pauliOp_comm {n : ℕ} (p q : PauliWord n) :
    pauliOp p * pauliOp q = sgn p q • (pauliOp q * pauliOp p) := by
  rw [pauliOp_eq_tens, pauliOp_eq_tens, tens_mul, tens_mul, sgn, ← tens_smul]
  congr 1
  funext i
  exact sigma_comm _ _

lemma sgn_sq {n : ℕ} (p q : PauliWord n) : sgn p q * sgn p q = 1 := by
  unfold sgn
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => eps_sq _ _

lemma pauliOp_conjTranspose {n : ℕ} (p : PauliWord n) : (pauliOp p)ᴴ = pauliOp p := by
  ext x y
  simp only [pauliOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.conjTranspose_apply, sigma_conjTranspose]

lemma sigma_sq (a : Fin 4) : sigma a * sigma a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliOp_sq {n : ℕ} (p : PauliWord n) : pauliOp p * pauliOp p = 1 := by
  rw [pauliOp_eq_tens, tens_mul, ← tens_one]
  congr 1
  funext i
  exact sigma_sq _

section syndrome

variable {n : ℕ} (C : StabilizerCode n)

/-- The sign `±1` of a generator. -/
def gsign (j : Fin C.m) : ℂ := if C.sign j then -1 else 1

lemma gen_eq (j : Fin C.m) : C.gen j = gsign C j • pauliOp (C.word j) := rfl

lemma gsign_sq (j : Fin C.m) : gsign C j * gsign C j = 1 := by
  unfold gsign; split_ifs <;> norm_num

lemma gen_sq (j : Fin C.m) : C.gen j * C.gen j = 1 := by
  rw [gen_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliOp_sq, gsign_sq, one_smul]

lemma pauli_gen_comm (p : PauliWord n) (j : Fin C.m) :
    pauliOp p * C.gen j = sgn p (C.word j) • (C.gen j * pauliOp p) := by
  rw [gen_eq, Matrix.mul_smul, Matrix.smul_mul, pauliOp_comm, smul_comm]

lemma sgn_eq_one_or (p q : PauliWord n) : sgn p q = 1 ∨ sgn p q = -1 := by
  have h := sgn_sq p q
  have : (sgn p q - 1) * (sgn p q + 1) = 0 := by ring_nf; rw [sq, h]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

lemma qop_one_ne_zero : (1 : QOp n) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp at this

lemma syndromeOf_eq (p : PauliWord n) (j : Fin C.m) :
    C.syndromeOf p j = decide (sgn p (C.word j) = -1) := by
  unfold StabilizerCode.syndromeOf
  rcases sgn_eq_one_or p (C.word j) with h | h
  · have hc := pauli_gen_comm C p j
    rw [h, one_smul] at hc
    rw [decide_eq_decide]
    constructor
    · intro hanti
      exfalso
      rw [hc] at hanti
      -- `g P = -(g P)` forces `g P = 0`, impossible since `(g P)(P g) = 1`
      have h2 : C.gen j * pauliOp p = 0 := by
        have : (2 : ℂ) • (C.gen j * pauliOp p) = 0 := by
          rw [two_smul]; nth_rewrite 1 [hanti]; abel
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      have h3 : C.gen j * pauliOp p * (pauliOp p * C.gen j) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliOp p), pauliOp_sq, Matrix.one_mul, gen_sq]
      rw [h2, Matrix.zero_mul] at h3
      exact qop_one_ne_zero (h3.symm)
    · intro h'
      rw [h] at h'
      norm_num at h'
  · have hc := pauli_gen_comm C p j
    rw [h, neg_one_smul] at hc
    simp [hc, h]

/-- `±1` according to a bit. -/
def bsign (b : Bool) : ℂ := if b then -1 else 1

lemma sgn_eq_bsign (p : PauliWord n) (j : Fin C.m) :
    sgn p (C.word j) = bsign (C.syndromeOf p j) := by
  rw [syndromeOf_eq, bsign]
  rcases sgn_eq_one_or p (C.word j) with h | h <;> simp [h]

/-- Pushing a matrix through a product of factors. -/
lemma push_list {X : QOp n} : ∀ (k : ℕ) (f g : Fin k → QOp n), (∀ i, X * f i = g i * X) →
    X * (List.ofFn f).prod = (List.ofFn g).prod * X
  | 0, f, g, _ => by simp
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← Matrix.mul_assoc, h 0,
      Matrix.mul_assoc, push_list k _ _ (fun i => h i.succ), Matrix.mul_assoc]

lemma pauli_synProj (p : PauliWord n) (s : Fin C.m → Bool) :
    pauliOp p * C.synProj s =
      C.synProj (fun j => xor (s j) (C.syndromeOf p j)) * pauliOp p := by
  unfold StabilizerCode.synProj
  apply push_list
  intro j
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pauli_gen_comm, smul_smul, sgn_eq_bsign]
  have key : ∀ b1 b2 : Bool, (if b1 = true then (-1 : ℂ) else 1) * bsign b2 =
      (if (xor b1 b2) = true then (-1 : ℂ) else 1) := by
    intro b1 b2; cases b1 <;> cases b2 <;> simp [bsign]
  rw [key]

/-- The `j`-th factor `½(1 + (−1)^{t_j} g_j)` of `Π_t`. -/
noncomputable def fac (t : Fin C.m → Bool) (j : Fin C.m) : QOp n :=
  (1 / 2 : ℂ) • (1 + (if t j then (-1 : ℂ) else 1) • C.gen j)

lemma synProj_eq (t : Fin C.m → Bool) : C.synProj t = (List.ofFn (fac C t)).prod := rfl

section comm

variable (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i)
include hcomm

lemma gen_comm_fac (t : Fin C.m → Bool) (i j : Fin C.m) : Commute (C.gen i) (fac C t j) := by
  unfold fac
  refine Commute.smul_right ?_ _
  refine Commute.add_right (Commute.one_right _) ?_
  exact Commute.smul_right (hcomm i j) _

lemma fac_comm (t t' : Fin C.m → Bool) (i j : Fin C.m) : Commute (fac C t i) (fac C t' j) := by
  unfold fac
  refine Commute.smul_left ?_ _
  refine Commute.add_left (Commute.one_left _) ?_
  refine Commute.smul_left ?_ _
  exact gen_comm_fac C hcomm t' i j

lemma gen_comm_synProj (t : Fin C.m → Bool) (j : Fin C.m) : Commute (C.gen j) (C.synProj t) := by
  rw [synProj_eq]
  apply Commute.list_prod_right
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact gen_comm_fac C hcomm t j i

lemma gen_mul_synProj (t : Fin C.m → Bool) (j : Fin C.m) :
    C.gen j * C.synProj t = bsign (t j) • C.synProj t := by
  rw [synProj_eq]
  have hmem : fac C t j ∈ List.ofFn (fac C t) := List.mem_ofFn.mpr ⟨j, rfl⟩
  have hperm := List.perm_cons_erase hmem
  have hpw : (List.ofFn (fac C t)).Pairwise Commute := by
    rw [List.pairwise_ofFn]
    intro i k _
    exact fac_comm C hcomm t t i k
  rw [hperm.prod_eq' hpw, List.prod_cons, ← Matrix.mul_assoc, ← Matrix.smul_mul]
  congr 1
  unfold fac bsign
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, gen_sq]
  split_ifs <;> module

lemma synProj_mul_codeProj (t : Fin C.m → Bool) (ht : t ≠ fun _ => false) :
    C.synProj t * C.codeProj = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, t j = true := by
    by_contra h
    push_neg at h
    exact ht (funext fun j => by simpa using h j)
  have h1 : C.gen j * (C.synProj t * C.codeProj) = -(C.synProj t * C.codeProj) := by
    rw [← Matrix.mul_assoc, gen_mul_synProj C hcomm, hj, Matrix.smul_mul, bsign, if_pos rfl,
      neg_one_smul]
  have h2 : C.gen j * (C.synProj t * C.codeProj) = C.synProj t * C.codeProj := by
    rw [← Matrix.mul_assoc, (gen_comm_synProj C hcomm t j).eq, Matrix.mul_assoc]
    unfold StabilizerCode.codeProj
    rw [gen_mul_synProj C hcomm, bsign, if_neg (by simp), one_smul]
  rw [h2] at h1
  have : (2 : ℂ) • (C.synProj t * C.codeProj) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h1]; abel
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

lemma codeProj_mul_gen (j : Fin C.m) : C.codeProj * C.gen j = C.codeProj := by
  unfold StabilizerCode.codeProj
  rw [← (gen_comm_synProj C hcomm _ j).eq]
  rw [gen_mul_synProj C hcomm, bsign, if_neg (by simp), one_smul]

lemma codeProj_idem : C.codeProj * C.codeProj = C.codeProj := by
  have hfac : ∀ j, C.codeProj * fac C (fun _ => false) j = C.codeProj := by
    intro j
    unfold fac
    rw [if_neg (by simp), one_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      codeProj_mul_gen C hcomm]
    module
  have key : ∀ (k : ℕ) (f : Fin k → QOp n), (∀ i, C.codeProj * f i = C.codeProj) →
      C.codeProj * (List.ofFn f).prod = C.codeProj := by
    intro k
    induction k with
    | zero => intro f _; simp
    | succ k ih =>
      intro f hf
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc, hf 0]
      exact ih _ (fun i => hf i.succ)
  conv_lhs => rw [StabilizerCode.codeProj, synProj_eq]
  exact key _ _ hfac

lemma synProj_mul_codeProj' (t : Fin C.m → Bool) :
    C.synProj t * C.codeProj = if t = (fun _ => false) then C.codeProj else 0 := by
  split_ifs with ht
  · rw [ht]; exact codeProj_idem C hcomm
  · exact synProj_mul_codeProj C hcomm t ht

end comm

end syndrome

/-! ### Components of the check graph -/

section components

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : Finset V)

/-- The component of `i` in `G[R]`. -/
noncomputable def compOf (i : V) (hi : i ∈ R) : Finset V := by
  classical
  exact R.filter fun j => ∃ hj : j ∈ R,
    (G.induce (R : Set V)).Reachable ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩

variable {G R}

lemma mem_compOf {i : V} {hi : i ∈ R} {j : V} :
    j ∈ compOf G R i hi ↔ ∃ hj : j ∈ R,
      (G.induce (R : Set V)).Reachable ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ := by
  classical
  unfold compOf
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hj, h⟩; exact ⟨hj, hj, h⟩

lemma self_mem_compOf {i : V} (hi : i ∈ R) : i ∈ compOf G R i hi :=
  mem_compOf.mpr ⟨hi, SimpleGraph.Reachable.refl _⟩

lemma compOf_subset {i : V} (hi : i ∈ R) : compOf G R i hi ⊆ R := by
  intro j hj
  exact (mem_compOf.mp hj).1

lemma compOf_sep {i : V} (hi : i ∈ R) {x y : V} (hx : x ∈ compOf G R i hi) (hy : y ∈ R)
    (hyK : y ∉ compOf G R i hi) : ¬ G.Adj x y := by
  intro hadj
  apply hyK
  obtain ⟨hxR, hreach⟩ := mem_compOf.mp hx
  refine mem_compOf.mpr ⟨hy, hreach.trans ?_⟩
  apply SimpleGraph.Adj.reachable
  rw [SimpleGraph.induce_adj]
  exact hadj

lemma compOf_connected {i : V} (hi : i ∈ R) :
    IsConnectedSet G (compOf G R i hi) := by
  classical
  set K := compOf G R i hi with hK
  have hiK : i ∈ K := self_mem_compOf hi
  -- every vertex of `K` is reachable from `i` inside `G[K]`
  have key : ∀ w : (R : Set V),
      Relation.ReflTransGen (G.induce (R : Set V)).Adj ⟨i, by simpa using hi⟩ w →
        ∃ hw : w.1 ∈ K, (G.induce (K : Set V)).Reachable ⟨i, by simpa using hiK⟩
          ⟨w.1, by simpa using hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨hiK, SimpleGraph.Reachable.refl _⟩
    | tail hab hbc ih =>
      rename_i b c
      obtain ⟨hbK, hreach⟩ := ih
      have hcK : c.1 ∈ K := by
        refine mem_compOf.mpr ⟨by simpa using c.2, ?_⟩
        exact (SimpleGraph.reachable_iff_reflTransGen _ _).mpr (hab.tail hbc)
      refine ⟨hcK, hreach.trans (SimpleGraph.Adj.reachable ?_)⟩
      rw [SimpleGraph.induce_adj]
      rw [SimpleGraph.induce_adj] at hbc
      exact hbc
  unfold IsConnectedSet
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨i, by simpa using hiK⟩⟩⟩
  intro u v
  have hu : ∀ u : (K : Set V), (G.induce (K : Set V)).Reachable
      ⟨i, by simpa using hiK⟩ u := by
    intro u
    obtain ⟨huR, hreach⟩ := mem_compOf.mp (show u.1 ∈ K by simpa using u.2)
    obtain ⟨_, h⟩ := key ⟨u.1, by simpa using huR⟩
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hreach)
    exact h
  exact (hu u).symm.trans (hu v)

lemma compOf_isComponent {i : V} (hi : i ∈ R) : IsComponentOf G R (compOf G R i hi) :=
  ⟨compOf_subset hi, compOf_connected hi, fun x hx y hy hyK => compOf_sep hi hx hy hyK⟩

end components

/-! ### Splitting a Pauli word along a set of qubits -/

section split

variable {n : ℕ}

/-- The part of `E` on `K`. -/
def onSet (E : PauliWord n) (K : Finset (Fin n)) : PauliWord n := fun q => if q ∈ K then E q else 0

/-- The part of `E` off `K`. -/
def offSet (E : PauliWord n) (K : Finset (Fin n)) : PauliWord n := fun q => if q ∈ K then 0 else E q

lemma pauliOp_split (E : PauliWord n) (K : Finset (Fin n)) :
    pauliOp E = pauliOp (onSet E K) * pauliOp (offSet E K) := by
  rw [pauliOp_mul]
  have h1 : ∀ i, ph (onSet E K i) (offSet E K i) = 1 := by
    intro i; unfold onSet offSet
    split_ifs
    · exact ph_zero_right _
    · exact ph_zero_left _
  have h2 : (fun i => pxor (onSet E K i) (offSet E K i)) = E := by
    funext i; unfold onSet offSet
    split_ifs
    · exact pxor_zero_right _
    · exact pxor_zero_left _
  simp only [h1, Finset.prod_const_one, one_smul, h2]

lemma sgn_split (E w : PauliWord n) (K : Finset (Fin n)) :
    sgn E w = sgn (onSet E K) w * sgn (offSet E K) w := by
  unfold sgn
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold onSet offSet
  split_ifs
  · rw [eps_zero_left, mul_one]
  · rw [eps_zero_left, one_mul]

lemma pauliOp_zero_word : pauliOp (fun _ : Fin n => (0 : Fin 4)) = 1 := by
  rw [pauliOp_eq_tens, ← tens_one]
  congr 1; funext i; exact sigma_zero

lemma mem_pauliSupp (p : PauliWord n) (q : Fin n) : q ∈ pauliSupp p ↔ p q ≠ 0 := by
  unfold pauliSupp
  rw [Finset.mem_filter]
  simp

lemma pauliSupp_onSet (E : PauliWord n) (K : Finset (Fin n)) : pauliSupp (onSet E K) ⊆ K := by
  intro q hq
  rw [mem_pauliSupp] at hq
  by_contra h
  exact hq (by simp [onSet, h])

lemma pauliSupp_offSet (E : PauliWord n) (K : Finset (Fin n)) :
    pauliSupp (offSet E K) ⊆ pauliSupp E \ K := by
  intro q hq
  rw [mem_pauliSupp] at hq
  rw [Finset.mem_sdiff, mem_pauliSupp]
  by_cases h : q ∈ K
  · exact absurd (by simp [offSet, h]) hq
  · refine ⟨?_, h⟩
    simpa [offSet, h] using hq

end split

/-! ### Pauli words with trivial syndrome supported on sub-distance clusters -/

section scalar

variable {n : ℕ} (C : StabilizerCode n)

lemma syndrome_zero_iff (p : PauliWord n) :
    C.syndromeOf p = (fun _ => false) ↔ ∀ j, sgn p (C.word j) = 1 := by
  constructor
  · intro h j
    have := sgn_eq_bsign C p j
    rw [h] at this
    simpa [bsign] using this
  · intro h
    funext j
    rw [syndromeOf_eq, h j]
    simp only [decide_eq_false_iff_not]
    norm_num

lemma codeProj_comm_of_syn (q : PauliWord n) (hq : C.syndromeOf q = fun _ => false) :
    C.codeProj * pauliOp q = pauliOp q * C.codeProj := by
  have h := pauli_synProj C q (fun _ => false)
  have hx : (fun j => xor false (C.syndromeOf q j)) = fun _ => false := by
    funext j; rw [hq]; rfl
  rw [hx] at h
  exact h.symm

lemma codeProj_pauli_codeProj (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i)
    (q : PauliWord n) :
    C.codeProj * pauliOp q * C.codeProj =
      if C.syndromeOf q = (fun _ => false) then pauliOp q * C.codeProj else 0 := by
  have h := pauli_synProj C q (C.syndromeOf q)
  have hx : (fun j => xor (C.syndromeOf q j) (C.syndromeOf q j)) = fun _ => false := by
    funext j; simp
  rw [hx] at h
  have e : C.codeProj * pauliOp q = pauliOp q * C.synProj (C.syndromeOf q) := by
    unfold StabilizerCode.codeProj; rw [h]
  rw [e, Matrix.mul_assoc, synProj_mul_codeProj' C hcomm]
  split_ifs <;> simp

lemma scalar_aux (hC : C.IsValid) {d : ℕ} (hd : C.DistanceAtLeast d) {R : Finset (Fin n)}
    (hR : AllComponentsSmall C.checkGraph R d) :
    ∀ (N : ℕ) (E : PauliWord n), (pauliSupp E).card ≤ N → pauliSupp E ⊆ R →
      C.syndromeOf E = (fun _ => false) →
      ∃ μ : ℂ, C.codeProj * pauliOp E * C.codeProj = μ • C.codeProj := by
  obtain ⟨hcomm, hVV, hVV'⟩ := hC
  have hzero : ∀ E : PauliWord n, pauliSupp E = ∅ →
      ∃ μ : ℂ, C.codeProj * pauliOp E * C.codeProj = μ • C.codeProj := by
    intro E hempty
    have hE : E = fun _ => 0 := by
      funext q
      by_contra h
      have : q ∈ pauliSupp E := (mem_pauliSupp E q).mpr h
      rw [hempty] at this
      simp at this
    refine ⟨1, ?_⟩
    rw [hE, pauliOp_zero_word, Matrix.mul_one, codeProj_idem C hcomm, one_smul]
  intro N
  induction N with
  | zero =>
    intro E hcard _ _
    exact hzero E (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
  | succ N ih =>
    intro E hcard hER hsyn
    by_cases hempty : pauliSupp E = ∅
    · exact hzero E hempty
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hiR : i ∈ R := hER hi
    set K := compOf C.checkGraph R i hiR with hK
    have hKcard : K.card < d := hR K (compOf_isComponent hiR)
    -- a generator does not meet both `K` and `R \ K`
    have hstr : ∀ j, (∀ q ∈ K, C.word j q = 0) ∨ (∀ q ∈ R, q ∉ K → C.word j q = 0) := by
      intro j
      by_contra hcon
      push_neg at hcon
      obtain ⟨⟨x, hxK, hx⟩, ⟨y, hyR, hyK, hy⟩⟩ := hcon
      apply compOf_sep hiR hxK hyR hyK
      rw [StabilizerCode.checkGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun hxy => hyK (hxy ▸ hxK), Or.inl ⟨j, (mem_pauliSupp _ _).mpr hx,
        (mem_pauliSupp _ _).mpr hy⟩⟩
    have hsgnE : ∀ j, sgn E (C.word j) = 1 := (syndrome_zero_iff C E).mp hsyn
    have hsynK : C.syndromeOf (onSet E K) = fun _ => false := by
      rw [syndrome_zero_iff]
      intro j
      rcases hstr j with h | h
      · unfold sgn
        refine Finset.prod_eq_one fun q _ => ?_
        unfold onSet
        split_ifs with hq
        · rw [h q hq, eps_zero_right]
        · exact eps_zero_left _
      · have h1 : sgn (offSet E K) (C.word j) = 1 := by
          unfold sgn
          refine Finset.prod_eq_one fun q _ => ?_
          unfold offSet
          split_ifs with hq
          · exact eps_zero_left _
          · by_cases hqR : q ∈ R
            · rw [h q hqR hq, eps_zero_right]
            · have : E q = 0 := by
                by_contra hE0
                exact hqR (hER ((mem_pauliSupp E q).mpr hE0))
              rw [this, eps_zero_left]
        have := sgn_split E (C.word j) K
        rw [hsgnE j, h1, mul_one] at this
        exact this.symm
    have hsynOff : C.syndromeOf (offSet E K) = fun _ => false := by
      rw [syndrome_zero_iff]
      intro j
      have h1 := (syndrome_zero_iff C _).mp hsynK j
      have := sgn_split E (C.word j) K
      rw [hsgnE j, h1, one_mul] at this
      exact this.symm
    -- the piece on `K` acts on the code space as a scalar
    obtain ⟨c, hc⟩ := hd (onSet E K)
      (lt_of_le_of_lt (Finset.card_le_card (pauliSupp_onSet E K)) hKcard) hsynK
    have hcK : C.codeProj * pauliOp (onSet E K) * C.codeProj = c • C.codeProj := by
      rw [← hVV']
      calc C.V * C.Vᴴ * pauliOp (onSet E K) * (C.V * C.Vᴴ)
          = C.V * (C.Vᴴ * pauliOp (onSet E K) * C.V) * C.Vᴴ := by simp only [Matrix.mul_assoc]
        _ = c • (C.V * C.Vᴴ) := by
            rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    -- the rest, by induction
    have hcardOff : (pauliSupp (offSet E K)).card ≤ N := by
      have hsub : pauliSupp (offSet E K) ⊂ pauliSupp E := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨fun q hq => (Finset.mem_sdiff.mp (pauliSupp_offSet E K hq)).1, ?_⟩
        intro heq
        have : i ∈ pauliSupp (offSet E K) := heq ▸ hi
        exact (Finset.mem_sdiff.mp (pauliSupp_offSet E K this)).2 (self_mem_compOf hiR)
      have := Finset.card_lt_card hsub
      omega
    obtain ⟨μ', hμ'⟩ := ih (offSet E K) hcardOff
      (fun q hq => hER (Finset.mem_sdiff.mp (pauliSupp_offSet E K hq)).1) hsynOff
    have hcommK := codeProj_comm_of_syn C (onSet E K) hsynK
    refine ⟨c * μ', ?_⟩
    rw [pauliOp_split E K]
    calc C.codeProj * (pauliOp (onSet E K) * pauliOp (offSet E K)) * C.codeProj
        = pauliOp (onSet E K) * (C.codeProj * pauliOp (offSet E K) * C.codeProj) := by
          rw [← Matrix.mul_assoc, hcommK]; simp only [Matrix.mul_assoc]
      _ = μ' • (pauliOp (onSet E K) * C.codeProj) := by rw [hμ', Matrix.mul_smul]
      _ = μ' • (C.codeProj * pauliOp (onSet E K) * C.codeProj) := by
          rw [hcommK, Matrix.mul_assoc, codeProj_idem C hcomm]
      _ = (c * μ') • C.codeProj := by rw [hcK, smul_smul, mul_comm]

end scalar

/-! ### Operators supported on `R` are spanned by Pauli words supported on `R` -/

section span

variable {n : ℕ}

/-- Pauli coefficients of a `2 × 2` matrix. -/
noncomputable def coefQ (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2, Complex.I * (M 0 1 - M 1 0) / 2,
    (M 0 0 - M 1 1) / 2]

lemma sigma_expand (M : Matrix (Fin 2) (Fin 2) ℂ) : M = ∑ a : Fin 4, coefQ M a • sigma a := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [sigma, coefQ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma coefQ_one (a : Fin 4) : coefQ 1 a = if a = 0 then 1 else 0 := by
  fin_cases a <;> simp [coefQ]

lemma tens_expand (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens M = ∑ p : PauliWord n, (∏ i, coefQ (M i) (p i)) • pauliOp p := by
  ext x y
  have h : ∀ i, M i (x i) (y i) = ∑ a : Fin 4, coefQ (M i) a * sigma a (x i) (y i) := by
    intro i
    conv_lhs => rw [sigma_expand (M i)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [tens, Matrix.of_apply, h, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    pauliOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib]

/-- The Pauli operators supported on `R`. -/
def pauliSet (R : Finset (Fin n)) : Set (QOp n) :=
  {M | ∃ p : PauliWord n, pauliSupp p ⊆ R ∧ M = pauliOp p}

/-- The qubit-wise factors of a matrix unit on `R`. -/
noncomputable def unitFac (R : Finset (Fin n)) (u v : ↥R → Fin 2) (i : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if h : i ∈ R then Matrix.single (u ⟨i, h⟩) (v ⟨i, h⟩) 1 else 1

lemma tens_unitFac_mem (R : Finset (Fin n)) (u v : ↥R → Fin 2) :
    tens (unitFac R u v) ∈ Submodule.span ℂ (pauliSet R) := by
  rw [tens_expand]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : pauliSupp p ⊆ R
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  · obtain ⟨i, hi, hiR⟩ := Finset.not_subset.mp hp
    have h0 : ∏ i, coefQ (unitFac R u v i) (p i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [unitFac, dif_neg hiR, coefQ_one, if_neg ((mem_pauliSupp p i).mp hi)]
    rw [h0, zero_smul]
    exact Submodule.zero_mem _

lemma prod_unitFac (R : Finset (Fin n)) (u v : ↥R → Fin 2) (x y : Qb n) :
    ∏ i, unitFac R u v i (x i) (y i) =
      if u = restr R x ∧ v = restr R y ∧ (∀ i, i ∉ R → x i = y i) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hu, hv, hxy⟩ := h
    refine Finset.prod_eq_one fun i _ => ?_
    unfold unitFac
    split_ifs with hi
    · have h1 : u ⟨i, hi⟩ = x i := by rw [hu]; rfl
      have h2 : v ⟨i, hi⟩ = y i := by rw [hv]; rfl
      simp [Matrix.single_apply, h1, h2]
    · simp [Matrix.one_apply, hxy i hi]
  · simp only [not_and_or] at h
    rcases h with hu | hv | hxy
    · obtain ⟨⟨i, hi⟩, hne⟩ := Function.ne_iff.mp hu
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [unitFac, dif_pos hi, Matrix.single_apply]
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hne h1
    · obtain ⟨⟨i, hi⟩, hne⟩ := Function.ne_iff.mp hv
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [unitFac, dif_pos hi, Matrix.single_apply]
      rw [if_neg]
      rintro ⟨-, h2⟩
      exact hne h2
    · push_neg at hxy
      obtain ⟨i, hiR, hne⟩ := hxy
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [unitFac, dif_neg hiR, Matrix.one_apply, if_neg hne]

lemma supported_mem_span {O : QOp n} {R : Finset (Fin n)} (hO : SupportedOn O R) :
    O ∈ Submodule.span ℂ (pauliSet R) := by
  obtain ⟨f, hf⟩ := hO
  have hO : O = ∑ u : ↥R → Fin 2, ∑ v : ↥R → Fin 2, f u v • tens (unitFac R u v) := by
    ext x y
    rw [hf]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tens, Matrix.of_apply,
      prod_unitFac, mul_ite, mul_one, mul_zero]
    by_cases hxy : ∀ i, i ∉ R → x i = y i
    · rw [if_pos hxy]
      rw [Finset.sum_eq_single (restr R x)]
      · rw [Finset.sum_eq_single (restr R y)]
        · rw [if_pos ⟨rfl, rfl, hxy⟩]
        · intro v _ hv
          rw [if_neg]
          rintro ⟨-, h2, -⟩
          exact hv h2
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [if_neg]
        rintro ⟨h1, -, -⟩
        exact hu h1
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hxy]
      symm
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      rw [if_neg]
      rintro ⟨-, -, h3⟩
      exact hxy h3
  rw [hO]
  exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ =>
    Submodule.smul_mem _ _ (tens_unitFac_mem R u v)

end span

end CQAux39

namespace CQAux39

lemma lemma8_span {n : ℕ} (C : StabilizerCode n) (hC : C.IsValid) (d : ℕ)
    (hd : C.DistanceAtLeast d) (R : Finset (Fin n)) (hR : AllComponentsSmall C.checkGraph R d)
    (O₁ O₂ : QOp n) (h₁ : O₁ ∈ Submodule.span ℂ (pauliSet R))
    (h₂ : O₂ ∈ Submodule.span ℂ (pauliSet R)) (s : C.Syn) :
    ∃ μ : ℂ, C.codeProj * O₂ᴴ * C.proj s * O₁ * C.codeProj = μ • C.codeProj := by
  have hcomm := hC.1
  -- the statement for Pauli words supported on `R`
  have hpauli : ∀ p₁ p₂ : PauliWord n, pauliSupp p₁ ⊆ R → pauliSupp p₂ ⊆ R →
      ∃ μ : ℂ, C.codeProj * (pauliOp p₂)ᴴ * C.proj s * pauliOp p₁ * C.codeProj =
        μ • C.codeProj := by
    intro p₁ p₂ hp₁ hp₂
    set t : Fin C.m → Bool := fun j => xor (s.1 j) (C.syndromeOf p₁ j) with ht
    have hpush : C.synProj s.1 * pauliOp p₁ = pauliOp p₁ * C.synProj t := by
      rw [pauli_synProj C p₁ t]
      congr 2
      funext j
      simp [ht]
    have e1 : C.codeProj * (pauliOp p₂)ᴴ * C.proj s * pauliOp p₁ * C.codeProj =
        C.codeProj * (pauliOp p₂ * pauliOp p₁) * (C.synProj t * C.codeProj) := by
      rw [pauliOp_conjTranspose, StabilizerCode.proj, Matrix.mul_assoc _ (C.synProj s.1), hpush]
      simp only [Matrix.mul_assoc]
    rw [e1, synProj_mul_codeProj' C hcomm]
    split_ifs with htz
    · rw [pauliOp_mul, Matrix.mul_smul, Matrix.smul_mul]
      set q : PauliWord n := fun i => pxor (p₂ i) (p₁ i) with hq
      have hqR : pauliSupp q ⊆ R := by
        intro i hi
        rw [mem_pauliSupp] at hi
        by_contra hiR
        have h1 : p₁ i = 0 := by
          by_contra h; exact hiR (hp₁ ((mem_pauliSupp _ _).mpr h))
        have h2 : p₂ i = 0 := by
          by_contra h; exact hiR (hp₂ ((mem_pauliSupp _ _).mpr h))
        apply hi
        simp only [hq, h1, h2]
        rfl
      rw [codeProj_pauli_codeProj C hcomm q]
      split_ifs with hsq
      · obtain ⟨μ, hμ⟩ := scalar_aux C hC hd hR _ q le_rfl hqR hsq
        refine ⟨(∏ i, ph (p₂ i) (p₁ i)) * μ, ?_⟩
        have hqP : pauliOp q * C.codeProj = μ • C.codeProj := by
          rw [← hμ, codeProj_comm_of_syn C q hsq, Matrix.mul_assoc, codeProj_idem C hcomm]
        rw [hqP, smul_smul]
      · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  -- extend linearly in `O₁`
  have hspan₁ : ∀ p₂ : PauliWord n, pauliSupp p₂ ⊆ R → ∀ O ∈ Submodule.span ℂ (pauliSet R),
      ∃ μ : ℂ, C.codeProj * (pauliOp p₂)ᴴ * C.proj s * O * C.codeProj = μ • C.codeProj := by
    intro p₂ hp₂ O hO
    induction hO using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p₁, hp₁, rfl⟩ := hx
      exact hpauli p₁ p₂ hp₁ hp₂
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨μ, hμ⟩ := hx
      obtain ⟨ν, hν⟩ := hy
      refine ⟨μ + ν, ?_⟩
      rw [Matrix.mul_add, Matrix.add_mul, hμ, hν, add_smul]
    | smul a x _ hx =>
      obtain ⟨μ, hμ⟩ := hx
      refine ⟨a * μ, ?_⟩
      rw [Matrix.mul_smul, Matrix.smul_mul, hμ, smul_smul]
  have hO₁ := h₁
  -- extend in `O₂`
  have hspan₂ : ∀ O ∈ Submodule.span ℂ (pauliSet R),
      ∃ μ : ℂ, C.codeProj * Oᴴ * C.proj s * O₁ * C.codeProj = μ • C.codeProj := by
    intro O hO
    induction hO using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p₂, hp₂, rfl⟩ := hx
      exact hspan₁ p₂ hp₂ O₁ hO₁
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨μ, hμ⟩ := hx
      obtain ⟨ν, hν⟩ := hy
      refine ⟨μ + ν, ?_⟩
      rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.add_mul, hμ, hν, add_smul]
    | smul a x _ hx =>
      obtain ⟨μ, hμ⟩ := hx
      refine ⟨star a * μ, ?_⟩
      rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, hμ, smul_smul]
  exact hspan₂ O₂ h₂

/-! ### The span of the Pauli words on `S` is a closed subalgebra -/

section subalg

variable {n : ℕ}

lemma pauliSet_mono {S T : Finset (Fin n)} (h : S ⊆ T) :
    Submodule.span ℂ (pauliSet S) ≤ Submodule.span ℂ (pauliSet T) :=
  Submodule.span_mono fun _ ⟨p, hp, e⟩ => ⟨p, hp.trans h, e⟩

lemma one_mem_pauliSpan (S : Finset (Fin n)) : (1 : QOp n) ∈ Submodule.span ℂ (pauliSet S) := by
  refine Submodule.subset_span ⟨fun _ => 0, ?_, pauliOp_zero_word.symm⟩
  intro q hq
  rw [mem_pauliSupp] at hq
  exact absurd rfl hq

lemma mul_mem_pauliSpan {S : Finset (Fin n)} {A B : QOp n}
    (hA : A ∈ Submodule.span ℂ (pauliSet S)) (hB : B ∈ Submodule.span ℂ (pauliSet S)) :
    A * B ∈ Submodule.span ℂ (pauliSet S) := by
  have hgen : ∀ p q : PauliWord n, pauliSupp p ⊆ S → pauliSupp q ⊆ S →
      pauliOp p * pauliOp q ∈ Submodule.span ℂ (pauliSet S) := by
    intro p q hp hq
    rw [pauliOp_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    intro i hi
    rw [mem_pauliSupp] at hi
    by_contra hiS
    have h1 : p i = 0 := by
      by_contra h; exact hiS (hp ((mem_pauliSupp _ _).mpr h))
    have h2 : q i = 0 := by
      by_contra h; exact hiS (hq ((mem_pauliSupp _ _).mpr h))
    apply hi
    simp only [h1, h2]
    rfl
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    induction hB using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, hq, rfl⟩ := hy
      exact hgen p q hp hq
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hy
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

/-- The subalgebra spanned by the Pauli words supported on `S`. -/
noncomputable def pauliSubalg (S : Finset (Fin n)) : Subalgebra ℂ (QOp n) :=
  (Submodule.span ℂ (pauliSet S)).toSubalgebra (one_mem_pauliSpan S)
    (fun _ _ hx hy => mul_mem_pauliSpan hx hy)

lemma exp_mem_pauliSpan {S : Finset (Fin n)} {A : QOp n}
    (hA : A ∈ Submodule.span ℂ (pauliSet S)) :
    NormedSpace.exp A ∈ Submodule.span ℂ (pauliSet S) := by
  have hclosed : IsClosed ((pauliSubalg S : Subalgebra ℂ (QOp n)) : Set (QOp n)) :=
    Submodule.closed_of_finiteDimensional (Submodule.span ℂ (pauliSet S))
  exact NormedSpace.exp_mem (R := ℂ) hclosed hA

end subalg

/-! ### Error maps as sums of conjugations by operators supported on `S_B` -/

section goodmap

variable {n : ℕ}

/-- `Φ = Σ_k c_k Ad_{O_k}` with every `O_k` in the span of the Pauli words on `S`. -/
def GoodMap (S : Finset (Fin n)) (Φ : Map (Qb n) (Qb n)) : Prop :=
  ∃ L : List (ℂ × QOp n), (∀ p ∈ L, p.2 ∈ Submodule.span ℂ (pauliSet S)) ∧
    ∀ Y, Φ Y = (L.map fun p => p.1 • (p.2 * Y * p.2ᴴ)).sum

lemma goodMap_id (S : Finset (Fin n)) : GoodMap S id := by
  refine ⟨[(1, 1)], ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact one_mem_pauliSpan S
  · intro Y; simp

lemma conj_list_sum (u Y : QOp n) : ∀ L : List (ℂ × QOp n),
    u * (L.map fun p => p.1 • (p.2 * Y * p.2ᴴ)).sum * uᴴ =
      (L.map fun p => p.1 • ((u * p.2) * Y * (u * p.2)ᴴ)).sum
  | [] => by simp
  | p :: L => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Matrix.mul_add,
      Matrix.add_mul, conj_list_sum u Y L, Matrix.conjTranspose_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]

lemma goodMap_F {S : Finset (Fin n)} {u : QOp n} (hu : u ∈ Submodule.span ℂ (pauliSet S))
    {Φ : Map (Qb n) (Qb n)} (hΦ : GoodMap S Φ) : GoodMap S ((Ad u - id) ∘ Φ) := by
  obtain ⟨L, hL, hΦL⟩ := hΦ
  refine ⟨L.map (fun p => (p.1, u * p.2)) ++ L.map (fun p => (-p.1, p.2)), ?_, ?_⟩
  · intro p hp
    rw [List.mem_append, List.mem_map, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact mul_mem_pauliSpan hu (hL q hq)
    · exact hL q hq
  · intro Y
    simp only [Function.comp_apply, Pi.sub_apply, id, Ad, hΦL, conj_list_sum, List.map_append,
      List.sum_append, List.map_map]
    have hneg : ∀ L' : List (ℂ × QOp n),
        (L'.map ((fun p => p.1 • (p.2 * Y * p.2ᴴ)) ∘ fun p => (-p.1, p.2))).sum =
          -(L'.map fun p => p.1 • (p.2 * Y * p.2ᴴ)).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons q L' ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_add]
        simp [neg_smul]
    have hpos : (L.map ((fun p => p.1 • (p.2 * Y * p.2ᴴ)) ∘ fun p => (p.1, u * p.2))).sum =
        (L.map fun p => p.1 • (u * p.2 * Y * (u * p.2)ᴴ)).sum := rfl
    rw [hneg, hpos, sub_eq_add_neg]

end goodmap


/-! ### `F_B` is a good map on `S_B` -/

section circuit

variable {n D r : ℕ} (c : Circuit n D r)

lemma gate_mem (η : ℝ) (α : Loc c.size) :
    c.gate η α ∈ Submodule.span ℂ (pauliSet (c.supp α)) := by
  unfold Circuit.gate
  apply exp_mem_pauliSpan
  exact Submodule.smul_mem _ _ (supported_mem_span (c.gen_supported α))

lemma goodMap_foldl (η : ℝ) (S : Finset (Fin n)) :
    ∀ (L : List (Loc c.size)) (acc : Map (Qb n) (Qb n)),
      (∀ α ∈ L, c.supp α ⊆ S) → GoodMap S acc →
        GoodMap S (L.foldl (fun acc α => c.F η α ∘ acc) acc)
  | [], acc, _, h => h
  | α :: L, acc, hL, h => by
    rw [List.foldl_cons]
    refine goodMap_foldl η S L _ (fun β hβ => hL β (List.mem_cons_of_mem _ hβ)) ?_
    unfold Circuit.F
    exact goodMap_F (pauliSet_mono (hL α List.mem_cons_self) (gate_mem c η α)) h

lemma goodMap_FB (η : ℝ) (B : Finset (Loc c.size)) : GoodMap (c.suppSet B) (c.FB η B) := by
  unfold Circuit.FB Circuit.ordComp
  refine goodMap_foldl c η _ _ _ ?_ (goodMap_id _)
  intro α hα
  rw [List.mem_filter] at hα
  have hαB : α ∈ B := by simpa using hα.2
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨α, hαB, hx⟩

/-- Every component of `Γ[S_B]` is covered by the supports of one component of `H[B]`, hence has
fewer than `d` vertices when the components of `H[B]` have fewer than `⌈d/r⌉` locations. -/
lemma comp_small (hr : 1 ≤ r) (Γ : SimpleGraph (Fin n)) (B : Finset (Loc c.size)) (d : ℕ)
    (hB : AllComponentsSmall (c.interactionGraph Γ) B ⌈(d : ℝ) / r⌉₊) :
    AllComponentsSmall Γ (c.suppSet B) d := by
  classical
  intro K' hK'
  obtain ⟨hK'sub, hK'conn, -⟩ := hK'
  obtain ⟨⟨x, hxK'⟩⟩ := hK'conn.nonempty
  have hxK'' : x ∈ K' := by simpa using hxK'
  obtain ⟨α, hαB, hxα⟩ := Finset.mem_biUnion.mp (hK'sub hxK'')
  set K := compOf (c.interactionGraph Γ) B α hαB with hK
  have hKcard : K.card < ⌈(d : ℝ) / r⌉₊ := hB K (compOf_isComponent hαB)
  -- every vertex of `K'` lies in the support of a location of `K`
  have hcover : ∀ y : (K' : Set (Fin n)),
      Relation.ReflTransGen (Γ.induce (K' : Set (Fin n))).Adj ⟨x, hxK'⟩ y →
        ∃ β ∈ K, y.1 ∈ c.supp β := by
    intro y hy
    induction hy with
    | refl => exact ⟨α, self_mem_compOf hαB, hxα⟩
    | tail hab hbc ih =>
      rename_i b c'
      obtain ⟨β, hβK, hbβ⟩ := ih
      have hc'K' : c'.1 ∈ K' := by simpa using c'.2
      obtain ⟨β', hβ'B, hcβ'⟩ := Finset.mem_biUnion.mp (hK'sub hc'K')
      refine ⟨β', ?_, hcβ'⟩
      by_cases hββ' : β = β'
      · rw [← hββ']; exact hβK
      · by_contra hβ'K
        apply compOf_sep hαB hβK hβ'B hβ'K
        rw [Circuit.interactionGraph, SimpleGraph.fromRel_adj]
        refine ⟨hββ', Or.inl ⟨b.1, hbβ, c'.1, hcβ', Or.inr ?_⟩⟩
        rw [SimpleGraph.induce_adj] at hbc
        exact hbc
  have hsub : K' ⊆ c.suppSet K := by
    intro y hy
    have hreach := hK'conn.preconnected ⟨x, hxK'⟩ ⟨y, by simpa using hy⟩
    obtain ⟨β, hβK, hyβ⟩ := hcover _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hreach)
    exact Finset.mem_biUnion.mpr ⟨β, hβK, hyβ⟩
  have hcard1 : K'.card ≤ K.card * r := by
    calc K'.card ≤ (c.suppSet K).card := Finset.card_le_card hsub
      _ ≤ ∑ β ∈ K, (c.supp β).card := Finset.card_biUnion_le
      _ ≤ ∑ _β ∈ K, r := Finset.sum_le_sum fun β _ => c.supp_card β
      _ = K.card * r := by rw [Finset.sum_const, smul_eq_mul]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hceil : (⌈(d : ℝ) / r⌉₊ : ℝ) < (d : ℝ) / r + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) hr'.le)
  have hK1 : (K.card : ℝ) + 1 ≤ ⌈(d : ℝ) / r⌉₊ := by exact_mod_cast hKcard
  have h2 : (K.card : ℝ) * r < d := by
    have : (K.card : ℝ) < (d : ℝ) / r := by linarith
    rwa [lt_div_iff₀ hr'] at this
  have h3 : K.card * r < d := by exact_mod_cast h2
  omega

end circuit

/-! ### The trace against syndrome projectors -/

section trace

variable {n : ℕ} (C : StabilizerCode n)

lemma trace_list_sum (A : QOp n) (Y : QOp n) : ∀ L : List (ℂ × QOp n),
    (A * (L.map fun p => p.1 • (p.2 * Y * p.2ᴴ)).sum).trace =
      (L.map fun p => p.1 * (A * (p.2 * Y * p.2ᴴ)).trace).sum
  | [] => by simp
  | p :: L => by
    rw [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.trace_add, trace_list_sum A Y L,
      List.map_cons, List.sum_cons, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

lemma trace_goodMap (hC : C.IsValid) {d : ℕ} (hd : C.DistanceAtLeast d) {S : Finset (Fin n)}
    (hS : AllComponentsSmall C.checkGraph S d) {Φ : Map (Qb n) (Qb n)} (hΦ : GoodMap S Φ) :
    ∃ μ : C.Syn → ℂ, ∀ (X : Matrix (Lq C.k) (Lq C.k) ℂ) (s : C.Syn),
      (C.proj s * Φ (C.V * X * C.Vᴴ)).trace = μ s * X.trace := by
  classical
  obtain ⟨L, hL, hΦL⟩ := hΦ
  obtain ⟨hcomm, hVV, hVV'⟩ := hC
  let lam : ℂ × QOp n → C.Syn → ℂ := fun p s =>
    if h : p.2 ∈ Submodule.span ℂ (pauliSet S) then
      Classical.choose (lemma8_span C ⟨hcomm, hVV, hVV'⟩ d hd S hS p.2 p.2 h h s) else 0
  have hlam : ∀ p ∈ L, ∀ s, C.codeProj * p.2ᴴ * C.proj s * p.2 * C.codeProj =
      lam p s • C.codeProj := by
    intro p hp s
    have h := hL p hp
    simp only [lam, dif_pos h]
    exact Classical.choose_spec (lemma8_span C ⟨hcomm, hVV, hVV'⟩ d hd S hS p.2 p.2 h h s)
  refine ⟨fun s => (L.map fun p => p.1 * lam p s).sum, ?_⟩
  intro X s
  rw [hΦL, trace_list_sum]
  have hterm : ∀ p ∈ L, (C.proj s * (p.2 * (C.V * X * C.Vᴴ) * p.2ᴴ)).trace =
      lam p s * X.trace := by
    intro p hp
    have hPV : C.codeProj * C.V = C.V := by
      rw [← hVV', Matrix.mul_assoc, hVV, Matrix.mul_one]
    have hVP : C.Vᴴ * C.codeProj = C.Vᴴ := by
      rw [← hVV', ← Matrix.mul_assoc, hVV, Matrix.one_mul]
    have hcore : C.Vᴴ * p.2ᴴ * C.proj s * p.2 * C.V = lam p s • (1 : Matrix (Lq C.k) (Lq C.k) ℂ) := by
      calc C.Vᴴ * p.2ᴴ * C.proj s * p.2 * C.V
          = C.Vᴴ * (C.codeProj * p.2ᴴ * C.proj s * p.2 * C.codeProj) * C.V := by
            have e : C.Vᴴ * (C.codeProj * p.2ᴴ * C.proj s * p.2 * C.codeProj) * C.V =
                (C.Vᴴ * C.codeProj) * p.2ᴴ * C.proj s * p.2 * (C.codeProj * C.V) := by
              simp only [Matrix.mul_assoc]
            rw [e, hVP, hPV]
        _ = lam p s • (C.Vᴴ * C.codeProj * C.V) := by
            rw [hlam p hp s, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = lam p s • 1 := by rw [hVP, hVV]
    calc (C.proj s * (p.2 * (C.V * X * C.Vᴴ) * p.2ᴴ)).trace
        = (C.Vᴴ * p.2ᴴ * C.proj s * p.2 * C.V * X).trace := by
          rw [show C.proj s * (p.2 * (C.V * X * C.Vᴴ) * p.2ᴴ) =
              (C.proj s * p.2 * C.V * X) * (C.Vᴴ * p.2ᴴ) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = lam p s * X.trace := by
          rw [hcore, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  show _ = (L.map fun p => p.1 * lam p s).sum * X.trace
  rw [← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [hterm p hp, mul_assoc]

end trace

end CQAux39

namespace CQAux39

section mw

variable {n : ℕ} (C : StabilizerCode n)

lemma eps_pxor (a b c : Fin 4) : eps (pxor a b) c = eps a c * eps b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [eps, pxor] <;> norm_num

lemma pxor_self_left (a b : Fin 4) : pxor a (pxor a b) = b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma sgn_pxor (p q w : PauliWord n) :
    sgn (fun i => pxor (p i) (q i)) w = sgn p w * sgn q w := by
  unfold sgn
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => eps_pxor _ _ _

lemma syndromeOf_pxor (p q : PauliWord n) (j : Fin C.m) :
    C.syndromeOf (fun i => pxor (p i) (q i)) j = xor (C.syndromeOf p j) (C.syndromeOf q j) := by
  have h1 := sgn_eq_bsign C (fun i => pxor (p i) (q i)) j
  rw [sgn_pxor, sgn_eq_bsign C p j, sgn_eq_bsign C q j] at h1
  rcases Bool.eq_false_or_eq_true (C.syndromeOf p j) with ha | ha <;>
  rcases Bool.eq_false_or_eq_true (C.syndromeOf q j) with hb | hb <;>
  rcases Bool.eq_false_or_eq_true (C.syndromeOf (fun i => pxor (p i) (q i)) j) with hc | hc <;>
  all_goals (simp [ha, hb, hc, bsign] at h1 ⊢ <;> norm_num at h1)

/-- The restriction of a syndrome-free word to a component has trivial syndrome. -/
lemma syn_onSet_zero {R K : Finset (Fin n)}
    (hsep : ∀ x ∈ K, ∀ y ∈ R, y ∉ K → ¬ C.checkGraph.Adj x y) {F : PauliWord n}
    (hFR : pauliSupp F ⊆ R) (hF : C.syndromeOf F = fun _ => false) :
    C.syndromeOf (onSet F K) = fun _ => false := by
  have hstr : ∀ j, (∀ q ∈ K, C.word j q = 0) ∨ (∀ q ∈ R, q ∉ K → C.word j q = 0) := by
    intro j
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨x, hxK, hx⟩, ⟨y, hyR, hyK, hy⟩⟩ := hcon
    apply hsep x hxK y hyR hyK
    rw [StabilizerCode.checkGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun hxy => hyK (hxy ▸ hxK), Or.inl ⟨j, (mem_pauliSupp _ _).mpr hx,
      (mem_pauliSupp _ _).mpr hy⟩⟩
  have hsgnF : ∀ j, sgn F (C.word j) = 1 := (syndrome_zero_iff C F).mp hF
  rw [syndrome_zero_iff]
  intro j
  rcases hstr j with h | h
  · unfold sgn
    refine Finset.prod_eq_one fun q _ => ?_
    unfold onSet
    split_ifs with hq
    · rw [h q hq, eps_zero_right]
    · exact eps_zero_left _
  · have h1 : sgn (offSet F K) (C.word j) = 1 := by
      unfold sgn
      refine Finset.prod_eq_one fun q _ => ?_
      unfold offSet
      split_ifs with hq
      · exact eps_zero_left _
      · by_cases hqR : q ∈ R
        · rw [h q hqR hq, eps_zero_right]
        · have : F q = 0 := by
            by_contra hF0
            exact hqR (hFR ((mem_pauliSupp F q).mpr hF0))
          rw [this, eps_zero_left]
    have := sgn_split F (C.word j) K
    rw [hsgnF j, h1, mul_one] at this
    exact this.symm

/-- **Minimum-weight half-covering.** If a word `E` supported on `S` has the syndrome `s` of the
minimum-weight correction `C_s`, every component `K` of `Γ[S ∪ supp C_s]` is at least half covered
by `S`. -/
lemma mw_half {Cs : C.Syn → PauliWord n} (hCs : C.IsMWCorrection Cs) (s : C.Syn)
    {S K : Finset (Fin n)} (hK : IsComponentOf C.checkGraph (S ∪ pauliSupp (Cs s)) K)
    {E : PauliWord n} (hES : pauliSupp E ⊆ S) (hEs : C.syndromeOf E = s.1) :
    K.card ≤ 2 * (K ∩ S).card := by
  classical
  set R := S ∪ pauliSupp (Cs s) with hR
  obtain ⟨hsynCs, hmin⟩ := hCs s
  set G : PauliWord n := fun i => pxor (Cs s i) (E i) with hG
  have hsynG : C.syndromeOf G = fun _ => false := by
    funext j
    rw [hG, syndromeOf_pxor, hsynCs, hEs]
    simp
  have hGR : pauliSupp G ⊆ R := by
    intro i hi
    rw [mem_pauliSupp] at hi
    by_contra hiR
    have h1 : Cs s i = 0 := by
      by_contra h
      exact hiR (Finset.mem_union_right _ ((mem_pauliSupp _ _).mpr h))
    have h2 : E i = 0 := by
      by_contra h
      exact hiR (Finset.mem_union_left _ (hES ((mem_pauliSupp _ _).mpr h)))
    apply hi
    simp only [hG, h1, h2]
    rfl
  have hsynF := syn_onSet_zero C hK.2.2 hGR hsynG
  set C' : PauliWord n := fun i => pxor (Cs s i) (onSet G K i) with hC'
  have hsynC' : C.syndromeOf C' = s.1 := by
    funext j
    rw [hC', syndromeOf_pxor, hsynCs, hsynF]
    simp
  have hC'eq : ∀ i, C' i = if i ∈ K then E i else Cs s i := by
    intro i
    simp only [hC', onSet, hG]
    split_ifs
    · exact pxor_self_left _ _
    · exact pxor_zero_right _
  have hw := hmin C' hsynC'
  -- weights
  have hsuppC' : pauliSupp C' ⊆ (pauliSupp E ∩ K) ∪ (pauliSupp (Cs s) \ K) := by
    intro i hi
    rw [mem_pauliSupp, hC'eq] at hi
    by_cases hiK : i ∈ K
    · rw [if_pos hiK] at hi
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mem_pauliSupp _ _).mpr hi, hiK⟩)
    · rw [if_neg hiK] at hi
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(mem_pauliSupp _ _).mpr hi, hiK⟩)
  have hwC' : weight C' ≤ (pauliSupp E ∩ K).card + (pauliSupp (Cs s) \ K).card :=
    (Finset.card_le_card hsuppC').trans (Finset.card_union_le _ _)
  have hwCs : weight (Cs s) = (pauliSupp (Cs s) ∩ K).card + (pauliSupp (Cs s) \ K).card :=
    (Finset.card_inter_add_card_sdiff _ _).symm
  have hEK : (pauliSupp E ∩ K).card ≤ (K ∩ S).card := by
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_inter] at hi ⊢
    exact ⟨hi.2, hES hi.1⟩
  have hKsub : K ⊆ (K ∩ S) ∪ (pauliSupp (Cs s) ∩ K) := by
    intro i hi
    have := hK.1 hi
    rw [hR, Finset.mem_union] at this
    rcases this with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hi⟩)
  have hKcard := (Finset.card_le_card hKsub).trans (Finset.card_union_le _ _)
  unfold weight at hw hwC' hwCs
  omega

end mw

end CQAux39

open CQAux39

lemma mw_list_expr {n k : ℕ} (V : Matrix (Qb n) (Fin k → Fin 2) ℂ) (A B : QOp n)
    (X : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) : ∀ L : List (ℂ × QOp n),
    Vᴴ * A * (L.map fun p => p.1 • (p.2 * (V * X * Vᴴ) * p.2ᴴ)).sum * B * V =
      (L.map fun p => p.1 • ((Vᴴ * A * p.2 * V) * X * (Vᴴ * p.2ᴴ * B * V))).sum
  | [] => by simp
  | p :: L => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, mw_list_expr V A B X L]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]

lemma list_scalar_sum {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (f g : ℂ × QOp n → Matrix ι ι ℂ) (a b : ℂ × QOp n → ℂ) :
    ∀ L : List (ℂ × QOp n), (∀ p ∈ L, f p = a p • 1) → (∀ p ∈ L, g p = b p • 1) →
      (L.map fun p => p.1 • (f p * X * g p)).sum = (L.map fun p => p.1 * a p * b p).sum • X
  | [], _, _ => by simp
  | p :: L, hf, hg => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_smul,
      list_scalar_sum X f g a b L (fun q hq => hf q (List.mem_cons_of_mem _ hq))
        (fun q hq => hg q (List.mem_cons_of_mem _ hq)),
      hf p List.mem_cons_self, hg p List.mem_cons_self]
    congr 1
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
    congr 1
    ring

theorem solution {n D r d : ℕ} (C : StabilizerCode n) (hC : C.IsValid)
    (hd : C.DistanceAtLeast d) (c : Circuit n D r) (η : ℝ) (Cs : C.Syn → PauliWord n)
    (hCs : C.IsMWCorrection Cs) (B : Finset (Loc c.size)) (s : C.Syn) :
    (AllComponentsSmall C.checkGraph (C.suppBs c Cs B s) d →
        ∃ μ : ℂ, ∀ X, (C.mwBlock Cs s ∘ c.FB η B ∘ C.encode) X = μ • X) ∧
      (C.mwBlock Cs s ∘ c.FB η B ∘ C.encode ≠ 0 →
        ∀ K, IsComponentOf C.checkGraph (C.suppBs c Cs B s) K →
          K.card ≤ 2 * (K ∩ c.suppSet B).card) := by
  classical
  obtain ⟨hcomm, hVV, hVV'⟩ := hC
  obtain ⟨L, hL, hΦL⟩ := goodMap_FB c η B
  set R := C.suppBs c Cs B s with hR
  have hSR : c.suppSet B ⊆ R := Finset.subset_union_left
  have hCsR : pauliOp (Cs s) ∈ Submodule.span ℂ (pauliSet R) :=
    Submodule.subset_span ⟨Cs s, Finset.subset_union_right, rfl⟩
  have hPV : C.codeProj * C.V = C.V := by
    rw [← hVV', Matrix.mul_assoc, hVV, Matrix.mul_one]
  have hVP : C.Vᴴ * C.codeProj = C.Vᴴ := by
    rw [← hVV', ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hexpr : ∀ X, (C.mwBlock Cs s ∘ c.FB η B ∘ C.encode) X =
      (L.map fun p => p.1 • ((C.Vᴴ * ((pauliOp (Cs s))ᴴ * C.proj s) * p.2 * C.V) * X *
        (C.Vᴴ * p.2ᴴ * (C.proj s * pauliOp (Cs s)) * C.V))).sum := by
    intro X
    simp only [Function.comp_apply, StabilizerCode.mwBlock, StabilizerCode.encode, Ad, hΦL]
    rw [← mw_list_expr]
    simp only [Matrix.mul_assoc]
  -- compressing an operator between `V†` and `V` through the code projector
  have hsand : ∀ M : QOp n, C.Vᴴ * M * C.V = C.Vᴴ * (C.codeProj * M * C.codeProj) * C.V := by
    intro M
    have e : C.Vᴴ * (C.codeProj * M * C.codeProj) * C.V =
        (C.Vᴴ * C.codeProj) * M * (C.codeProj * C.V) := by simp only [Matrix.mul_assoc]
    rw [e, hVP, hPV]
  constructor
  · intro hsmall
    have hscal : ∀ O₁ O₂ : QOp n, O₁ ∈ Submodule.span ℂ (pauliSet R) →
        O₂ ∈ Submodule.span ℂ (pauliSet R) →
        ∃ μ : ℂ, C.Vᴴ * (O₂ᴴ * C.proj s) * O₁ * C.V = μ • (1 : Matrix (Lq C.k) (Lq C.k) ℂ) := by
      intro O₁ O₂ h₁ h₂
      obtain ⟨μ, hμ⟩ := lemma8_span C ⟨hcomm, hVV, hVV'⟩ d hd R hsmall O₁ O₂ h₁ h₂ s
      refine ⟨μ, ?_⟩
      have : C.Vᴴ * (O₂ᴴ * C.proj s) * O₁ * C.V = C.Vᴴ * (O₂ᴴ * C.proj s * O₁) * C.V := by
        simp only [Matrix.mul_assoc]
      rw [this, hsand]
      have e2 : C.codeProj * (O₂ᴴ * C.proj s * O₁) * C.codeProj =
          C.codeProj * O₂ᴴ * C.proj s * O₁ * C.codeProj := by simp only [Matrix.mul_assoc]
      rw [e2, hμ, Matrix.mul_smul, Matrix.smul_mul, hVP, hVV]
    let lamA : ℂ × QOp n → ℂ := fun p =>
      if h : p.2 ∈ Submodule.span ℂ (pauliSet R) then
        Classical.choose (hscal p.2 (pauliOp (Cs s)) h hCsR) else 0
    let lamB : ℂ × QOp n → ℂ := fun p =>
      if h : p.2 ∈ Submodule.span ℂ (pauliSet R) then
        Classical.choose (hscal (pauliOp (Cs s)) p.2 hCsR h) else 0
    have hA : ∀ p ∈ L, C.Vᴴ * ((pauliOp (Cs s))ᴴ * C.proj s) * p.2 * C.V = lamA p • 1 := by
      intro p hp
      have h := pauliSet_mono hSR (hL p hp)
      simp only [lamA, dif_pos h]
      exact Classical.choose_spec (hscal p.2 (pauliOp (Cs s)) h hCsR)
    have hB : ∀ p ∈ L, C.Vᴴ * p.2ᴴ * (C.proj s * pauliOp (Cs s)) * C.V = lamB p • 1 := by
      intro p hp
      have h := pauliSet_mono hSR (hL p hp)
      simp only [lamB, dif_pos h]
      have := Classical.choose_spec (hscal (pauliOp (Cs s)) p.2 hCsR h)
      rw [← this]
      simp only [Matrix.mul_assoc]
    refine ⟨(L.map fun p => p.1 * lamA p * lamB p).sum, fun X => ?_⟩
    rw [hexpr]
    exact list_scalar_sum X _ _ lamA lamB L hA hB
  · intro hne K hK
    by_contra hlt
    push_neg at hlt
    apply hne
    -- `Π_s O P_C = 0` for every `O` in the span of the Pauli words on `S_B`
    have hzero : ∀ O ∈ Submodule.span ℂ (pauliSet (c.suppSet B)),
        C.proj s * O * C.codeProj = 0 := by
      intro O hO
      induction hO using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨E, hE, rfl⟩ := hx
        set t : Fin C.m → Bool := fun j => xor (s.1 j) (C.syndromeOf E j) with ht
        have hpush : C.synProj s.1 * pauliOp E = pauliOp E * C.synProj t := by
          rw [pauli_synProj C E t]
          congr 2
          funext j
          simp [ht]
        rw [StabilizerCode.proj, hpush, Matrix.mul_assoc, synProj_mul_codeProj' C hcomm]
        rw [if_neg, Matrix.mul_zero]
        intro htz
        have hsyn : C.syndromeOf E = s.1 := by
          funext j
          have := congrFun htz j
          simp only [ht] at this
          revert this
          cases s.1 j <;> cases C.syndromeOf E j <;> simp
        have := mw_half C hCs s hK hE hsyn
        omega
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy, add_zero]
      | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx, smul_zero]
    funext X
    rw [hexpr]
    simp only [Pi.zero_apply]
    refine List.sum_eq_zero fun M hM => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hM
    have h0 : C.Vᴴ * ((pauliOp (Cs s))ᴴ * C.proj s) * p.2 * C.V = 0 := by
      have e : C.Vᴴ * ((pauliOp (Cs s))ᴴ * C.proj s) * p.2 * C.V =
          C.Vᴴ * (pauliOp (Cs s))ᴴ * (C.proj s * p.2 * C.codeProj) * C.V := by
        have e' : C.Vᴴ * (pauliOp (Cs s))ᴴ * (C.proj s * p.2 * C.codeProj) * C.V =
            C.Vᴴ * (pauliOp (Cs s))ᴴ * (C.proj s * p.2) * (C.codeProj * C.V) := by
          simp only [Matrix.mul_assoc]
        rw [e', hPV]; simp only [Matrix.mul_assoc]
      rw [e, hzero p.2 (hL p hp), Matrix.mul_zero, Matrix.zero_mul]
    rw [h0, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
