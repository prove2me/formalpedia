-- Prove2me | solution 1 for CoherentQLDPC.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:49:55.835499+00:00
-- url     : https://prove2.me/submissions/5bd8ef2b-4a7e-4e66-a283-a839f12578b4

import Mathlib
import Definitions.hex_d1.hex_7e.Def_CoherentQLDPC_MinWeight
import Theorems.hex_90.hex_38.Thm_CoherentQLDPC_lemma_16
import Theorems.hex_5a.hex_0c.Thm_CoherentQLDPC_theorem_18

open Matrix
open scoped ENNReal

open CoherentQLDPC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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
    push Not at h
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

variable {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

/-- The component of `i` in `G[R]`. -/
noncomputable def compOf (i : Fin n) (hi : i ∈ R) : Finset (Fin n) := by
  classical
  exact R.filter fun j => ∃ hj : j ∈ R,
    (G.induce (R : Set (Fin n))).Reachable ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩

variable {G R}

lemma mem_compOf {i : Fin n} {hi : i ∈ R} {j : Fin n} :
    j ∈ compOf G R i hi ↔ ∃ hj : j ∈ R,
      (G.induce (R : Set (Fin n))).Reachable ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ := by
  classical
  unfold compOf
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hj, h⟩; exact ⟨hj, hj, h⟩

lemma self_mem_compOf {i : Fin n} (hi : i ∈ R) : i ∈ compOf G R i hi :=
  mem_compOf.mpr ⟨hi, SimpleGraph.Reachable.refl _⟩

lemma compOf_subset {i : Fin n} (hi : i ∈ R) : compOf G R i hi ⊆ R := by
  intro j hj
  exact (mem_compOf.mp hj).1

lemma compOf_sep {i : Fin n} (hi : i ∈ R) {x y : Fin n} (hx : x ∈ compOf G R i hi) (hy : y ∈ R)
    (hyK : y ∉ compOf G R i hi) : ¬ G.Adj x y := by
  intro hadj
  apply hyK
  obtain ⟨hxR, hreach⟩ := mem_compOf.mp hx
  refine mem_compOf.mpr ⟨hy, hreach.trans ?_⟩
  apply SimpleGraph.Adj.reachable
  rw [SimpleGraph.induce_adj]
  exact hadj

lemma compOf_connected {i : Fin n} (hi : i ∈ R) :
    IsConnectedSet G (compOf G R i hi) := by
  classical
  set K := compOf G R i hi with hK
  have hiK : i ∈ K := self_mem_compOf hi
  -- every vertex of `K` is reachable from `i` inside `G[K]`
  have key : ∀ w : (R : Set (Fin n)),
      Relation.ReflTransGen (G.induce (R : Set (Fin n))).Adj ⟨i, by simpa using hi⟩ w →
        ∃ hw : w.1 ∈ K, (G.induce (K : Set (Fin n))).Reachable ⟨i, by simpa using hiK⟩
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
  have hu : ∀ u : (K : Set (Fin n)), (G.induce (K : Set (Fin n))).Reachable
      ⟨i, by simpa using hiK⟩ u := by
    intro u
    obtain ⟨huR, hreach⟩ := mem_compOf.mp (show u.1 ∈ K by simpa using u.2)
    obtain ⟨_, h⟩ := key ⟨u.1, by simpa using huR⟩
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hreach)
    exact h
  exact (hu u).symm.trans (hu v)

lemma compOf_isComponent {i : Fin n} (hi : i ∈ R) : IsComponentOf G R (compOf G R i hi) :=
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
      push Not at hcon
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
    · push Not at hxy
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

namespace CQAux39T

open scoped MatrixOrder ComplexOrder

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma spec_nonneg (M : Matrix κ κ ℂ) : ∀ x ∈ spectrum ℝ (Mᴴ * M), 0 ≤ x := by
  intro x hx
  have hA := posSemidef_conjTranspose_mul_self M
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma sa (M : Matrix κ κ ℂ) : IsSelfAdjoint (Mᴴ * M) :=
  (posSemidef_conjTranspose_mul_self M).isHermitian

lemma fin_cont (M : Matrix κ κ ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (Mᴴ * M)) :=
  Matrix.finite_real_spectrum.continuousOn _

/-- `|M| = (M†M)^{1/2}`. -/
noncomputable def absM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := cfc Real.sqrt (Mᴴ * M)
/-- The pseudo-inverse of `|M|`. -/
noncomputable def pinvM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
/-- The support projection of `M†M`. -/
noncomputable def projM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
/-- The partial isometry of the polar decomposition `M = W |M|`. -/
noncomputable def polW (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := M * pinvM M

lemma pinvM_herm (M : Matrix κ κ ℂ) : (pinvM M)ᴴ = pinvM M := by
  have : IsSelfAdjoint (pinvM M) := cfc_predicate _ _
  exact this

lemma projM_herm (M : Matrix κ κ ℂ) : (projM M)ᴴ = projM M := by
  have : IsSelfAdjoint (projM M) := cfc_predicate _ _
  exact this

lemma pinv_abs (M : Matrix κ κ ℂ) : pinvM M * absM M = projM M := by
  unfold pinvM absM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x hx => ?_
  have hx0 := spec_nonneg M x hx
  split_ifs with h
  · subst h; simp
  · have : Real.sqrt x ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
    exact inv_mul_cancel₀ this

lemma mul_projM (M : Matrix κ κ ℂ) : M * projM M = M := by
  have h0 : (M * (1 - projM M))ᴴ * (M * (1 - projM M)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projM_herm]
    have e : (1 - projM M) * Mᴴ * (M * (1 - projM M)) = (1 - projM M) * (Mᴴ * M) * (1 - projM M) := by
      simp only [Matrix.mul_assoc]
    rw [e]
    have h1 : (1 - projM M) = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
      unfold projM
      rw [cfc_sub _ _ _ (fin_cont M _) (fin_cont M _), cfc_const_one ℝ (Mᴴ * M) (sa M)]
    rw [h1]
    calc cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) * (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
        = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) *
            cfc (fun x : ℝ => x) (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
          rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
      _ = cfc (fun x : ℝ => (1 - if x = 0 then (0 : ℝ) else 1) * x *
            (1 - if x = 0 then (0 : ℝ) else 1)) (Mᴴ * M) := by
          rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
            ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
      _ = cfc (fun _ : ℝ => (0 : ℝ)) (Mᴴ * M) := by
          refine cfc_congr fun x _ => ?_
          split_ifs with h
          · subst h; simp
          · simp
      _ = 0 := cfc_zero ℝ _
  have h1 := (Matrix.conjTranspose_mul_self_eq_zero).mp h0
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

lemma polW_abs (M : Matrix κ κ ℂ) : polW M * absM M = M := by
  unfold polW
  rw [Matrix.mul_assoc, pinv_abs, mul_projM]

lemma polW_star_polW (M : Matrix κ κ ℂ) : (polW M)ᴴ * polW M = projM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm]
  have e : pinvM M * Mᴴ * (M * pinvM M) = pinvM M * (Mᴴ * M) * pinvM M := by
    simp only [Matrix.mul_assoc]
  rw [e]
  unfold pinvM projM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) := by rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
          ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        split_ifs with h
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹
              = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by rw [h2]
            _ = 1 := by field_simp

lemma polW_star_M (M : Matrix κ κ ℂ) : (polW M)ᴴ * M = absM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm, Matrix.mul_assoc]
  unfold pinvM absM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) := by
        rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc Real.sqrt (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        by_cases h : x = 0
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) := by rw [h2]
            _ = Real.sqrt x := by field_simp

lemma traceNorm_eq_polW (M : Matrix κ κ ℂ) :
    QAlgorithms.traceNorm M = ((polW M)ᴴ * M).trace.re := by
  rw [polW_star_M]; rfl

lemma projM_idem (M : Matrix κ κ ℂ) : projM M * projM M = projM M := by
  unfold projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs <;> simp

lemma one_sub_proj_psd {Q : Matrix κ κ ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    (1 - Q).PosSemidef := by
  have : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
    abel
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

lemma pinv_proj (M : Matrix κ κ ℂ) : pinvM M * projM M = pinvM M := by
  unfold pinvM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs with h
  · subst h; simp
  · simp

lemma polW_polW_star_idem (M : Matrix κ κ ℂ) :
    polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) = polW M * (polW M)ᴴ := by
  have e : polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) =
      polW M * ((polW M)ᴴ * polW M) * (polW M)ᴴ := by simp only [Matrix.mul_assoc]
  rw [e, polW_star_polW]
  have h : polW M * projM M = polW M := by
    unfold polW; rw [Matrix.mul_assoc, pinv_proj]
  rw [h]

lemma one_sub_WWs_psd (M : Matrix κ κ ℂ) : (1 - polW M * (polW M)ᴴ).PosSemidef := by
  apply one_sub_proj_psd
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · exact polW_polW_star_idem M

lemma one_sub_WsW_psd (M : Matrix κ κ ℂ) : (1 - (polW M)ᴴ * polW M).PosSemidef := by
  rw [polW_star_polW]
  exact one_sub_proj_psd (projM_herm M) (projM_idem M)

lemma absM_psd (M : Matrix κ κ ℂ) : (absM M).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  unfold absM
  exact cfc_nonneg fun x _ => Real.sqrt_nonneg x


/-- Hölder-type bound: `|Tr(XP)| ≤ s Tr P` for `P ≥ 0` and `X†X ≤ s²`. -/
lemma abs_trace_mul_psd_le (X P : Matrix κ κ ℂ) (hP : P.PosSemidef) (s : ℝ) (hs : 0 ≤ s)
    (hX : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X).PosSemidef) :
    ‖(X * P).trace‖ ≤ s * P.trace.re := by
  obtain ⟨V, d, hspec, hVV, hVV', hdnn, htrP⟩ : ∃ (V : Matrix κ κ ℂ) (d : κ → ℝ),
      P = V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        (∀ k, 0 ≤ d k) ∧ P.trace.re = ∑ k, d k := by
    refine ⟨(hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ), hP.isHermitian.eigenvalues,
      ?_, ?_, ?_, hP.eigenvalues_nonneg, ?_⟩
    · have := hP.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff'] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff] at this
      exact this
    · rw [hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      simp
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix κ κ ℂ, Y = Vᴴ * X * V := ⟨_, rfl⟩
  have htr : (X * P).trace = ∑ k, Y k k * (d k : ℂ) := by
    rw [hspec]
    have e : X * (V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ) =
        (X * V * Matrix.diagonal (fun k => (d k : ℂ))) * Vᴴ := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hY, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have hpsd : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same V
    have e : Vᴴ * (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X) * V =
        ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV,
        sub_right_inj, hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      have e2 : Vᴴ * (Xᴴ * V) * (Vᴴ * X * V) = Vᴴ * Xᴴ * (V * Vᴴ) * X * V := by
        simp only [Matrix.mul_assoc]
      rw [e2, hVV', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [e] at h
    exact h
  -- the diagonal entries of `Y` are bounded by `s`
  have hYkk : ∀ k, ‖Y k k‖ ≤ s := by
    intro k
    have h0 : 0 ≤ (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k := hpsd.diag_nonneg
    have hre := (Complex.nonneg_iff.mp h0).1
    have hent : ((((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k).re =
        s ^ 2 - ∑ j, ‖Y j k‖ ^ 2 := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.mul_apply, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hent] at hre
    have hle : ‖Y k k‖ ^ 2 ≤ ∑ j, ‖Y j k‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖Y j k‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    have : ‖Y k k‖ ^ 2 ≤ s ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hs (by norm_num)).mp this
  rw [htr, htrP]
  calc ‖∑ k, Y k k * (d k : ℂ)‖ ≤ ∑ k, ‖Y k k * (d k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k, s * d k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdnn k)]
        exact mul_le_mul_of_nonneg_right (hYkk k) (hdnn k)
    _ = s * ∑ k, d k := by rw [Finset.mul_sum]


lemma psd_smul_nonneg {A : Matrix κ κ ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (((r : ℝ) : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hr)

/-- **Key estimate.** If `U` is unitary and `‖U − c‖ ≤ s` (in the form `(U−c)†(U−c) ≤ s²`), then
`‖U Z U† − Z‖₁ ≤ 2 s ‖Z‖₁`. -/
lemma conj_sub_bound (U Z : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (c : ℂ) (s : ℝ)
    (hs : 0 ≤ s)
    (hUc : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (U - c • 1)ᴴ * (U - c • 1)).PosSemidef) :
    QAlgorithms.traceNorm (U * Z * Uᴴ - Z) ≤ 2 * s * QAlgorithms.traceNorm Z := by
  obtain ⟨M, hM⟩ : ∃ M, M = U * Z * Uᴴ - Z := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨W, hW⟩ : ∃ W, W = polW M := ⟨_, rfl⟩
  have hWW : (1 - W * Wᴴ).PosSemidef := by rw [hW]; exact one_sub_WWs_psd M
  obtain ⟨E, hE⟩ : ∃ E, E = U - c • (1 : Matrix κ κ ℂ) := ⟨_, rfl⟩
  rw [← hE] at hUc
  set S : Matrix κ κ ℂ := ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) with hS
  -- the operator `B` with `Tr(W† M) = Tr(B Z)`
  set B : Matrix κ κ ℂ := Uᴴ * Wᴴ * U - Wᴴ with hB
  have htrace : (Wᴴ * M).trace = (B * Z).trace := by
    rw [hM, hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    rw [show Wᴴ * (U * Z * Uᴴ) = (Wᴴ * U * Z) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  -- `B = U† (A − A')`
  set A : Matrix κ κ ℂ := Wᴴ * E with hA
  set A' : Matrix κ κ ℂ := E * Wᴴ with hA'
  have hBA : B = Uᴴ * (A - A') := by
    rw [hB, hA, hA', hE]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, ← Matrix.mul_assoc, hU1]
    abel
  have hBB : Bᴴ * B = (A - A')ᴴ * (A - A') := by
    rw [hBA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show (A - A')ᴴ * U * (Uᴴ * (A - A')) = (A - A')ᴴ * (U * Uᴴ) * (A - A') by
      simp only [Matrix.mul_assoc], hU2, Matrix.mul_one]
  -- `S − A†A ≥ 0` and `S − A'†A' ≥ 0`
  have hAA : (S - Aᴴ * A).PosSemidef := by
    have e : S - Aᴴ * A = (S - Eᴴ * E) + Eᴴ * (1 - W * Wᴴ) * E := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact hUc.add (hWW.conjTranspose_mul_mul_same E)
  have hAA' : (S - A'ᴴ * A').PosSemidef := by
    have e : S - A'ᴴ * A' = ((s ^ 2 : ℝ) : ℂ) • (1 - W * Wᴴ) + W * (S - Eᴴ * E) * Wᴴ := by
      rw [hA', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
      abel
    rw [e]
    have h2 := hUc.mul_mul_conjTranspose_same W
    exact (psd_smul_nonneg hWW (sq_nonneg s)).add h2
  -- `4 s² − B†B ≥ 0`
  have hB4 : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B).PosSemidef := by
    rw [hBB]
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (A - A')ᴴ * (A - A') =
        ((2 : ℝ) : ℂ) • (S - Aᴴ * A) + ((2 : ℝ) : ℂ) • (S - A'ᴴ * A') + (A + A')ᴴ * (A + A') := by
      rw [hS, Matrix.conjTranspose_sub, Matrix.conjTranspose_add]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_sub,
        smul_add, smul_smul]
      have : ((2 * s) ^ 2 : ℝ) = 2 * s ^ 2 + 2 * s ^ 2 := by ring
      rw [this, Complex.ofReal_add, add_smul]
      simp only [Complex.ofReal_mul]
      module
    rw [e]
    exact ((psd_smul_nonneg hAA (by norm_num)).add (psd_smul_nonneg hAA' (by norm_num))).add
      (posSemidef_conjTranspose_mul_self _)
  -- Hölder with the polar decomposition of `Z`
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ)).PosSemidef := by
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ) =
        WZᴴ * ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B) * WZ +
          (((2 * s) ^ 2 : ℝ) : ℂ) • (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_sub, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hB4.conjTranspose_mul_mul_same WZ).add (psd_smul_nonneg hWZ1 (sq_nonneg _))
  have hmain := abs_trace_mul_psd_le (B * WZ) (absM Z) (absM_psd Z) (2 * s) (by linarith) hX
  have htrZ : (B * Z).trace = (B * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [traceNorm_eq_polW, ← hW, htrace, htrZ]
  calc ((B * WZ * absM Z).trace).re ≤ ‖(B * WZ * absM Z).trace‖ := Complex.re_le_norm _
    _ ≤ 2 * s * (absM Z).trace.re := hmain
    _ = 2 * s * QAlgorithms.traceNorm Z := rfl


/-! ### The gate `u = e^{−iηh}` in an eigenbasis of `h` -/

section gate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma eig_abs_le {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (hn : opNorm h ≤ 1) (k : ι) :
    |hh.eigenvalues k| ≤ 1 := by
  have hv := hh.mulVec_eigenvectorBasis k
  have hnorm : ‖hh.eigenvectorBasis k‖ = 1 := hh.eigenvectorBasis.orthonormal.1 k
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) h (hh.eigenvectorBasis k) =
      ((hh.eigenvalues k : ℝ) : ℂ) • hh.eigenvectorBasis k := by
    show WithLp.toLp 2 (h *ᵥ (hh.eigenvectorBasis k).ofLp) = _
    rw [hv]
    rfl
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℂ) h).le_opNorm (hh.eigenvectorBasis k)
  rw [h1, norm_smul, hnorm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h2
  exact h2.trans hn

/-- Conjugation of diagonal matrices by a unitary. -/
noncomputable def cd (V : Matrix ι ι ℂ) (a : ι → ℂ) : Matrix ι ι ℂ := V * Matrix.diagonal a * Vᴴ

lemma cd_mul {V : Matrix ι ι ℂ} (hVV : Vᴴ * V = 1) (a b : ι → ℂ) :
    cd V a * cd V b = cd V (fun k => a k * b k) := by
  unfold cd
  rw [show V * Matrix.diagonal a * Vᴴ * (V * Matrix.diagonal b * Vᴴ) =
    V * Matrix.diagonal a * (Vᴴ * V) * Matrix.diagonal b * Vᴴ by simp only [Matrix.mul_assoc],
    hVV, Matrix.mul_one, Matrix.mul_assoc V, Matrix.diagonal_mul_diagonal]

lemma cd_conjTranspose (V : Matrix ι ι ℂ) (a : ι → ℂ) :
    (cd V a)ᴴ = cd V (fun k => star (a k)) := by
  unfold cd
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

lemma cd_const {V : Matrix ι ι ℂ} (hVV' : V * Vᴴ = 1) (c : ℂ) :
    cd V (fun _ => c) = c • (1 : Matrix ι ι ℂ) := by
  unfold cd
  rw [show Matrix.diagonal (fun _ : ι => c) = c • (1 : Matrix ι ι ℂ) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV']

lemma cd_sub (V : Matrix ι ι ℂ) (a b : ι → ℂ) :
    cd V a - cd V b = cd V (fun k => a k - b k) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

/-- `e^{−iηh} = V diag(e^{−iηλ_k}) V†`. -/
lemma exp_eq_cd {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (η : ℝ) :
    NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) =
      cd (hh.eigenvectorUnitary : Matrix ι ι ℂ)
        (fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ))) := by
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hVV' : V * Vᴴ = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hspec : h = V * Matrix.diagonal (fun k => (hh.eigenvalues k : ℂ)) * Vᴴ := by
    have := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  let Vu : (Matrix ι ι ℂ)ˣ := ⟨V, Vᴴ, hVV', hVV⟩
  have e1 : (-(Complex.I * (η : ℂ))) • h =
      (Vu : Matrix ι ι ℂ) * Matrix.diagonal (fun k => (-(Complex.I * (η : ℂ))) *
        (hh.eigenvalues k : ℂ)) * ((Vu⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    show _ = V * _ * Vᴴ
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hfun : NormedSpace.exp (fun k => (-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ)) =
      fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ)) := by
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [e1, Matrix.exp_units_conj, Matrix.exp_diagonal, hfun]
  rfl

lemma norm_exp_sub_cos_sq (η lam : ℝ) (hlam : |lam| ≤ 1) (hη : |η| ≤ Real.pi / 2) :
    ‖Complex.exp ((-(Complex.I * (η : ℂ))) * (lam : ℂ)) - (Real.cos |η| : ℂ)‖ ^ 2 ≤
      Real.sin |η| ^ 2 := by
  have e : (-(Complex.I * (η : ℂ))) * (lam : ℂ) = ((-(η * lam) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring_nf
  have hc : Real.cos |η| ≤ Real.cos (η * lam) := by
    rw [← Real.cos_abs (η * lam)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    · linarith [Real.pi_pos, abs_nonneg η]
    · rw [abs_mul]
      calc |η| * |lam| ≤ |η| * 1 := mul_le_mul_of_nonneg_left hlam (abs_nonneg _)
        _ = |η| := mul_one _
  have hc0 : 0 ≤ Real.cos |η| :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, abs_nonneg η]) hη
  have h1 := Real.sin_sq_add_cos_sq (η * lam)
  have h2 := Real.sin_sq_add_cos_sq |η|
  simp only [Real.cos_neg, Real.sin_neg]
  nlinarith [mul_le_mul_of_nonneg_left hc hc0]

end gate

end CQAux39T

namespace CQAux39T

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma stab_eq (u : Matrix ι ι ℂ) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    RandomDimReduction.Channel.stabilize (Ad u - id) Y =
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u * Y *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u)ᴴ - Y := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  unfold RandomDimReduction.Channel.stabilize
  show (u * (Matrix.of fun x y => Y (i1, x) (j1, y)) * uᴴ -
      (Matrix.of fun x y => Y (i1, x) (j1, y))) i2 j2 = _
  simp only [Matrix.sub_apply, Matrix.of_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    star_mul', Finset.sum_mul]
  have hR : ∀ x x1 : ι, (∑ x2 : ι, ∑ x3 : ι, if i1 = x2 then u i2 x3 * Y (x2, x3) (x, x1) *
      star (if j1 = x then u j2 x1 else 0) else 0) =
      ∑ x3 : ι, u i2 x3 * Y (i1, x3) (x, x1) * star (if j1 = x then u j2 x1 else 0) := by
    intro x x1
    rw [Finset.sum_eq_single i1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hR]
  have hR2 : (∑ x : ι, ∑ x1 : ι, ∑ x3 : ι, u i2 x3 * Y (i1, x3) (x, x1) *
      star (if j1 = x then u j2 x1 else 0)) =
      ∑ x1 : ι, ∑ x3 : ι, u i2 x3 * Y (i1, x3) (j1, x1) * star (u j2 x1) := by
    rw [Finset.sum_eq_single j1]
    · simp only [if_true]
    · intro b _ hb
      have : (j1 = b) = False := by simp [Ne.symm hb]
      simp only [this, if_false, star_zero, mul_zero, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR2]

end CQAux39T

namespace CQAux39U

open CQAux39T
open scoped MatrixOrder ComplexOrder

section tn

variable {κ : Type} [Fintype κ] [DecidableEq κ]

local notation "N" => QAlgorithms.traceNorm

lemma hold_contr (W Z : Matrix κ κ ℂ) (hW : (1 - W * Wᴴ).PosSemidef) :
    ‖(Wᴴ * Z).trace‖ ≤ N Z := by
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)).PosSemidef := by
    have e : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)) =
        WZᴴ * (1 - W * Wᴴ) * WZ + (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [one_pow, Complex.ofReal_one, one_smul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hW.conjTranspose_mul_mul_same WZ).add hWZ1
  have h := abs_trace_mul_psd_le (Wᴴ * WZ) (absM Z) (absM_psd Z) 1 zero_le_one hX
  rw [one_mul] at h
  have e2 : (Wᴴ * Z).trace = (Wᴴ * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [e2]
  exact h

lemma tn_nonneg (A : Matrix κ κ ℂ) : 0 ≤ N A := by
  have h := (absM_psd A).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

lemma tn_add (A B : Matrix κ κ ℂ) : N (A + B) ≤ N A + N B := by
  rw [traceNorm_eq_polW]
  have hW := one_sub_WWs_psd (A + B)
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := hold_contr (polW (A + B)) A hW
  have h2 := hold_contr (polW (A + B)) B hW
  have h3 := Complex.re_le_norm ((polW (A + B))ᴴ * A).trace
  have h4 := Complex.re_le_norm ((polW (A + B))ᴴ * B).trace
  linarith

lemma tn_conj_unitary (U Y : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    N (U * Y * Uᴴ) ≤ N Y := by
  rw [traceNorm_eq_polW]
  set W := polW (U * Y * Uᴴ) with hWdef
  have hW := one_sub_WWs_psd (U * Y * Uᴴ)
  rw [← hWdef] at hW
  set V := Uᴴ * W * U with hV
  have hVc : (1 - V * Vᴴ).PosSemidef := by
    have hU2' : ∀ X : Matrix κ κ ℂ, U * (Uᴴ * X) = X := by
      intro X; rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    have e : 1 - V * Vᴴ = Uᴴ * (1 - W * Wᴴ) * U := by
      rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]
      simp only [Matrix.mul_assoc, hU2']
    rw [e]
    have := hW.conjTranspose_mul_mul_same U
    exact this
  have htr : (Wᴴ * (U * Y * Uᴴ)).trace = (Vᴴ * Y).trace := by
    rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show Wᴴ * (U * Y * Uᴴ) = (Wᴴ * U * Y) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact (Complex.re_le_norm _).trans (hold_contr V Y hVc)

lemma absM_smul (c : ℂ) (A : Matrix κ κ ℂ) : absM (c • A) = (‖c‖ : ℂ) • absM A := by
  unfold absM
  have e : (c • A)ᴴ * (c • A) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [e, Complex.coe_smul, ← cfc_comp_smul (‖c‖ ^ 2) Real.sqrt (Aᴴ * A)
    Real.continuous_sqrt.continuousOn (sa A)]
  rw [cfc_congr (g := fun x => ‖c‖ * Real.sqrt x) (fun x hx => by
    simp only [smul_eq_mul]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])]
  rw [cfc_const_mul _ _ _ (fin_cont A _), Complex.coe_smul]

lemma tn_smul (c : ℂ) (A : Matrix κ κ ℂ) : N (c • A) = ‖c‖ * N A := by
  show (absM (c • A)).trace.re = ‖c‖ * (absM A).trace.re
  rw [absM_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma tn_neg (A : Matrix κ κ ℂ) : N (-A) = N A := by
  rw [show -A = (-1 : ℂ) • A by simp, tn_smul]
  simp

lemma tn_sub_comm (A B : Matrix κ κ ℂ) : N (A - B) = N (B - A) := by
  rw [← tn_neg, neg_sub]

lemma tn_sum {ι' : Type} (s : Finset ι') (f : ι' → Matrix κ κ ℂ) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : Matrix κ κ ℂ) = (0 : ℂ) • (0 : Matrix κ κ ℂ) by simp, tn_smul]
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (tn_add _ _).trans (by linarith)

end tn


section stabsec

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

lemma tn_congr_inst {κ : Type} [Fintype κ] (i1 i2 : DecidableEq κ) (A : Matrix κ κ ℂ) :
    @QAlgorithms.traceNorm κ _ i1 A = @QAlgorithms.traceNorm κ _ i2 A := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl

/-- `Φ` has stabilized trace-norm bound `K`. -/
def Bnd (Φ : Map ι ι) (K : ℝ) : Prop :=
  ∀ Y : Matrix (ι × ι) (ι × ι) ℂ, N (stab Φ Y) ≤ K * N Y

lemma stab_comp (Φ Ψ : Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (Φ ∘ Ψ) Y = stab Φ (stab Ψ Y) := rfl

lemma stab_add (Φ Ψ : Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (Φ + Ψ) Y = stab Φ Y + stab Ψ Y := by
  ext i j; rfl

lemma stab_sub (Φ Ψ : Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (Φ - Ψ) Y = stab Φ Y - stab Ψ Y := by
  ext i j; rfl

lemma stab_smul (z : ℂ) (Φ : Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (z • Φ) Y = z • stab Φ Y := by
  ext i j; rfl

lemma stab_sum {β : Type} (s : Finset β) (Φ : β → Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (∑ b ∈ s, Φ b) Y = ∑ b ∈ s, stab (Φ b) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, stab_add, ih]

lemma stab_id (Y : Matrix (ι × ι) (ι × ι) ℂ) : stab id Y = Y := by
  ext i j; rfl

lemma stab_Ad (u : Matrix ι ι ℂ) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (Ad u) Y = Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u * Y *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u)ᴴ := by
  have h := stab_eq u Y
  have e : (Ad u : Map ι ι) = (Ad u - id) + id := (sub_add_cancel _ _).symm
  rw [e, stab_add, h, stab_id, sub_add_cancel]

lemma bnd_comp {Φ Ψ : Map ι ι} {K L : ℝ} (hΦ : Bnd Φ K) (hΨ : Bnd Ψ L) (hK : 0 ≤ K) :
    Bnd (Φ ∘ Ψ) (K * L) := by
  intro Y
  rw [stab_comp]
  calc N (stab Φ (stab Ψ Y)) ≤ K * N (stab Ψ Y) := hΦ _
    _ ≤ K * (L * N Y) := mul_le_mul_of_nonneg_left (hΨ Y) hK
    _ = K * L * N Y := by ring

lemma bnd_add {Φ Ψ : Map ι ι} {K L : ℝ} (hΦ : Bnd Φ K) (hΨ : Bnd Ψ L) : Bnd (Φ + Ψ) (K + L) := by
  intro Y
  rw [stab_add]
  calc N (stab Φ Y + stab Ψ Y) ≤ N (stab Φ Y) + N (stab Ψ Y) := tn_add _ _
    _ ≤ K * N Y + L * N Y := add_le_add (hΦ Y) (hΨ Y)
    _ = (K + L) * N Y := by ring

lemma bnd_smul {Φ : Map ι ι} {K : ℝ} (hΦ : Bnd Φ K) (z : ℂ) : Bnd (z • Φ) (‖z‖ * K) := by
  intro Y
  rw [stab_smul, tn_smul]
  calc ‖z‖ * N (stab Φ Y) ≤ ‖z‖ * (K * N Y) := mul_le_mul_of_nonneg_left (hΦ Y) (norm_nonneg _)
    _ = ‖z‖ * K * N Y := by ring

lemma bnd_zero : Bnd (0 : Map ι ι) 0 := by
  intro Y
  have : stab (0 : Map ι ι) Y = (0 : ℂ) • stab (0 : Map ι ι) Y := by
    rw [← stab_smul, zero_smul]
  rw [this, tn_smul]
  simp

lemma bnd_sum {β : Type} (s : Finset β) (Φ : β → Map ι ι) (K : β → ℝ)
    (h : ∀ b ∈ s, Bnd (Φ b) (K b)) : Bnd (∑ b ∈ s, Φ b) (∑ b ∈ s, K b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bnd_zero (ι := ι))
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact bnd_add (h x (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma bnd_mono {Φ : Map ι ι} {K K' : ℝ} (hΦ : Bnd Φ K) (hKK : K ≤ K') : Bnd Φ K' := by
  intro Y
  exact (hΦ Y).trans (mul_le_mul_of_nonneg_right hKK (tn_nonneg _))

lemma bnd_id : Bnd (id : Map ι ι) 1 := by
  intro Y; rw [stab_id, one_mul]

lemma bnd_Ad {u : Matrix ι ι ℂ} (hu1 : uᴴ * u = 1) (hu2 : u * uᴴ = 1) : Bnd (Ad u) 1 := by
  intro Y
  rw [stab_Ad, one_mul]
  apply tn_conj_unitary
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu1, Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu2, Matrix.one_kronecker_one]

lemma bnd_of_dnorm {Φ : Map ι ι} (hlin : ∀ (z : ℂ) X, Φ (z • X) = z • Φ X) {K : ℝ} (hK : 0 ≤ K)
    (h : dnorm Φ ≤ ENNReal.ofReal K) : Bnd Φ K := by
  have hd : ∀ Z : Matrix (ι × ι) (ι × ι) ℂ, N Z ≤ 1 → N (stab Φ Z) ≤ K := by
    intro Z hZ
    have hZ' : @QAlgorithms.traceNorm (ι × ι) _ (fun a b => Classical.propDecidable (a = b)) Z ≤ 1 := by
      rw [tn_congr_inst]; exact hZ
    have h1 : ENNReal.ofReal (@QAlgorithms.traceNorm (ι × ι) _
        (fun a b => Classical.propDecidable (a = b)) (stab Φ Z)) ≤ dnorm Φ := by
      show _ ≤ RandomDimReduction.Channel.diamond Φ
      unfold RandomDimReduction.Channel.diamond
      refine le_trans ?_ (le_iSup₂ Z ?_)
      · apply le_of_eq
        congr 1
        exact tn_congr_inst _ _ _
      · convert hZ' using 2
    have h2 := (ENNReal.ofReal_le_ofReal_iff hK).mp (h1.trans h)
    rw [tn_congr_inst] at h2
    exact h2
  have hstab : ∀ (z : ℂ) (Z : Matrix (ι × ι) (ι × ι) ℂ), stab Φ (z • Z) = z • stab Φ Z := by
    intro z Z
    ext i j
    have key := hlin z (Matrix.of fun x y => Z (i.1, x) (j.1, y))
    have e1 : (Matrix.of fun x y => (z • Z) (i.1, x) (j.1, y)) =
        z • (Matrix.of fun x y => Z (i.1, x) (j.1, y)) := by
      ext x y; simp
    show Φ (Matrix.of fun x y => (z • Z) (i.1, x) (j.1, y)) i.2 j.2 = (z • stab Φ Z) i j
    rw [e1, key]
    rfl
  intro Y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (K + 1) with hδ
  have hδpos : 0 < δ := div_pos hε (by linarith)
  set rr := N Y + δ with hrr
  have hrr0 : 0 < rr := by have := tn_nonneg Y; linarith
  have hZ : N (((1 / rr : ℝ) : ℂ) • Y) ≤ 1 := by
    rw [tn_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_mul_eq_mul_div, one_mul, div_le_one hrr0]
    linarith
  have h3 := hd _ hZ
  rw [hstab, tn_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  have h4 : N (stab Φ Y) ≤ K * rr := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hrr0] at h3
    linarith
  have h5 : K * δ ≤ ε := by
    rw [hδ, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc N (stab Φ Y) ≤ K * rr := h4
    _ = K * N Y + K * δ := by rw [hrr]; ring
    _ ≤ K * N Y + ε := by linarith

end stabsec


lemma exp_herm_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ)
    (hh : h.IsHermitian) (η : ℝ) :
    (NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h))ᴴ *
        NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) = 1 ∧
      NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) *
        (NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h))ᴴ = 1 := by
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hVV' : V * Vᴴ = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  set e : ι → ℂ := fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ))
    with he
  have hucd : NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) = cd V e := exp_eq_cd hh η
  have hnorm_e : ∀ k, ‖e k‖ = 1 := by
    intro k
    have : (-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ) =
        ((-(η * hh.eigenvalues k) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [he, this, Complex.norm_exp_ofReal_mul_I]
  have hse : ∀ k, star (e k) * e k = 1 := by
    intro k
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm_e k]
    norm_num
  have hes : ∀ k, e k * star (e k) = 1 := fun k => by rw [mul_comm]; exact hse k
  constructor
  · rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hse]
    rw [cd_const hVV', one_smul]
  · rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hes]
    rw [cd_const hVV', one_smul]

section circ

variable {n D r : ℕ} (c : Circuit n D r)

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

lemma gate_unitary (η : ℝ) (α : Loc c.size) :
    (c.gate η α)ᴴ * c.gate η α = 1 ∧ c.gate η α * (c.gate η α)ᴴ = 1 :=
  exp_herm_unitary (c.gen α) (c.gen_hermitian α) η

lemma F_smul (η : ℝ) (α : Loc c.size) (z : ℂ) (X : QOp n) : c.F η α (z • X) = z • c.F η α X := by
  show c.gate η α * (z • X) * (c.gate η α)ᴴ - z • X = z • (c.gate η α * X * (c.gate η α)ᴴ - X)
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma bnd_foldl {η a : ℝ} (ha : 0 ≤ a) (hF : ∀ α, Bnd (c.F η α) a) :
    ∀ (L : List (Loc c.size)) (acc : Map (Qb n) (Qb n)) (K0 : ℝ), 0 ≤ K0 → Bnd acc K0 →
      Bnd (L.foldl (fun acc α => c.F η α ∘ acc) acc) (a ^ L.length * K0)
  | [], acc, K0, _, h => by simpa using h
  | α :: L, acc, K0, hK0, h => by
    rw [List.foldl_cons, List.length_cons]
    have := bnd_foldl ha hF L (c.F η α ∘ acc) (a * K0) (mul_nonneg ha hK0) (bnd_comp (hF α) h ha)
    convert this using 1
    ring

lemma mem_locList (α : Loc c.size) : α ∈ locList c.size := by
  obtain ⟨t, x⟩ := α
  unfold locList
  rw [List.mem_flatMap]
  exact ⟨t, List.mem_finRange t, List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩⟩

lemma locList_nodup : (locList c.size).Nodup := by
  unfold locList
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => (List.nodup_finRange _).map (fun x y h => by
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h; exact h), ?_⟩
  refine (List.nodup_finRange D).pairwise_of_forall_ne fun t₁ _ t₂ _ hne => ?_
  rw [Function.onFun, List.disjoint_left]
  intro a ha hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, _, hy⟩ := List.mem_map.mp hb
  exact hne (congrArg Sigma.fst hy).symm

lemma filter_length (K : Finset (Loc c.size)) (p : Loc c.size → Bool)
    (hp : ∀ α, p α = true ↔ α ∈ K) : ((locList c.size).filter p).length = K.card := by
  classical
  have hnd := (locList_nodup c).filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext α
  rw [List.mem_toFinset, List.mem_filter, hp]
  exact ⟨fun h => h.2, fun h => ⟨mem_locList c α, h⟩⟩

lemma bnd_FB {η a : ℝ} (ha : 0 ≤ a) (hF : ∀ α, Bnd (c.F η α) a) (K : Finset (Loc c.size)) :
    Bnd (c.FB η K) (a ^ K.card) := by
  unfold Circuit.FB Circuit.ordComp
  have := bnd_foldl c ha hF ((locList c.size).filter fun α => α ∈ K) id 1 zero_le_one bnd_id
  rw [filter_length c K _ (fun α => by simp), mul_one] at this
  exact this

end circ


section expand

variable {n D r : ℕ} (c : Circuit n D r)

lemma Ad_comp (u v : QOp n) : (Ad u : Map (Qb n) (Qb n)) ∘ Ad v = Ad (u * v) := by
  funext X
  simp only [Function.comp_apply, Ad, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma Ad_one : (Ad (1 : QOp n) : Map (Qb n) (Qb n)) = id := by
  funext X
  simp [Ad]

lemma Ad_comp_sum {β : Type} (u : QOp n) (s : Finset β) (Φ : β → Map (Qb n) (Qb n)) :
    (Ad u : Map (Qb n) (Qb n)) ∘ (∑ b ∈ s, Φ b) = ∑ b ∈ s, (Ad u : Map (Qb n) (Qb n)) ∘ Φ b := by
  funext X
  simp only [Function.comp_apply, Finset.sum_apply, Ad, Matrix.mul_sum, Matrix.sum_mul]

lemma id_add_F (η : ℝ) (α : Loc c.size) : (id : Map (Qb n) (Qb n)) + c.F η α = Ad (c.gate η α) := by
  unfold Circuit.F
  abel

/-- Expansion of an ordered product of `id + F_α` over a list. -/
lemma expand (η : ℝ) : ∀ (L : List (Loc c.size)), L.Nodup → ∀ W : Finset (Loc c.size),
    (∀ α ∈ W, α ∈ L) →
    ∑ B ∈ W.powerset, (L.filter (fun α => decide (α ∈ B))).foldl
      (fun acc α => c.F η α ∘ acc) id =
      Ad ((L.map (fun α => if α ∈ W then c.gate η α else 1)).reverse.prod) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ W hW
    have hW0 : W = ∅ := by
      ext α; simp only [Finset.notMem_empty, iff_false]; intro h; exact absurd (hW α h) (by simp)
    subst hW0
    simp [Ad_one]
  | append_singleton L α ih =>
    intro hnd W hW
    have hαL : α ∉ L := by
      rw [List.nodup_append] at hnd
      intro h
      exact hnd.2.2 α h α (List.mem_singleton_self α) rfl
    have hndL : L.Nodup := (List.nodup_append.mp hnd).1
    have hfoldl : ∀ X : List (Loc c.size), (X ++ [α]).foldl (fun acc α => c.F η α ∘ acc) id =
        c.F η α ∘ X.foldl (fun acc α => c.F η α ∘ acc) id := by
      intro X; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprod : ((L ++ [α]).map (fun β => if β ∈ W then c.gate η β else 1)).reverse.prod =
        (if α ∈ W then c.gate η α else 1) *
          (L.map (fun β => if β ∈ W then c.gate η β else 1)).reverse.prod := by
      rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
    by_cases hαW : α ∈ W
    · set W' := W.erase α with hW'
      have hαW' : α ∉ W' := Finset.notMem_erase α W
      have hWins : W = insert α W' := (Finset.insert_erase hαW).symm
      have hW'L : ∀ β ∈ W', β ∈ L := by
        intro β hβ
        have hβW := Finset.mem_of_mem_erase hβ
        have hβα := Finset.ne_of_mem_erase hβ
        rcases List.mem_append.mp (hW β hβW) with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h) hβα
      have hmapL : L.map (fun β => if β ∈ W then c.gate η β else 1) =
          L.map (fun β => if β ∈ W' then c.gate η β else 1) := by
        refine List.map_congr_left fun β hβ => ?_
        have hβα : β ≠ α := fun h => hαL (h ▸ hβ)
        have : (β ∈ W) ↔ (β ∈ W') := by
          rw [hW', Finset.mem_erase]; exact ⟨fun h => ⟨hβα, h⟩, fun h => h.2⟩
        simp only [this]
      rw [hprod, if_pos hαW, hmapL, ← Ad_comp, ← ih hndL W' hW'L, Ad_comp_sum, hWins,
        Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Finset.mem_powerset] at hB
        have hαB : α ∉ B := fun h => hαW' (hB h)
        have hf1 : (L ++ [α]).filter (fun β => decide (β ∈ B)) =
            L.filter (fun β => decide (β ∈ B)) := by
          rw [List.filter_append]
          have : [α].filter (fun β => decide (β ∈ B)) = [] := by simp [hαB]
          rw [this, List.append_nil]
        have hf2 : (L ++ [α]).filter (fun β => decide (β ∈ insert α B)) =
            L.filter (fun β => decide (β ∈ B)) ++ [α] := by
          rw [List.filter_append]
          have h1 : [α].filter (fun β => decide (β ∈ insert α B)) = [α] := by simp
          rw [h1]
          congr 1
          refine List.filter_congr fun β hβ => ?_
          have hβα : β ≠ α := fun h => hαL (h ▸ hβ)
          simp [Finset.mem_insert, hβα]
        rw [hf1, hf2, hfoldl, ← id_add_F]
        funext X
        simp only [Function.comp_apply, Pi.add_apply, id]
      · intro B₁ hB₁ B₂ hB₂ heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hB₁ hB₂
        have h1 : α ∉ B₁ := fun h => hαW' (hB₁ h)
        have h2 : α ∉ B₂ := fun h => hαW' (hB₂ h)
        rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
        rw [heq]
      · rw [Finset.disjoint_left]
        intro B hB hB'
        rw [Finset.mem_powerset] at hB
        obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB'
        exact hαW' (hB (Finset.mem_insert_self α B'))
    · have hWL : ∀ β ∈ W, β ∈ L := by
        intro β hβ
        rcases List.mem_append.mp (hW β hβ) with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h ▸ hβ) hαW
      rw [hprod, if_neg hαW, Matrix.one_mul, ← ih hndL W hWL]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [Finset.mem_powerset] at hB
      have hαB : α ∉ B := fun h => hαW (hB h)
      have : (L ++ [α]).filter (fun β => decide (β ∈ B)) = L.filter (fun β => decide (β ∈ B)) := by
        rw [List.filter_append]
        have : [α].filter (fun β => decide (β ∈ B)) = [] := by simp [hαB]
        rw [this, List.append_nil]
      rw [this]

lemma FB_eq (η : ℝ) (B : Finset (Loc c.size)) :
    c.FB η B = ((locList c.size).filter (fun α => decide (α ∈ B))).foldl
      (fun acc α => c.F η α ∘ acc) id := by
  unfold Circuit.FB Circuit.ordComp
  congr 2

lemma sum_FB (η : ℝ) (W : Finset (Loc c.size)) :
    ∑ B ∈ W.powerset, c.FB η B =
      Ad (layeredProd (fun α => if α ∈ W then c.gate η α else 1)) := by
  simp only [FB_eq]
  exact expand c η (locList c.size) (locList_nodup c) W (fun α _ => mem_locList c α)

lemma layered_unitary (g : Loc c.size → QOp n) (hg : ∀ α, g α ∈ Matrix.unitaryGroup (Qb n) ℂ) :
    (layeredProd g)ᴴ * layeredProd g = 1 ∧ layeredProd g * (layeredProd g)ᴴ = 1 := by
  have hmem : layeredProd g ∈ Matrix.unitaryGroup (Qb n) ℂ := by
    unfold layeredProd
    apply Submonoid.list_prod_mem
    intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨α, _, rfl⟩ := hx
    exact hg α
  exact ⟨Matrix.mem_unitaryGroup_iff'.mp hmem, Matrix.mem_unitaryGroup_iff.mp hmem⟩

lemma gate_mem_unitary (η : ℝ) (W : Finset (Loc c.size)) (α : Loc c.size) :
    (if α ∈ W then c.gate η α else 1) ∈ Matrix.unitaryGroup (Qb n) ℂ := by
  split_ifs
  · rw [Matrix.mem_unitaryGroup_iff]; exact (gate_unitary c η α).2
  · exact one_mem _

end expand


section tw

variable {n D r : ℕ} (c : Circuit n D r) (Γ : SimpleGraph (Fin n)) (η : ℝ) (m : ℕ)

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

lemma TW_one (W : Finset (Loc c.size)) : c.TW Γ η m W 1 = ∑ B ∈ W.powerset, c.FB η B := by
  unfold Circuit.TW
  simp

lemma bnd_TW_one (W : Finset (Loc c.size)) : Bnd (c.TW Γ η m W 1) 1 := by
  rw [TW_one, sum_FB]
  have hu := layered_unitary c _ (gate_mem_unitary c η W)
  exact bnd_Ad hu.1 hu.2

lemma TW_univ_one : c.TW Γ η m Finset.univ 1 = Ad (c.unitary η) := by
  rw [TW_one, sum_FB]
  unfold Circuit.unitary
  congr 2
  funext α
  simp

lemma TW_univ_zero : c.TW Γ η m Finset.univ 0 = c.Tsmall Γ η m := by
  classical
  unfold Circuit.TW Circuit.Tsmall
  rw [Finset.powerset_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases h : AllComponentsSmall (c.interactionGraph Γ) B m
  · rw [if_pos h]
    have : c.nu Γ m B = 0 := by
      unfold Circuit.nu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro K _ ⟨hK, hmK⟩
      exact absurd (h K hK) (not_lt.mpr hmK)
    rw [this, pow_zero, one_smul]
  · rw [if_neg h]
    have : c.nu Γ m B ≠ 0 := by
      unfold Circuit.nu
      intro h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      apply h
      intro K hK
      by_contra hlt
      exact h0 (Finset.mem_univ K) ⟨hK, not_lt.mp hlt⟩
    rw [Complex.ofReal_zero, zero_pow this, zero_smul]

lemma bnd_TW {a : ℝ} (ha : 0 ≤ a) (hF : ∀ α, Bnd (c.F η α) a) (W : Finset (Loc c.size)) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Bnd (c.TW Γ η m W t) (∑ B : Finset (Loc c.size), a ^ B.card) := by
  unfold Circuit.TW
  have h := bnd_sum W.powerset _ _ (fun B _ => bnd_smul (bnd_FB c ha hF B) ((t : ℂ) ^ c.nu Γ m B))
  refine bnd_mono h ?_
  calc ∑ B ∈ W.powerset, ‖(t : ℂ) ^ c.nu Γ m B‖ * a ^ B.card
      ≤ ∑ B ∈ W.powerset, a ^ B.card := by
        refine Finset.sum_le_sum fun B _ => ?_
        have h1 : ‖(t : ℂ) ^ c.nu Γ m B‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact pow_le_one₀ ht.1 ht.2
        calc ‖(t : ℂ) ^ c.nu Γ m B‖ * a ^ B.card ≤ 1 * a ^ B.card :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg ha _)
          _ = a ^ B.card := one_mul _
    _ ≤ ∑ B : Finset (Loc c.size), a ^ B.card :=
        Finset.sum_le_univ_sum_of_nonneg fun B => pow_nonneg ha _

end tw




end CQAux39U

namespace CQAux39V

open CQAux39T CQAux39U
open scoped MatrixOrder ComplexOrder

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section bndh

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Stabilized trace-norm bound with reference `R`. -/
def BndH {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (f : Map a b)
    (K : ℝ) : Prop :=
  ∀ Y : Matrix (R × a) (R × a) ℂ, N (stab f Y) ≤ K * N Y

variable {a b e : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e]
  [DecidableEq e]

lemma stabH_comp (f : Map b e) (g : Map a b) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (f ∘ g) Y = stab f (stab g Y) := rfl

lemma stabH_add (f g : Map a b) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (f + g) Y = stab f Y + stab g Y := by
  ext i j; rfl

lemma stabH_smul (z : ℂ) (f : Map a b) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (z • f) Y = z • stab f Y := by
  ext i j; rfl

lemma stabH_sum {β : Type} (s : Finset β) (f : β → Map a b) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (∑ x ∈ s, f x) Y = ∑ x ∈ s, stab (f x) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, stabH_add, ih]

lemma bndH_comp {f : Map b e} {g : Map a b} {K L : ℝ} (hf : BndH (R := R) f K)
    (hg : BndH (R := R) g L) (hK : 0 ≤ K) : BndH (R := R) (f ∘ g) (K * L) := by
  intro Y
  rw [stabH_comp]
  calc N (stab f (stab g Y)) ≤ K * N (stab g Y) := hf _
    _ ≤ K * (L * N Y) := mul_le_mul_of_nonneg_left (hg Y) hK
    _ = K * L * N Y := by ring

lemma bndH_add {f g : Map a b} {K L : ℝ} (hf : BndH (R := R) f K) (hg : BndH (R := R) g L) :
    BndH (R := R) (f + g) (K + L) := by
  intro Y
  rw [stabH_add]
  calc N (stab f Y + stab g Y) ≤ N (stab f Y) + N (stab g Y) := tn_add _ _
    _ ≤ K * N Y + L * N Y := add_le_add (hf Y) (hg Y)
    _ = (K + L) * N Y := by ring

lemma bndH_zero : BndH (R := R) (0 : Map a b) 0 := by
  intro Y
  have : stab (0 : Map a b) Y = (0 : ℂ) • stab (0 : Map a b) Y := by
    rw [← stabH_smul, zero_smul]
  rw [this, tn_smul]
  simp

lemma bndH_sum {β : Type} (s : Finset β) (f : β → Map a b) (K : β → ℝ)
    (h : ∀ x ∈ s, BndH (R := R) (f x) (K x)) : BndH (R := R) (∑ x ∈ s, f x) (∑ x ∈ s, K x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bndH_zero (R := R) (a := a) (b := b))
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact bndH_add (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

lemma bndH_mono {f : Map a b} {K K' : ℝ} (hf : BndH (R := R) f K) (hKK : K ≤ K') :
    BndH (R := R) f K' := by
  intro Y
  exact (hf Y).trans (mul_le_mul_of_nonneg_right hKK (tn_nonneg _))

lemma bndH_id : BndH (R := R) (id : Map a a) 1 := by
  intro Y
  have : stab (id : Map a a) Y = Y := by ext i j; rfl
  rw [this, one_mul]

lemma stabH_Ad_sub (u : Matrix a a ℂ) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (Ad u - id) Y =
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) u * Y *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) u)ᴴ - Y := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  unfold RandomDimReduction.Channel.stabilize
  show (u * (Matrix.of fun x y => Y (i1, x) (j1, y)) * uᴴ -
      (Matrix.of fun x y => Y (i1, x) (j1, y))) i2 j2 = _
  simp only [Matrix.sub_apply, Matrix.of_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.mem_univ, if_true, star_mul', Finset.sum_mul]
  have hR : ∀ (x : R) (x1 : a), (∑ x2 : R, ∑ x3 : a, if i1 = x2 then u i2 x3 * Y (x2, x3) (x, x1) *
      star (if j1 = x then u j2 x1 else 0) else 0) =
      ∑ x3 : a, u i2 x3 * Y (i1, x3) (x, x1) * star (if j1 = x then u j2 x1 else 0) := by
    intro x x1
    rw [Finset.sum_eq_single i1]
    · simp
    · intro b' _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hR]
  have hR2 : (∑ x : R, ∑ x1 : a, ∑ x3 : a, u i2 x3 * Y (i1, x3) (x, x1) *
      star (if j1 = x then u j2 x1 else 0)) =
      ∑ x1 : a, ∑ x3 : a, u i2 x3 * Y (i1, x3) (j1, x1) * star (u j2 x1) := by
    rw [Finset.sum_eq_single j1]
    · simp only [if_true]
    · intro b' _ hb
      have : (j1 = b') = False := by simp [Ne.symm hb]
      simp only [this, if_false, star_zero, mul_zero, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR2]

end bndh


section gatebnd

variable {R : Type} [Fintype R] [DecidableEq R]

lemma bndH_gate_sub {ι : Type} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) (hh : h.IsHermitian)
    (hn : opNorm h ≤ 1) (η : ℝ) (hη : |η| ≤ Real.pi / 2) :
    BndH (R := R) (Ad (NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h)) - id)
      (2 * Real.sin |η|) := by
  set u := NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) with hu
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hVV' : V * Vᴴ = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  set e : ι → ℂ := fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ))
    with he
  have hucd : u = cd V e := exp_eq_cd hh η
  have hnorm_e : ∀ k, ‖e k‖ = 1 := by
    intro k
    have : (-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ) =
        ((-(η * hh.eigenvalues k) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [he, this, Complex.norm_exp_ofReal_mul_I]
  have hse : ∀ k, star (e k) * e k = 1 := by
    intro k
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm_e k]
    norm_num
  have hes : ∀ k, e k * star (e k) = 1 := fun k => by rw [mul_comm]; exact hse k
  have hu1 : uᴴ * u = 1 := by
    rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hse]
    rw [cd_const hVV', one_smul]
  have hu2 : u * uᴴ = 1 := by
    rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hes]
    rw [cd_const hVV', one_smul]
  set c : ℝ := Real.cos |η| with hc
  set s : ℝ := Real.sin |η| with hs
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η)
    (by linarith [Real.pi_pos])
  -- `(u − c)†(u − c) ≤ s²`
  have huc : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      (u - (c : ℂ) • 1)ᴴ * (u - (c : ℂ) • 1)).PosSemidef := by
    have e1 : u - (c : ℂ) • 1 = cd V (fun k => e k - c) := by
      rw [hucd, ← cd_const hVV' (c : ℂ), cd_sub]
    have e2 : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (u - (c : ℂ) • 1)ᴴ * (u - (c : ℂ) • 1)) =
        cd V (fun k => ((s ^ 2 - ‖e k - c‖ ^ 2 : ℝ) : ℂ)) := by
      rw [e1, cd_conjTranspose, cd_mul hVV, ← cd_const hVV', cd_sub]
      congr 1
      funext k
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [e2]
    unfold cd
    have hd : (Matrix.diagonal (fun k => ((s ^ 2 - ‖e k - c‖ ^ 2 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k
      rw [Complex.zero_le_real, sub_nonneg]
      exact norm_exp_sub_cos_sq η (hh.eigenvalues k) (eig_abs_le hh hn k) hη
    have := hd.conjTranspose_mul_mul_same Vᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at this
  -- the stabilized unitary `1 ⊗ u`
  set U : Matrix (R × ι) (R × ι) ℂ :=
    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) u with hU
  have hU1 : Uᴴ * U = 1 := by
    rw [hU, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu1, Matrix.one_kronecker_one]
  have hU2 : U * Uᴴ = 1 := by
    rw [hU, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu2, Matrix.one_kronecker_one]
  have hUc' : U - (c : ℂ) • (1 : Matrix (R × ι) (R × ι) ℂ) =
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) (u - (c : ℂ) • 1) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [hU, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]
  have hUc : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix (R × ι) (R × ι) ℂ) -
      (U - (c : ℂ) • 1)ᴴ * (U - (c : ℂ) • 1)).PosSemidef := by
    rw [hUc', Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have e3 : ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix (R × ι) (R × ι) ℂ) =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ)
          (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
      rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
    rw [e3]
    have e4 : Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ)
          (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) -
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ)
          ((u - (c : ℂ) • 1)ᴴ * (u - (c : ℂ) • 1)) =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ)
          (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (u - (c : ℂ) • 1)ᴴ * (u - (c : ℂ) • 1)) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, mul_sub]
    rw [e4]
    exact Matrix.PosSemidef.one.kronecker huc
  intro Y
  rw [stabH_Ad_sub]
  have := conj_sub_bound U Y hU1 hU2 (c : ℂ) s hs0 hUc
  simpa using this

lemma bndH_Ad_unitary {ι : Type} [Fintype ι] [DecidableEq ι] {u : Matrix ι ι ℂ}
    (hu1 : uᴴ * u = 1) (hu2 : u * uᴴ = 1) : BndH (R := R) (Ad u) 1 := by
  intro Y
  have e : (Ad u : Map ι ι) = (Ad u - id) + id := (sub_add_cancel _ _).symm
  have hY : stab (Ad u) Y = Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) u * Y *
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) u)ᴴ := by
    rw [e, stabH_add, stabH_Ad_sub]
    have : stab (id : Map ι ι) Y = Y := by ext i j; rfl
    rw [this, sub_add_cancel]
  rw [hY, one_mul]
  apply tn_conj_unitary
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu1, Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu2, Matrix.one_kronecker_one]

end gatebnd


section kraus

variable {R : Type} [Fintype R] [DecidableEq R]
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma stabH_Ad_rect (K : Matrix b a ℂ) (Y : Matrix (R × a) (R × a) ℂ) :
    stab (Ad K : Map a b) Y =
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) K * Y *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) K)ᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  unfold RandomDimReduction.Channel.stabilize
  show (K * (Matrix.of fun x y => Y (i1, x) (j1, y)) * Kᴴ) i2 j2 = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.mem_univ, if_true, star_mul', Finset.sum_mul]
  have hR : ∀ (x : R) (x1 : a), (∑ x2 : R, ∑ x3 : a, if i1 = x2 then K i2 x3 * Y (x2, x3) (x, x1) *
      star (if j1 = x then K j2 x1 else 0) else 0) =
      ∑ x3 : a, K i2 x3 * Y (i1, x3) (x, x1) * star (if j1 = x then K j2 x1 else 0) := by
    intro x x1
    rw [Finset.sum_eq_single i1]
    · simp
    · intro b' _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hR]
  have hR2 : (∑ x : R, ∑ x1 : a, ∑ x3 : a, K i2 x3 * Y (i1, x3) (x, x1) *
      star (if j1 = x then K j2 x1 else 0)) =
      ∑ x1 : a, ∑ x3 : a, K i2 x3 * Y (i1, x3) (j1, x1) * star (K j2 x1) := by
    rw [Finset.sum_eq_single j1]
    · simp only [if_true]
    · intro b' _ hb
      have : (j1 = b') = False := by simp [Ne.symm hb]
      simp only [this, if_false, star_zero, mul_zero, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR2]

/-- The Kraus bound with orthogonal projections. -/
lemma tn_kraus_orth {ι0 : Type} [DecidableEq ι0] (Ω : Finset ι0) {m k : Type} [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] (G : ι0 → Matrix k m ℂ) (P : ι0 → Matrix m m ℂ)
    (hP : ∀ s, (P s)ᴴ = P s) (hPP : ∀ s t, P s * P t = if s = t then P s else 0)
    (hG1 : ∀ s, G s * (G s)ᴴ = 1) (hG2 : ∀ s, (1 - (G s)ᴴ * G s).PosSemidef)
    (Y : Matrix m m ℂ) :
    N (∑ s ∈ Ω, (G s * P s) * Y * (G s * P s)ᴴ) ≤ N Y := by
  have hAh : ∀ s, (G s * P s)ᴴ = P s * (G s)ᴴ := fun s => by
    rw [Matrix.conjTranspose_mul, hP]
  simp only [hAh]
  set Z := ∑ s ∈ Ω, (G s * P s) * Y * (P s * (G s)ᴴ) with hZ
  set W := polW Z with hWdef
  have hW := one_sub_WWs_psd Z
  rw [← hWdef] at hW
  set X : Matrix m m ℂ := ∑ s ∈ Ω, (P s * (G s)ᴴ) * W * (G s * P s) with hX
  have hXh : Xᴴ = ∑ s ∈ Ω, (P s * (G s)ᴴ) * Wᴴ * (G s * P s) := by
    rw [hX, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP, Matrix.mul_assoc]
  have htr : (Wᴴ * Z).trace = (Xᴴ * Y).trace := by
    rw [hZ, hXh, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show Wᴴ * (G s * P s * Y * (P s * (G s)ᴴ)) = (Wᴴ * (G s * P s) * Y) * (P s * (G s)ᴴ) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hAA : ∀ s t, (G s * P s) * (P t * (G t)ᴴ) = if s = t then G s * P s * (G s)ᴴ else 0 := by
    intro s t
    rw [show G s * P s * (P t * (G t)ᴴ) = G s * (P s * P t) * (G t)ᴴ by simp only [Matrix.mul_assoc],
      hPP]
    split_ifs with h
    · subst h; simp only [Matrix.mul_assoc]
    · simp
  have hXX : X * Xᴴ = ∑ s ∈ Ω, (P s * (G s)ᴴ) * W * (G s * P s * (G s)ᴴ) * Wᴴ * (G s * P s) := by
    rw [hXh, hX, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single s]
    · rw [show P s * (G s)ᴴ * W * (G s * P s) * (P s * (G s)ᴴ * Wᴴ * (G s * P s)) =
          P s * (G s)ᴴ * W * ((G s * P s) * (P s * (G s)ᴴ)) * Wᴴ * (G s * P s) by
        simp only [Matrix.mul_assoc], hAA, if_pos rfl]
    · intro t _ hts
      rw [show P s * (G s)ᴴ * W * (G s * P s) * (P t * (G t)ᴴ * Wᴴ * (G t * P t)) =
          P s * (G s)ᴴ * W * ((G s * P s) * (P t * (G t)ᴴ)) * Wᴴ * (G t * P t) by
        simp only [Matrix.mul_assoc], hAA, if_neg (Ne.symm hts)]
      simp
    · intro h; exact absurd hs h
  set Q := ∑ s ∈ Ω, P s with hQ
  have hQh : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun s _ => hP s
  have hQQ : Q * Q = Q := by
    rw [hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single s]
    · rw [hPP, if_pos rfl]
    · intro t _ hts; rw [hPP, if_neg (Ne.symm hts)]
    · intro h; exact absurd hs h
  have hPs : ∀ s, P s * P s = P s := fun s => by rw [hPP, if_pos rfl]
  have hterm : ∀ s, P s - (P s * (G s)ᴴ) * W * (G s * P s * (G s)ᴴ) * Wᴴ * (G s * P s) =
      P s * (1 - (G s)ᴴ * G s) * P s + (P s * (G s)ᴴ) * (1 - W * Wᴴ) * (G s * P s) +
        (P s * (G s)ᴴ) * W * (G s * (1 - P s) * (G s)ᴴ) * Wᴴ * (G s * P s) := by
    intro s
    have e1 : G s * (G s)ᴴ = 1 := hG1 s
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    have e2 : ∀ M : Matrix m m ℂ, P s * (P s * M) = P s * M := by
      intro M; rw [← Matrix.mul_assoc, hPs]
    have e3 : ∀ M : Matrix k m ℂ, G s * ((G s)ᴴ * M) = M := by
      intro M; rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
    simp only [e2, e3, hPs]
    abel
  have hdecomp : 1 - X * Xᴴ = (1 - Q) + ∑ s ∈ Ω, (P s * (1 - (G s)ᴴ * G s) * P s +
      (P s * (G s)ᴴ) * (1 - W * Wᴴ) * (G s * P s) +
        (P s * (G s)ᴴ) * W * (G s * (1 - P s) * (G s)ᴴ) * Wᴴ * (G s * P s)) := by
    rw [hXX, hQ, ← Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib]
    abel
  have hpsd : (1 - X * Xᴴ).PosSemidef := by
    rw [hdecomp]
    refine (one_sub_proj_psd hQh hQQ).add (Matrix.posSemidef_sum _ fun s _ => ?_)
    have h0 : (P s * (1 - (G s)ᴴ * G s) * P s).PosSemidef := by
      have := (hG2 s).conjTranspose_mul_mul_same (P s)
      rwa [hP] at this
    have h1 : ((P s * (G s)ᴴ) * (1 - W * Wᴴ) * (G s * P s)).PosSemidef := by
      have := hW.conjTranspose_mul_mul_same (G s * P s)
      rwa [hAh] at this
    have h2 : ((P s * (G s)ᴴ) * W * (G s * (1 - P s) * (G s)ᴴ) * Wᴴ * (G s * P s)).PosSemidef := by
      have hc : (1 - P s).PosSemidef := one_sub_proj_psd (hP s) (hPs s)
      have := (hc.mul_mul_conjTranspose_same (G s)).conjTranspose_mul_mul_same (Wᴴ * (G s * P s))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAh] at this
      convert this using 1
      simp only [Matrix.mul_assoc]
    exact (h0.add h1).add h2
  rw [traceNorm_eq_polW, ← hWdef, htr]
  exact (Complex.re_le_norm _).trans (hold_contr X Y hpsd)

end kraus


section isom

lemma tn_isometry {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (K : Matrix k m ℂ) (hK : Kᴴ * K = 1) (Y : Matrix m m ℂ) : N (K * Y * Kᴴ) ≤ N Y := by
  set Z := K * Y * Kᴴ with hZ
  set W := polW Z with hWdef
  have hW := one_sub_WWs_psd Z
  rw [← hWdef] at hW
  set X := Kᴴ * W * K with hX
  have htr : (Wᴴ * Z).trace = (Xᴴ * Y).trace := by
    rw [hZ, hX, show Wᴴ * (K * Y * Kᴴ) = (Wᴴ * K * Y) * Kᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hKK : (1 - K * Kᴴ).PosSemidef := by
    apply one_sub_proj_psd
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · rw [show K * Kᴴ * (K * Kᴴ) = K * (Kᴴ * K) * Kᴴ by simp only [Matrix.mul_assoc], hK,
        Matrix.mul_one]
  have hpsd : (1 - X * Xᴴ).PosSemidef := by
    have e : 1 - X * Xᴴ = Kᴴ * (1 - W * Wᴴ) * K + (Kᴴ * W) * (1 - K * Kᴴ) * (Kᴴ * W)ᴴ := by
      rw [hX]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [hK]
      abel
    rw [e]
    exact (hW.conjTranspose_mul_mul_same K).add (hKK.mul_mul_conjTranspose_same (Kᴴ * W))
  rw [traceNorm_eq_polW, ← hWdef, htr]
  exact (Complex.re_le_norm _).trans (hold_contr X Y hpsd)

variable {R : Type} [Fintype R] [DecidableEq R]

lemma bndH_isometry {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (K : Matrix b a ℂ) (hK : Kᴴ * K = 1) : BndH (R := R) (Ad K : Map a b) 1 := by
  intro Y
  rw [stabH_Ad_rect, one_mul]
  apply tn_isometry
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hK, Matrix.one_kronecker_one]

end isom


section synd

variable {n : ℕ} (C : StabilizerCode n)

lemma gen_herm (j : Fin C.m) : (C.gen j)ᴴ = C.gen j := by
  rw [CQAux39.gen_eq, Matrix.conjTranspose_smul, CQAux39.pauliOp_conjTranspose]
  congr 1
  unfold CQAux39.gsign
  split_ifs <;> simp

lemma fac_herm (t : Fin C.m → Bool) (j : Fin C.m) : (CQAux39.fac C t j)ᴴ = CQAux39.fac C t j := by
  unfold CQAux39.fac
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, gen_herm]
  congr 1
  · simp
  · congr 2
    split_ifs <;> simp

variable (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i)
include hcomm

lemma synProj_herm (t : Fin C.m → Bool) : (C.synProj t)ᴴ = C.synProj t := by
  rw [CQAux39.synProj_eq, Matrix.conjTranspose_list_prod, List.map_ofFn]
  have hf : (Matrix.conjTranspose ∘ CQAux39.fac C t) = CQAux39.fac C t := by
    funext j; exact fac_herm C t j
  rw [hf]
  have hpw : (List.ofFn (CQAux39.fac C t)).reverse.Pairwise Commute := by
    rw [List.pairwise_reverse, List.pairwise_ofFn]
    intro i k _
    exact CQAux39.fac_comm C hcomm t t k i
  exact (List.reverse_perm _).prod_eq' hpw

lemma synProj_mul_gen (t : Fin C.m → Bool) (j : Fin C.m) :
    C.synProj t * C.gen j = CQAux39.bsign (t j) • C.synProj t := by
  rw [← (CQAux39.gen_comm_synProj C hcomm t j).eq, CQAux39.gen_mul_synProj C hcomm]

lemma synProj_idem (t : Fin C.m → Bool) : C.synProj t * C.synProj t = C.synProj t := by
  have hfac : ∀ j, C.synProj t * CQAux39.fac C t j = C.synProj t := by
    intro j
    unfold CQAux39.fac
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, synProj_mul_gen C hcomm,
      smul_smul]
    have : (if t j = true then (-1 : ℂ) else 1) * CQAux39.bsign (t j) = 1 := by
      unfold CQAux39.bsign; split_ifs <;> norm_num
    rw [this, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  have key : ∀ (k : ℕ) (f : Fin k → QOp n), (∀ i, C.synProj t * f i = C.synProj t) →
      C.synProj t * (List.ofFn f).prod = C.synProj t := by
    intro k
    induction k with
    | zero => intro f _; simp
    | succ k ih =>
      intro f hf
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc, hf 0]
      exact ih _ (fun i => hf i.succ)
  conv_lhs => rw [CQAux39.synProj_eq C t]
  exact key _ _ hfac

lemma synProj_orth (s t : Fin C.m → Bool) (hst : s ≠ t) : C.synProj s * C.synProj t = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ t j := Function.ne_iff.mp hst
  have h1 : C.gen j * (C.synProj s * C.synProj t) =
      CQAux39.bsign (s j) • (C.synProj s * C.synProj t) := by
    rw [← Matrix.mul_assoc, CQAux39.gen_mul_synProj C hcomm, Matrix.smul_mul]
  have h2 : C.gen j * (C.synProj s * C.synProj t) =
      CQAux39.bsign (t j) • (C.synProj s * C.synProj t) := by
    rw [← Matrix.mul_assoc, (CQAux39.gen_comm_synProj C hcomm s j).eq, Matrix.mul_assoc,
      CQAux39.gen_mul_synProj C hcomm, Matrix.mul_smul]
  rw [h1] at h2
  have h3 : (CQAux39.bsign (s j) - CQAux39.bsign (t j)) • (C.synProj s * C.synProj t) = 0 := by
    rw [sub_smul, h2, sub_self]
  have h4 : CQAux39.bsign (s j) - CQAux39.bsign (t j) ≠ 0 := by
    unfold CQAux39.bsign
    cases hs : s j <;> cases ht : t j <;> simp_all <;> norm_num
  exact (smul_eq_zero.mp h3).resolve_left h4

lemma proj_mul (s t : C.Syn) : C.proj s * C.proj t = if s = t then C.proj s else 0 := by
  unfold StabilizerCode.proj
  split_ifs with h
  · subst h; exact synProj_idem C hcomm s.1
  · exact synProj_orth C hcomm s.1 t.1 (fun h' => h (Subtype.ext h'))

end synd

section rom

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n : ℕ} (C : StabilizerCode n)

lemma mwBlock_eq (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i) (Cs : C.Syn → PauliWord n)
    (s : C.Syn) :
    C.mwBlock Cs s = Ad (C.Vᴴ * (pauliOp (Cs s))ᴴ * C.proj s) := by
  funext Y
  simp only [StabilizerCode.mwBlock, Ad, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hP : (C.proj s)ᴴ = C.proj s := synProj_herm C hcomm s.1
  rw [hP]
  simp only [Matrix.mul_assoc]

lemma bndH_Rom (hC : C.IsValid) (Cs : C.Syn → PauliWord n) (Ω : Finset C.Syn) :
    BndH (R := R) (∑ s ∈ Ω, C.mwBlock Cs s) 1 := by
  classical
  obtain ⟨hcomm, hVV, hVV'⟩ := hC
  intro Y
  set G : C.Syn → Matrix (Lq C.k) (Qb n) ℂ := fun s => C.Vᴴ * (pauliOp (Cs s))ᴴ
  have hstab : stab (∑ s ∈ Ω, C.mwBlock Cs s) Y = ∑ s ∈ Ω,
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) (G s) *
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) (C.proj s)) * Y *
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) (G s) *
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) (C.proj s))ᴴ := by
    rw [stabH_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mwBlock_eq C hcomm, stabH_Ad_rect, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hstab, one_mul]
  have hPh : ∀ s : C.Syn, (C.proj s)ᴴ = C.proj s := fun s => synProj_herm C hcomm s.1
  apply tn_kraus_orth
  · intro s
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPh]
  · intro s t
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, proj_mul C hcomm]
    split_ifs
    · rfl
    · ext p q; simp [Matrix.kroneckerMap_apply]
  · intro s
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    have : G s * (G s)ᴴ = 1 := by
      simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        CQAux39.pauliOp_conjTranspose]
      rw [show C.Vᴴ * pauliOp (Cs s) * (pauliOp (Cs s) * C.V) =
        C.Vᴴ * (pauliOp (Cs s) * pauliOp (Cs s)) * C.V by simp only [Matrix.mul_assoc],
        CQAux39.pauliOp_sq, Matrix.mul_one, hVV]
    rw [this, Matrix.one_kronecker_one]
  · intro s
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    have e : (1 : Matrix (R × Qb n) (R × Qb n) ℂ) -
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) ((G s)ᴴ * G s) =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix R R ℂ) (1 - (G s)ᴴ * G s) := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]
    rw [e]
    refine Matrix.PosSemidef.one.kronecker ?_
    apply one_sub_proj_psd
    · simp [G, Matrix.conjTranspose_mul]
    · simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        CQAux39.pauliOp_conjTranspose]
      rw [show pauliOp (Cs s) * C.V * (C.Vᴴ * pauliOp (Cs s)) *
          (pauliOp (Cs s) * C.V * (C.Vᴴ * pauliOp (Cs s))) =
          pauliOp (Cs s) * C.V * (C.Vᴴ * (pauliOp (Cs s) * pauliOp (Cs s)) * C.V) *
            (C.Vᴴ * pauliOp (Cs s)) by simp only [Matrix.mul_assoc],
        CQAux39.pauliOp_sq, Matrix.mul_one, hVV, Matrix.mul_one]

end rom


section fjt

variable {n D r : ℕ} (c : Circuit n D r) (η : ℝ)

/-- Composition along a list, first element applied first. -/
def foldF (f : Loc c.size → Map (Qb n) (Qb n)) (L : List (Loc c.size)) : Map (Qb n) (Qb n) :=
  L.foldl (fun acc α => f α ∘ acc) id

lemma foldF_concat (f : Loc c.size → Map (Qb n) (Qb n)) (L : List (Loc c.size))
    (α : Loc c.size) : foldF c f (L ++ [α]) = f α ∘ foldF c f L := by
  unfold foldF
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The factor at a location: `F_α` on `T`, `Ad u_α` on `O`, `id` elsewhere. -/
noncomputable def Gfac (T O : Finset (Loc c.size)) (α : Loc c.size) : Map (Qb n) (Qb n) :=
  if α ∈ T then c.F η α else if α ∈ O then Ad (c.gate η α) else id

lemma F_comp_sum {β : Type} (α : Loc c.size) (s : Finset β) (Φ : β → Map (Qb n) (Qb n)) :
    c.F η α ∘ (∑ b ∈ s, Φ b) = ∑ b ∈ s, c.F η α ∘ Φ b := by
  funext X
  simp only [Function.comp_apply, Finset.sum_apply, Circuit.F, Pi.sub_apply, Ad, id,
    Matrix.mul_sum, Matrix.sum_mul, Finset.sum_sub_distrib]

lemma expandT (T : Finset (Loc c.size)) : ∀ (L : List (Loc c.size)), L.Nodup →
    ∀ O : Finset (Loc c.size), Disjoint T O → (∀ α ∈ O, α ∈ L) →
    ∑ B ∈ O.powerset, (L.filter (fun α => decide (α ∈ T ∪ B))).foldl
      (fun acc α => c.F η α ∘ acc) id = foldF c (Gfac c η T O) L := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ O _ hO
    have hO0 : O = ∅ := by
      ext α; simp only [Finset.notMem_empty, iff_false]; intro h; exact absurd (hO α h) (by simp)
    subst hO0
    simp [foldF]
  | append_singleton L α ih =>
    intro hnd O hTO hO
    have hαL : α ∉ L := by
      rw [List.nodup_append] at hnd
      intro h
      exact hnd.2.2 α h α (List.mem_singleton_self α) rfl
    have hndL : L.Nodup := (List.nodup_append.mp hnd).1
    have hfoldl : ∀ X : List (Loc c.size), (X ++ [α]).foldl (fun acc α => c.F η α ∘ acc) id =
        c.F η α ∘ X.foldl (fun acc α => c.F η α ∘ acc) id := by
      intro X; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldF_concat]
    by_cases hαT : α ∈ T
    · have hαO : α ∉ O := Finset.disjoint_left.mp hTO hαT
      have hOL : ∀ β ∈ O, β ∈ L := by
        intro β hβ
        rcases List.mem_append.mp (hO β hβ) with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h ▸ hβ) hαO
      have hG : Gfac c η T O α = c.F η α := by simp [Gfac, hαT]
      rw [hG, ← ih hndL O hTO hOL, F_comp_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have : (L ++ [α]).filter (fun β => decide (β ∈ T ∪ B)) =
          L.filter (fun β => decide (β ∈ T ∪ B)) ++ [α] := by
        rw [List.filter_append]
        congr 1
        simp [hαT]
      rw [this, hfoldl]
    · by_cases hαO : α ∈ O
      · set O' := O.erase α with hO'
        have hαO' : α ∉ O' := Finset.notMem_erase α O
        have hOins : O = insert α O' := (Finset.insert_erase hαO).symm
        have hO'L : ∀ β ∈ O', β ∈ L := by
          intro β hβ
          have hβO := Finset.mem_of_mem_erase hβ
          have hβα := Finset.ne_of_mem_erase hβ
          rcases List.mem_append.mp (hO β hβO) with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h) hβα
        have hTO' : Disjoint T O' := Finset.disjoint_of_subset_right (Finset.erase_subset α O) hTO
        have hGL : foldF c (Gfac c η T O) L = foldF c (Gfac c η T O') L := by
          unfold foldF
          apply List.foldl_ext
          intro acc β hβ
          have hβα : β ≠ α := fun h => hαL (h ▸ hβ)
          have : (β ∈ O) ↔ (β ∈ O') := by
            rw [hO', Finset.mem_erase]; exact ⟨fun h => ⟨hβα, h⟩, fun h => h.2⟩
          simp only [Gfac, this]
        have hG : Gfac c η T O α = Ad (c.gate η α) := by simp [Gfac, hαT, hαO]
        rw [hG, hGL, ← ih hndL O' hTO' hO'L, ← CQAux39U.id_add_F, hOins, Finset.powerset_insert,
          Finset.sum_union, Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          have hdist : ((id : Map (Qb n) (Qb n)) + c.F η α) ∘
              (∑ B ∈ O'.powerset, (L.filter (fun β => decide (β ∈ T ∪ B))).foldl
                (fun acc α => c.F η α ∘ acc) id) =
              ∑ B ∈ O'.powerset, ((L.filter (fun β => decide (β ∈ T ∪ B))).foldl
                (fun acc α => c.F η α ∘ acc) id + c.F η α ∘
                (L.filter (fun β => decide (β ∈ T ∪ B))).foldl (fun acc α => c.F η α ∘ acc) id) := by
            rw [Finset.sum_add_distrib, ← F_comp_sum]
            funext X
            simp only [Function.comp_apply, Pi.add_apply, id]
          rw [hdist]
          refine Finset.sum_congr rfl fun B hB => ?_
          rw [Finset.mem_powerset] at hB
          have hαB : α ∉ B := fun h => hαO' (hB h)
          have hf1 : (L ++ [α]).filter (fun β => decide (β ∈ T ∪ B)) =
              L.filter (fun β => decide (β ∈ T ∪ B)) := by
            rw [List.filter_append]
            have : [α].filter (fun β => decide (β ∈ T ∪ B)) = [] := by simp [hαT, hαB]
            rw [this, List.append_nil]
          have hf2 : (L ++ [α]).filter (fun β => decide (β ∈ T ∪ insert α B)) =
              L.filter (fun β => decide (β ∈ T ∪ B)) ++ [α] := by
            rw [List.filter_append]
            have h1 : [α].filter (fun β => decide (β ∈ T ∪ insert α B)) = [α] := by simp
            rw [h1]
            congr 1
            refine List.filter_congr fun β hβ => ?_
            have hβα : β ≠ α := fun h => hαL (h ▸ hβ)
            simp [Finset.mem_union, Finset.mem_insert, hβα]
          rw [hf1, hf2, hfoldl]
        · intro B₁ hB₁ B₂ hB₂ heq
          rw [Finset.mem_coe, Finset.mem_powerset] at hB₁ hB₂
          have h1 : α ∉ B₁ := fun h => hαO' (hB₁ h)
          have h2 : α ∉ B₂ := fun h => hαO' (hB₂ h)
          rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, heq]
        · rw [Finset.disjoint_left]
          intro B hB hB'
          rw [Finset.mem_powerset] at hB
          obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB'
          exact hαO' (hB (Finset.mem_insert_self α B'))
      · have hOL : ∀ β ∈ O, β ∈ L := by
          intro β hβ
          rcases List.mem_append.mp (hO β hβ) with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h ▸ hβ) hαO
        have hG : Gfac c η T O α = id := by simp [Gfac, hαT, hαO]
        rw [hG, Function.id_comp, ← ih hndL O hTO hOL]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Finset.mem_powerset] at hB
        have hαB : α ∉ B := fun h => hαO (hB h)
        have : (L ++ [α]).filter (fun β => decide (β ∈ T ∪ B)) =
            L.filter (fun β => decide (β ∈ T ∪ B)) := by
          rw [List.filter_append]
          have : [α].filter (fun β => decide (β ∈ T ∪ B)) = [] := by simp [hαT, hαB]
          rw [this, List.append_nil]
        rw [this]

end fjt


section fjtbnd

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n D r : ℕ} (c : Circuit n D r) (η : ℝ)

lemma bndH_F (hη : |η| ≤ Real.pi / 2) (α : Loc c.size) :
    BndH (R := R) (c.F η α) (2 * Real.sin |η|) := by
  unfold Circuit.F Circuit.gate
  exact bndH_gate_sub (c.gen α) (c.gen_hermitian α) (c.gen_norm α) η hη

lemma bndH_gate (α : Loc c.size) : BndH (R := R) (Ad (c.gate η α)) 1 :=
  bndH_Ad_unitary (CQAux39U.gate_unitary c η α).1 (CQAux39U.gate_unitary c η α).2

lemma bndH_foldF (hη : |η| ≤ Real.pi / 2) (T O : Finset (Loc c.size)) :
    ∀ L : List (Loc c.size), BndH (R := R) (foldF c (Gfac c η T O) L)
      ((2 * Real.sin |η|) ^ (L.filter (fun α => decide (α ∈ T))).length) := by
  have ha : 0 ≤ 2 * Real.sin |η| := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η) (by linarith [Real.pi_pos])
    linarith
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    simp only [List.filter_nil, List.length_nil, pow_zero]
    exact bndH_id
  | append_singleton L α ih =>
    rw [foldF_concat, List.filter_append]
    by_cases hαT : α ∈ T
    · have : [α].filter (fun β => decide (β ∈ T)) = [α] := by simp [hαT]
      rw [this, List.length_append, List.length_singleton, pow_succ, mul_comm]
      have hG : Gfac c η T O α = c.F η α := by simp [Gfac, hαT]
      rw [hG]
      exact bndH_comp (bndH_F c η hη α) ih ha
    · have : [α].filter (fun β => decide (β ∈ T)) = [] := by simp [hαT]
      rw [this, List.append_nil]
      have h1 : BndH (R := R) (Gfac c η T O α) 1 := by
        unfold Gfac
        rw [if_neg hαT]
        split_ifs
        · exact bndH_gate c η α
        · exact bndH_id
      have := bndH_comp h1 ih zero_le_one
      rwa [one_mul] at this

lemma FJT_eq (T O : Finset (Loc c.size)) (hTO : Disjoint T O) :
    ∑ B ∈ O.powerset, c.FB η (T ∪ B) = foldF c (Gfac c η T O) (locList c.size) := by
  simp only [CQAux39U.FB_eq]
  exact expandT c η T (locList c.size) (CQAux39U.locList_nodup c) O hTO
    (fun α _ => CQAux39U.mem_locList c α)

lemma bndH_FJT (hη : |η| ≤ Real.pi / 2) (T O : Finset (Loc c.size)) (hTO : Disjoint T O) :
    BndH (R := R) (∑ B ∈ O.powerset, c.FB η (T ∪ B)) ((2 * Real.sin |η|) ^ T.card) := by
  rw [FJT_eq c η T O hTO]
  have := bndH_foldF (R := R) c η hη T O (locList c.size)
  rwa [CQAux39U.filter_length c T _ (fun α => by simp)] at this

end fjtbnd


section lcc

variable {n D r d : ℕ} (C : StabilizerCode n) (c : Circuit n D r) (Cs : C.Syn → PauliWord n)
  (J : Finset (Finset (Fin n)))

/-- The qubits of `J`. -/
def Jset : Finset (Fin n) := J.biUnion id

open Classical in
/-- The outer boundary of `J`. -/
noncomputable def bdry : Finset (Fin n) :=
  Finset.univ.filter fun y => y ∉ Jset J ∧ ∃ x ∈ Jset J, C.checkGraph.Adj x y

open Classical in
/-- Locations touching a set of qubits. -/
noncomputable def touch (X : Finset (Fin n)) : Finset (Loc c.size) :=
  Finset.univ.filter fun α => ¬ Disjoint (c.supp α) X

open Classical in
/-- The admissible syndromes for `T`. -/
noncomputable def SigJ (T : Finset (Loc c.size)) : Finset C.Syn :=
  Finset.univ.filter fun s => Jset J \ c.suppSet T ⊆ pauliSupp (Cs s) ∧
    Disjoint (pauliSupp (Cs s)) (bdry C J)

lemma mem_Jset {x : Fin n} : x ∈ Jset J ↔ ∃ K ∈ J, x ∈ K := by
  simp [Jset]

lemma mem_suppSet {B : Finset (Loc c.size)} {x : Fin n} : x ∈ c.suppSet B ↔ ∃ α ∈ B, x ∈ c.supp α := by
  simp [Circuit.suppSet]

lemma lcc_iff (hJc : C.IsCompatible d J) (B : Finset (Loc c.size)) (s : C.Syn) :
    C.LargeComponentsContain c Cs d J B s ↔
      Disjoint B (touch c (bdry C J)) ∧ s ∈ SigJ C c Cs J (B ∩ touch c (Jset J)) := by
  constructor
  · intro h
    have hJS : ∀ x ∈ Jset J, x ∈ C.suppBs c Cs B s := by
      intro x hx
      obtain ⟨K, hK, hxK⟩ := (mem_Jset J).mp hx
      exact (h K hK).1.1 hxK
    have hSb : ∀ y ∈ C.suppBs c Cs B s, y ∉ bdry C J := by
      intro y hy hyb
      simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and] at hyb
      obtain ⟨hyJ, x, hxJ, hadj⟩ := hyb
      obtain ⟨K, hK, hxK⟩ := (mem_Jset J).mp hxJ
      have hyK : y ∉ K := fun h' => hyJ ((mem_Jset J).mpr ⟨K, hK, h'⟩)
      exact (h K hK).1.2.2 x hxK y hy hyK hadj
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro α hαB hαT
      simp only [touch, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.not_disjoint_iff] at hαT
      obtain ⟨y, hyα, hyb⟩ := hαT
      have : y ∈ C.suppBs c Cs B s := by
        unfold StabilizerCode.suppBs
        exact Finset.mem_union_left _ ((mem_suppSet c).mpr ⟨α, hαB, hyα⟩)
      exact hSb y this hyb
    · simp only [SigJ, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        have hxS := hJS x hx.1
        unfold StabilizerCode.suppBs at hxS
        rcases Finset.mem_union.mp hxS with h1 | h1
        · exfalso
          obtain ⟨α, hαB, hxα⟩ := (mem_suppSet c).mp h1
          apply hx.2
          refine (mem_suppSet c).mpr ⟨α, Finset.mem_inter.mpr ⟨hαB, ?_⟩, hxα⟩
          simp only [touch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff]
          exact ⟨x, hxα, hx.1⟩
        · exact h1
      · rw [Finset.disjoint_left]
        intro y hy hyb
        apply hSb y _ hyb
        unfold StabilizerCode.suppBs
        exact Finset.mem_union_right _ hy
  · rintro ⟨hB, hs⟩
    simp only [SigJ, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hs1, hs2⟩ := hs
    intro K hK
    refine ⟨⟨?_, (hJc.1 K hK).1, ?_⟩, (hJc.1 K hK).2⟩
    · intro x hxK
      have hxJ : x ∈ Jset J := (mem_Jset J).mpr ⟨K, hK, hxK⟩
      unfold StabilizerCode.suppBs
      by_cases hxT : x ∈ c.suppSet (B ∩ touch c (Jset J))
      · obtain ⟨α, hα, hxα⟩ := (mem_suppSet c).mp hxT
        exact Finset.mem_union_left _ ((mem_suppSet c).mpr ⟨α, (Finset.mem_inter.mp hα).1, hxα⟩)
      · exact Finset.mem_union_right _ (hs1 (Finset.mem_sdiff.mpr ⟨hxJ, hxT⟩))
    · intro x hxK y hyS hyK hadj
      have hxJ : x ∈ Jset J := (mem_Jset J).mpr ⟨K, hK, hxK⟩
      by_cases hyJ : y ∈ Jset J
      · obtain ⟨K', hK', hyK'⟩ := (mem_Jset J).mp hyJ
        have hKK' : K ≠ K' := fun h' => hyK (h' ▸ hyK')
        exact (hJc.2 K hK K' hK' hKK').2 x hxK y hyK' hadj
      · have hyb : y ∈ bdry C J := by
          simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hyJ, x, hxJ, hadj⟩
        unfold StabilizerCode.suppBs at hyS
        rcases Finset.mem_union.mp hyS with h1 | h1
        · obtain ⟨α, hαB, hyα⟩ := (mem_suppSet c).mp h1
          have : α ∈ touch c (bdry C J) := by
            simp only [touch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff]
            exact ⟨y, hyα, hyb⟩
          exact Finset.disjoint_left.mp hB hαB this
        · exact Finset.disjoint_left.mp hs2 h1 hyb

end lcc


section counting

variable {n D r d : ℕ} (C : StabilizerCode n) (c : Circuit n D r) (J : Finset (Finset (Fin n)))

lemma card_suppSet_le (T : Finset (Loc c.size)) : (c.suppSet T).card ≤ r * T.card := by
  unfold Circuit.suppSet
  calc (T.biUnion c.supp).card ≤ ∑ α ∈ T, (c.supp α).card := Finset.card_biUnion_le
    _ ≤ ∑ α ∈ T, r := Finset.sum_le_sum fun α _ => c.supp_card α
    _ = r * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_Jset_le (hJc : C.IsCompatible d J) (T : Finset (Loc c.size))
    (hgood : ∀ K ∈ J, K.card ≤ 2 * (K ∩ c.suppSet T).card) :
    (Jset J).card ≤ 2 * (r * T.card) := by
  have hdisj : (J : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro K hK K' hK' hne
    exact (hJc.2 K hK K' hK' hne).1
  have hdisj' : (J : Set (Finset (Fin n))).PairwiseDisjoint (fun K => K ∩ c.suppSet T) := by
    intro K hK K' hK' hne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left ((hJc.2 K hK K' hK' hne).1))
  have h1 : (Jset J).card = ∑ K ∈ J, K.card := by
    unfold Jset
    rw [Finset.card_biUnion hdisj]
    rfl
  have h2 : ∑ K ∈ J, (K ∩ c.suppSet T).card = (J.biUnion fun K => K ∩ c.suppSet T).card :=
    (Finset.card_biUnion hdisj').symm
  have h3 : (J.biUnion fun K => K ∩ c.suppSet T).card ≤ (c.suppSet T).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨K, _, hxK⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxK).2
  calc (Jset J).card = ∑ K ∈ J, K.card := h1
    _ ≤ ∑ K ∈ J, 2 * (K ∩ c.suppSet T).card := Finset.sum_le_sum hgood
    _ = 2 * ∑ K ∈ J, (K ∩ c.suppSet T).card := by rw [Finset.mul_sum]
    _ ≤ 2 * (r * T.card) := by
        rw [h2]
        exact Nat.mul_le_mul_left 2 (h3.trans (card_suppSet_le c T))

lemma card_touch_le (X : Finset (Fin n)) : (touch c X).card ≤ D * X.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun α : Loc c.size => α.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc ∑ t ∈ (Finset.univ : Finset (Fin D)), ((touch c X).filter fun α => α.1 = t).card
      ≤ ∑ t ∈ (Finset.univ : Finset (Fin D)), X.card := by
        refine Finset.sum_le_sum fun t _ => ?_
        set Lt := (touch c X).filter fun α => α.1 = t
        have hdisj : (Lt : Set (Loc c.size)).PairwiseDisjoint (fun α => c.supp α ∩ X) := by
          intro α hα β hβ hne
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Lt] at hα hβ
          obtain ⟨t1, a⟩ := α
          obtain ⟨t2, b⟩ := β
          simp only at hα hβ
          obtain ⟨_, rfl⟩ := hα
          obtain ⟨_, rfl⟩ := hβ
          have hab : a ≠ b := fun h => hne (h ▸ rfl)
          exact Finset.disjoint_of_subset_left Finset.inter_subset_left
            (Finset.disjoint_of_subset_right Finset.inter_subset_left (c.supp_disjoint _ a b hab))
        have hne : ∀ α ∈ Lt, 1 ≤ (c.supp α ∩ X).card := by
          intro α hα
          simp only [Lt, Finset.mem_filter, touch, Finset.mem_univ, true_and,
            Finset.not_disjoint_iff] at hα
          obtain ⟨⟨x, hx1, hx2⟩, _⟩ := hα
          exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
        calc Lt.card = ∑ α ∈ Lt, 1 := by simp
          _ ≤ ∑ α ∈ Lt, (c.supp α ∩ X).card := Finset.sum_le_sum hne
          _ = (Lt.biUnion fun α => c.supp α ∩ X).card := (Finset.card_biUnion hdisj).symm
          _ ≤ X.card := by
              apply Finset.card_le_card
              intro x hx
              obtain ⟨α, _, hxα⟩ := Finset.mem_biUnion.mp hx
              exact (Finset.mem_inter.mp hxα).2
    _ = D * X.card := by simp

end counting


section reindex

variable {n D r d : ℕ} (C : StabilizerCode n) (c : Circuit n D r) (Cs : C.Syn → PauliWord n)
  (η : ℝ) (J : Finset (Finset (Fin n)))

/-- The locations outside `Λ_J ∪ Λ_∂J`. -/
noncomputable def Oset : Finset (Loc c.size) :=
  Finset.univ \ (touch c (Jset J) ∪ touch c (bdry C J))

lemma mwBlock_sum (s : C.Syn) {β : Type} (t : Finset β) (Y : β → Matrix (Qb n) (Qb n) ℂ) :
    C.mwBlock Cs s (∑ i ∈ t, Y i) = ∑ i ∈ t, C.mwBlock Cs s (Y i) := by
  unfold StabilizerCode.mwBlock
  simp only [Matrix.mul_sum, Matrix.sum_mul]

lemma term_eq (T : Finset (Loc c.size)) :
    ∑ s ∈ SigJ C c Cs J T, ∑ B ∈ (Oset C c J).powerset, C.mwBlock Cs s ∘ c.FB η (T ∪ B) ∘ C.encode =
      (∑ s ∈ SigJ C c Cs J T, C.mwBlock Cs s) ∘ (∑ B ∈ (Oset C c J).powerset, c.FB η (T ∪ B)) ∘
        C.encode := by
  funext X
  simp only [Finset.sum_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mwBlock_sum]

lemma WJ_eq (hJc : C.IsCompatible d J) :
    C.WJ c Cs η d J = ∑ T ∈ (touch c (Jset J) \ touch c (bdry C J)).powerset,
      ∑ s ∈ SigJ C c Cs J T, ∑ B ∈ (Oset C c J).powerset,
        C.mwBlock Cs s ∘ c.FB η (T ∪ B) ∘ C.encode := by
  classical
  set LJ := touch c (Jset J) with hLJ
  set LB := touch c (bdry C J) with hLB
  set g : Finset (Loc c.size) → Map (Lq C.k) (Lq C.k) := fun B =>
    if Disjoint B LB then ∑ s ∈ SigJ C c Cs J (B ∩ LJ), C.mwBlock Cs s ∘ c.FB η B ∘ C.encode
    else 0 with hg
  have h1 : C.WJ c Cs η d J = ∑ B : Finset (Loc c.size), g B := by
    unfold StabilizerCode.WJ
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [hg]
    split_ifs with hB
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [lcc_iff C c Cs J hJc B s]
      exact ⟨fun h => h.2, fun h => ⟨hB, h⟩⟩
    · have : Finset.univ.filter (fun s => C.LargeComponentsContain c Cs d J B s) = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [lcc_iff C c Cs J hJc B s]
        exact fun h => hB h.1
      rw [this, Finset.sum_empty]
  have h2 : ∑ B : Finset (Loc c.size), g B =
      ∑ B ∈ Finset.univ.filter (fun B => Disjoint B LB),
        ∑ s ∈ SigJ C c Cs J (B ∩ LJ), C.mwBlock Cs s ∘ c.FB η B ∘ C.encode := by
    rw [Finset.sum_filter]
  have h3 : ∑ B ∈ Finset.univ.filter (fun B => Disjoint B LB),
        ∑ s ∈ SigJ C c Cs J (B ∩ LJ), C.mwBlock Cs s ∘ c.FB η B ∘ C.encode =
      ∑ p ∈ (LJ \ LB).powerset ×ˢ (Oset C c J).powerset,
        ∑ s ∈ SigJ C c Cs J p.1, C.mwBlock Cs s ∘ c.FB η (p.1 ∪ p.2) ∘ C.encode := by
    symm
    refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun B => (B ∩ LJ, B \ LJ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨T, B'⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.disjoint_union_left]
      refine ⟨?_, ?_⟩
      · exact Finset.disjoint_of_subset_left hp.1 Finset.sdiff_disjoint
      · rw [Finset.disjoint_left]
        intro α hα hαB
        have := hp.2 hα
        simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or] at this
        exact this.2 hαB
    · intro B hB
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro α hα
        rw [Finset.mem_inter] at hα
        rw [Finset.mem_sdiff]
        exact ⟨hα.2, Finset.disjoint_left.mp hB hα.1⟩
      · intro α hα
        rw [Finset.mem_sdiff] at hα
        simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
        exact ⟨hα.2, Finset.disjoint_left.mp hB hα.1⟩
    · rintro ⟨T, B'⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hp
      have hB'LJ : Disjoint B' LJ := by
        rw [Finset.disjoint_left]
        intro α hα hαJ
        have := hp.2 hα
        simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or] at this
        exact this.1 hαJ
      have hTLJ : T ⊆ LJ := fun α hα => (Finset.mem_sdiff.mp (hp.1 hα)).1
      simp only [Prod.mk.injEq]
      constructor
      · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hTLJ,
          Finset.disjoint_iff_inter_eq_empty.mp hB'LJ, Finset.union_empty]
      · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hTLJ,
          Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hB'LJ]
    · intro B _
      show B ∩ LJ ∪ B \ LJ = B
      rw [Finset.union_comm]
      exact Finset.sdiff_union_inter B LJ
    · rintro ⟨T, B'⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hp
      have hB'LJ : Disjoint B' LJ := by
        rw [Finset.disjoint_left]
        intro α hα hαJ
        have := hp.2 hα
        simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or] at this
        exact this.1 hαJ
      have hTLJ : T ⊆ LJ := fun α hα => (Finset.mem_sdiff.mp (hp.1 hα)).1
      have : (T ∪ B') ∩ LJ = T := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hTLJ,
          Finset.disjoint_iff_inter_eq_empty.mp hB'LJ, Finset.union_empty]
      simp only [this]
  rw [h1, h2, h3, Finset.sum_product]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_comm]

end reindex

end CQAux39V


namespace CQAux39M

open CQAux39 CQAux39V

variable {n : ℕ} (C : StabilizerCode n)

lemma supported_univ (O : QOp n) : SupportedOn O Finset.univ := by
  refine ⟨fun a b => O (fun i => a ⟨i, Finset.mem_univ i⟩) (fun i => b ⟨i, Finset.mem_univ i⟩),
    fun x y => ?_⟩
  rw [if_pos (fun i hi => absurd (Finset.mem_univ i) hi)]
  rfl

lemma codeProj_ne_zero (hC : C.IsValid) : C.codeProj ≠ 0 := by
  intro h0
  have h1 := hC.2.1
  have h2 := hC.2.2
  have : C.Vᴴ * (C.V * C.Vᴴ) * C.V = 1 := by
    rw [show C.Vᴴ * (C.V * C.Vᴴ) * C.V = (C.Vᴴ * C.V) * (C.Vᴴ * C.V) by
      simp only [Matrix.mul_assoc], h1, Matrix.mul_one]
  rw [h2, h0, Matrix.mul_zero, Matrix.zero_mul] at this
  have h3 := congrFun (congrFun this (fun _ => 0)) (fun _ => 0)
  simp at h3

lemma exists_pauli_syndrome (hC : C.IsValid) (s : C.Syn) :
    ∃ p : PauliWord n, C.syndromeOf p = s.1 := by
  classical
  by_contra hno
  push_neg at hno
  have hcomm := hC.1
  -- `Π_s P Π_0 = 0` for every Pauli `P`
  have hzero : ∀ p : PauliWord n, C.proj s * pauliOp p * C.codeProj = 0 := by
    intro p
    have e1 : pauliOp p * C.codeProj = C.synProj (C.syndromeOf p) * pauliOp p := by
      unfold StabilizerCode.codeProj
      rw [pauli_synProj]
      congr 2
      funext j
      simp
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc]
    unfold StabilizerCode.proj
    rw [synProj_orth C hcomm s.1 (C.syndromeOf p) (fun h => hno p h.symm), Matrix.zero_mul]
  have hall : ∀ M : QOp n, C.proj s * M * C.codeProj = 0 := by
    intro M
    have hM := supported_mem_span (supported_univ M)
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, _, rfl⟩ := hx
      exact hzero p
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy, add_zero]
    | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx, smul_zero]
  have hs : C.proj s ≠ 0 := s.2
  obtain ⟨u, v, huv⟩ : ∃ u v, C.proj s u v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hs (Matrix.ext fun u v => by simpa using h u v)
  obtain ⟨u', v', huv'⟩ : ∃ u v, C.codeProj u v ≠ 0 := by
    by_contra h
    push_neg at h
    exact codeProj_ne_zero C hC (Matrix.ext fun u v => by simpa using h u v)
  have := congrFun (congrFun (hall (Matrix.single v u' (1 : ℂ))) u) v'
  rw [Matrix.mul_apply] at this
  have h1 : ∀ b, (C.proj s * (Matrix.single v u' (1 : ℂ) : QOp n)) u b =
      if b = u' then C.proj s u v else 0 := by
    intro b
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · by_cases hb : b = u'
      · subst hb; simp [Matrix.single_apply]
      · simp [Matrix.single_apply, Ne.symm hb, hb]
    · intro j _ hj; simp [Matrix.single_apply, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rcases mul_eq_zero.mp this with h | h
  · exact huv h
  · exact huv' h

lemma exists_MWCorrection (hC : C.IsValid) : ∃ Cs : C.Syn → PauliWord n, C.IsMWCorrection Cs := by
  classical
  have key : ∀ s : C.Syn, ∃ p : PauliWord n, C.syndromeOf p = s.1 ∧
      ∀ q, C.syndromeOf q = s.1 → weight p ≤ weight q := by
    intro s
    obtain ⟨p0, hp0⟩ := exists_pauli_syndrome C hC s
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun q : PauliWord n => C.syndromeOf q = s.1) weight
      ⟨p0, by simp [hp0]⟩
    refine ⟨p, by simpa using hp, fun q hq => hmin q (by simp [hq])⟩
  choose Cs hCs using key
  exact ⟨Cs, hCs⟩


/-- Selection of the block `s` of an operator on `S ⊗ P`. -/
noncomputable def Esel (s : C.Syn) : Matrix (Qb n) (C.Syn × Qb n) ℂ :=
  Matrix.of fun x sy => if sy.1 = s ∧ sy.2 = x then 1 else 0

lemma Esel_blockOp (s s' : C.Syn) (Z : QOp n) :
    Esel C s * C.blockOp s' Z * (Esel C s)ᴴ = if s = s' then Z else 0 := by
  classical
  ext x y
  simp only [Matrix.mul_apply, Esel, Matrix.of_apply, Matrix.conjTranspose_apply,
    StabilizerCode.blockOp, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  by_cases hss : s = s'
  · subst hss
    rw [if_pos rfl]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hb; simp [hb, Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hss]
    simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun s2 _ => Finset.sum_eq_zero fun y2 _ => ?_
    by_cases h2 : s2 = s
    · subst h2
      rw [Finset.sum_eq_zero]
      · simp
      intro s1 _
      refine Finset.sum_eq_zero fun x1 _ => ?_
      by_cases h1 : s1 = s2
      · subst h1
        have hne : s' ≠ s1 := fun h => hss h.symm
        simp [hss, hne]
      · simp [h1]
    · simp [h2]

lemma sum_Esel : ∑ s : C.Syn, (Esel C s)ᴴ * Esel C s = 1 := by
  classical
  ext ⟨s1, x⟩ ⟨s2, y⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Esel, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases h : (s1, x) = (s2, y)
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Finset.sum_eq_single s1]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : s1 = s ∧ x = z
    · by_cases h2 : s2 = s ∧ y = z
      · exfalso; apply h; rw [h1.1, h1.2, h2.1, h2.2]
      · simp [h2]
    · rw [if_neg h1, star_zero, zero_mul]

lemma pauli_code_conj (hC : C.IsValid) (p : PauliWord n) :
    pauliOp p * C.codeProj * (pauliOp p)ᴴ = C.synProj (C.syndromeOf p) := by
  have e1 : pauliOp p * C.codeProj = C.synProj (C.syndromeOf p) * pauliOp p := by
    unfold StabilizerCode.codeProj
    rw [pauli_synProj]
    congr 2
    funext j
    simp
  rw [e1, Matrix.mul_assoc, pauliOp_conjTranspose, pauliOp_sq, Matrix.mul_one]

lemma exists_MWRecovery (hC : C.IsValid) (Cs : C.Syn → PauliWord n) (hCs : C.IsMWCorrection Cs) :
    ∃ R, C.IsMWRecovery Cs R := by
  classical
  have hcomm := hC.1
  set a0 : Lq C.k := fun _ => 0
  set Ms : C.Syn → Matrix (Lq C.k) (Qb n) ℂ := fun s => C.Vᴴ * (pauliOp (Cs s))ᴴ * C.proj s
    with hMs
  set Q : C.Syn → QOp n := fun s => 1 - C.proj s with hQ
  let K : C.Syn ⊕ (C.Syn × Qb n) → Matrix (Lq C.k) (C.Syn × Qb n) ℂ := fun i =>
    match i with
    | Sum.inl s => Ms s * Esel C s
    | Sum.inr (s, u) => (Matrix.single a0 u (1 : ℂ)) * Q s * Esel C s
  set R : Map (C.Syn × Qb n) (Lq C.k) := fun X => ∑ i, K i * X * (K i)ᴴ with hR
  have hPh : ∀ s : C.Syn, (C.proj s)ᴴ = C.proj s := fun s => synProj_herm C hcomm s.1
  have hPi : ∀ s : C.Syn, C.proj s * C.proj s = C.proj s := fun s => synProj_idem C hcomm s.1
  have hQh : ∀ s, (Q s)ᴴ = Q s := fun s => by
    rw [hQ]; simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hQi : ∀ s, Q s * Q s = Q s := fun s => by
    rw [hQ]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPi]
    abel
  have hQP : ∀ s, Q s * C.proj s = 0 := fun s => by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, hPi, sub_self]
  have hMM : ∀ s, (Ms s)ᴴ * Ms s = C.proj s := by
    intro s
    rw [hMs]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh]
    have h3 : pauliOp (Cs s) * (C.V * C.Vᴴ) * (pauliOp (Cs s))ᴴ = C.proj s := by
      rw [hC.2.2, pauli_code_conj C hC (Cs s), (hCs s).1]; rfl
    refine Eq.trans ?_ (show C.proj s * (pauliOp (Cs s) * (C.V * C.Vᴴ) * (pauliOp (Cs s))ᴴ) *
      C.proj s = C.proj s by rw [h3, hPi, hPi])
    simp only [Matrix.mul_assoc]
  have hsu : ∑ u : Qb n, (Matrix.single a0 u (1 : ℂ))ᴴ * Matrix.single a0 u (1 : ℂ) =
      (1 : QOp n) := by
    simp only [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    rw [← Matrix.diagonal_one]
    ext x y
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    simp only [Matrix.single_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]; refine Finset.sum_eq_zero fun u _ => ?_
      rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hxy rfl
  have hsumK : ∑ i, (K i)ᴴ * K i = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have e1 : ∀ s : C.Syn, (Esel C s)ᴴ * ((Ms s)ᴴ * (Ms s * Esel C s)) =
        (Esel C s)ᴴ * (C.proj s * Esel C s) := by
      intro s
      rw [← Matrix.mul_assoc (Ms s)ᴴ, hMM s]
    have e2 : ∀ s : C.Syn, ∑ u : Qb n, (Esel C s)ᴴ * ((Q s)ᴴ * ((Matrix.single a0 u (1 : ℂ))ᴴ *
        (Matrix.single a0 u (1 : ℂ) * (Q s * Esel C s)))) = (Esel C s)ᴴ * (Q s * Esel C s) := by
      intro s
      have hu : ∀ u : Qb n, (Esel C s)ᴴ * ((Q s)ᴴ * ((Matrix.single a0 u (1 : ℂ))ᴴ *
          (Matrix.single a0 u (1 : ℂ) * (Q s * Esel C s)))) =
          (Esel C s)ᴴ * (Q s)ᴴ * ((Matrix.single a0 u (1 : ℂ))ᴴ * Matrix.single a0 u (1 : ℂ)) *
            (Q s * Esel C s) := by
        intro u; simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl (fun u _ => hu u), ← Matrix.sum_mul, ← Matrix.mul_sum, hsu,
        Matrix.mul_one, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc (Q s) (Q s), hQi]
    simp only [e1, e2]
    rw [← Finset.sum_add_distrib, ← sum_Esel C]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Matrix.mul_add, ← Matrix.add_mul, hQ]
    simp only [add_sub_cancel, Matrix.one_mul]
  refine ⟨R, ?_, ?_⟩
  · let e := Fintype.equivFin (C.Syn ⊕ (C.Syn × Qb n))
    refine ⟨Fintype.card (C.Syn ⊕ (C.Syn × Qb n)), fun j => K (e.symm j), ?_, fun X => ?_⟩
    · rw [← hsumK]
      exact Equiv.sum_comp e.symm (fun i => (K i)ᴴ * K i)
    · show ∑ i, K i * X * (K i)ᴴ = _
      exact (Equiv.sum_comp e.symm (fun i => K i * X * (K i)ᴴ)).symm
  · intro s Y
    show ∑ i, K i * C.blockOp s (C.proj s * Y * C.proj s) * (K i)ᴴ = _
    set B := C.blockOp s (C.proj s * Y * C.proj s) with hB
    clear_value B
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have f1 : ∀ s' : C.Syn, Ms s' * (Esel C s' * (B * ((Esel C s')ᴴ * (Ms s')ᴴ))) =
        Ms s' * (Esel C s' * B * (Esel C s')ᴴ) * (Ms s')ᴴ := by
      intro s'; simp only [Matrix.mul_assoc]
    have f2 : ∀ (s' : C.Syn) (u : Qb n), Matrix.single a0 u (1 : ℂ) * (Q s' * (Esel C s' *
        (B * ((Esel C s')ᴴ * ((Q s')ᴴ * (Matrix.single a0 u (1 : ℂ))ᴴ))))) = 0 := by
      intro s' u
      rw [show Matrix.single a0 u (1 : ℂ) * (Q s' * (Esel C s' *
          (B * ((Esel C s')ᴴ * ((Q s')ᴴ * (Matrix.single a0 u (1 : ℂ))ᴴ))))) =
          Matrix.single a0 u (1 : ℂ) * Q s' * (Esel C s' * B * (Esel C s')ᴴ) * (Q s')ᴴ *
            (Matrix.single a0 u (1 : ℂ))ᴴ by simp only [Matrix.mul_assoc]]
      rw [hB, Esel_blockOp]
      split_ifs with h
      · subst h
        rw [show Matrix.single a0 u (1 : ℂ) * Q s' * (C.proj s' * Y * C.proj s') =
          Matrix.single a0 u (1 : ℂ) * (Q s' * C.proj s') * Y * C.proj s' by
            simp only [Matrix.mul_assoc], hQP]
        simp
      · simp
    simp only [f1, f2, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single s]
    · rw [hB, Esel_blockOp, if_pos rfl, hMs]
      unfold StabilizerCode.mwBlock
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh]
      rw [show C.Vᴴ * (pauliOp (Cs s))ᴴ * C.proj s * (C.proj s * Y * C.proj s) *
          (C.proj s * (pauliOp (Cs s) * C.V)) =
          C.Vᴴ * (pauliOp (Cs s))ᴴ * (C.proj s * C.proj s) * Y * (C.proj s * C.proj s) *
            pauliOp (Cs s) * C.V by simp only [Matrix.mul_assoc], hPi]
    · intro b _ hb
      rw [hB, Esel_blockOp, if_neg hb]; simp
    · intro h; exact absurd (Finset.mem_univ _) h

end CQAux39M

open CQAux39M in
theorem solution (w ℓ D r : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (N : ℕ → ℕ) (C : (i : ℕ) → StabilizerCode (N i)) (d : ℕ → ℕ)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop) (hC : ∀ i, (C i).IsValid)
    (hLDPC : ∀ i, (C i).IsLDPC w ℓ)
    (hd : ∀ i, 1 ≤ d i ∧ (C i).DistanceAtLeast (d i))
    (hΩ : ∃ cd : ℝ, 0 < cd ∧ ∀ i, cd * Real.log (N i) ≤ d i) :
    ∃ ηth Cc c : ℝ, 0 < ηth ∧ 0 < Cc ∧ 0 < c ∧
      ∀ (i : ℕ) (η : ℝ), |η| < ηth → ∀ U : Circuit (N i) D r,
        optErrCoherent (C i) U η ≤
          ENNReal.ofReal (Cc * Real.sqrt (N i) * Real.exp (-(c * d i))) := by
  obtain ⟨cd, hcd, hcdN⟩ := hΩ
  have h18 := (CoherentQLDPC.theorem_18 w ℓ D r hw hℓ hD hr N C d hN hC hLDPC hd).1
  set χ := chiMW w ℓ with hχ
  have hχ1 : 1 ≤ χ := le_max_left _ _
  set ρ0 : ℝ := Real.exp (-(1 / (2 * cd) + 1)) with hρ0
  have hρ0pos : 0 < ρ0 := Real.exp_pos _
  have hρ0lt : ρ0 < 1 := by
    rw [hρ0, Real.exp_lt_one_iff]
    have : 0 < 1 / (2 * cd) := by positivity
    linarith
  have h2D : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hχD : 0 < χ * 2 ^ D := by positivity
  set q : ℝ := ρ0 / (χ * 2 ^ D) with hq
  have hqpos : 0 < q := div_pos hρ0pos hχD
  have hqlt : q < 1 := by
    rw [hq, div_lt_one hχD]
    calc ρ0 < 1 := hρ0lt
      _ ≤ χ * 2 ^ D := by nlinarith
  set a : ℝ := q ^ (2 * r) with ha
  have hapos : 0 < a := pow_pos hqpos _
  have hale : a ≤ 1 := pow_le_one₀ hqpos.le hqlt.le
  set ηth : ℝ := Real.arcsin (a / 2) with hηth
  have hηpos : 0 < ηth := Real.arcsin_pos.mpr (by positivity)
  have hηle : ηth ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsinη : Real.sin ηth = a / 2 := Real.sin_arcsin (by linarith) (by linarith)
  refine ⟨ηth, 2 / (χ * (1 - ρ0)), 1, hηpos, ?_, one_pos, ?_⟩
  · have : 0 < 1 - ρ0 := by linarith
    positivity
  intro i η hη U
  have habs : 0 ≤ |η| := abs_nonneg η
  have hsin_nonneg : 0 ≤ Real.sin |η| :=
    Real.sin_nonneg_of_nonneg_of_le_pi habs (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin |η| < a / 2 := by
    rw [← hsinη]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hηle hη
  -- the rate `ρ = χ λ_MW(2 sin|η|)` is at most `ρ0`
  set ρ : ℝ := χ * lambdaMW D r (2 * Real.sin |η|) with hρ
  have hρnn : 0 ≤ ρ := by
    rw [hρ, lambdaMW]
    have : 0 ≤ (2 * Real.sin |η|) ^ ((1 : ℝ) / (2 * r)) := Real.rpow_nonneg (by linarith) _
    positivity
  have hρle : ρ ≤ ρ0 := by
    rw [hρ, lambdaMW]
    have hr0 : (0 : ℝ) < 2 * r := by have : (1 : ℝ) ≤ r := by exact_mod_cast hr
                                     linarith
    have h1 : (2 * Real.sin |η|) ^ ((1 : ℝ) / (2 * r)) ≤ a ^ ((1 : ℝ) / (2 * r)) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have h2 : a ^ ((1 : ℝ) / (2 * r)) = q := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
      have : ((2 * r : ℕ) : ℝ) * ((1 : ℝ) / (2 * r)) = 1 := by
        push_cast; field_simp
      rw [this, Real.rpow_one]
    rw [h2] at h1
    calc χ * (2 ^ D * (2 * Real.sin |η|) ^ ((1 : ℝ) / (2 * r)))
        ≤ χ * (2 ^ D * q) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ρ0 := by rw [hq]; field_simp
  have hρlt : ρ < 1 := lt_of_le_of_lt hρle hρ0lt
  -- a minimum-weight decoder
  obtain ⟨Cs, hCs⟩ := exists_MWCorrection (C i) (hC i)
  obtain ⟨R, hR⟩ := exists_MWRecovery (C i) (hC i) Cs hCs
  have hdec := h18 i η (by linarith) hρlt U Cs hCs R hR
  have hopt : optErrCoherent (C i) U η ≤ (C i).decErr R ((C i).channelU (U.unitary η)) := by
    unfold optErrCoherent StabilizerCode.optErr StabilizerCode.decErr
    exact iInf₂_le R hR.1
  refine hopt.trans (hdec.trans (ENNReal.ofReal_le_ofReal ?_))
  -- arithmetic
  have hNn : (0 : ℝ) ≤ N i := Nat.cast_nonneg _
  have h1ρ : 0 < 1 - ρ0 := by linarith
  have hstep1 : 2 * (N i : ℝ) / (χ * (1 - ρ)) * ρ ^ d i ≤
      2 * (N i : ℝ) / (χ * (1 - ρ0)) * ρ0 ^ d i := by
    apply mul_le_mul _ (pow_le_pow_left₀ hρnn hρle _) (pow_nonneg hρnn _) (by positivity)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine hstep1.trans ?_
  have hpow : ρ0 ^ d i = Real.exp (-(d i : ℝ) / (2 * cd)) * Real.exp (-(1 * (d i : ℝ))) := by
    rw [hρ0, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hsq : (N i : ℝ) * Real.exp (-(d i : ℝ) / (2 * cd)) ≤ Real.sqrt (N i) := by
    rcases Nat.eq_zero_or_pos (N i) with h0 | hpos
    · rw [h0]; simp
    · have hNpos : (0 : ℝ) < N i := by exact_mod_cast hpos
      have hlog := hcdN i
      have hsqrt : Real.sqrt (N i) = Real.exp (Real.log (N i) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNpos]
        ring_nf
      have hNe : (N i : ℝ) = Real.sqrt (N i) * Real.sqrt (N i) :=
        (Real.mul_self_sqrt hNn).symm
      have hle : Real.sqrt (N i) * Real.exp (-(d i : ℝ) / (2 * cd)) ≤ 1 := by
        rw [hsqrt, ← Real.exp_add, Real.exp_le_one_iff]
        have : Real.log (N i) ≤ d i / cd := by
          rw [le_div_iff₀ hcd]; linarith
        have h2 : -(d i : ℝ) / (2 * cd) = -((d i / cd) / 2) := by field_simp
        rw [h2]
        linarith
      calc (N i : ℝ) * Real.exp (-(d i : ℝ) / (2 * cd))
          = Real.sqrt (N i) * (Real.sqrt (N i) * Real.exp (-(d i : ℝ) / (2 * cd))) := by
            rw [← mul_assoc, ← hNe]
        _ ≤ Real.sqrt (N i) * 1 :=
            mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
        _ = Real.sqrt (N i) := mul_one _
  rw [hpow]
  have hC0 : 0 ≤ 2 / (χ * (1 - ρ0)) := by positivity
  calc 2 * (N i : ℝ) / (χ * (1 - ρ0)) *
        (Real.exp (-(d i : ℝ) / (2 * cd)) * Real.exp (-(1 * (d i : ℝ))))
      = 2 / (χ * (1 - ρ0)) * ((N i : ℝ) * Real.exp (-(d i : ℝ) / (2 * cd))) *
          Real.exp (-(1 * (d i : ℝ))) := by ring
    _ ≤ 2 / (χ * (1 - ρ0)) * Real.sqrt (N i) * Real.exp (-(1 * (d i : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hsq hC0
