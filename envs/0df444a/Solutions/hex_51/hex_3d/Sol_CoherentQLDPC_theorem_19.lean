-- Prove2me | solution 1 for CoherentQLDPC.theorem_19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:45:45.961031+00:00
-- url     : https://prove2.me/submissions/9578edea-90c4-4aec-a3d3-4a7581f4a0b0

import Mathlib
import Definitions.hex_d1.hex_7e.Def_CoherentQLDPC_MinWeight
import Theorems.hex_90.hex_38.Thm_CoherentQLDPC_lemma_16
import Theorems.hex_9f.hex_6d.Thm_CoherentQLDPC_lemma_13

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

open CQAux39T CQAux39U CQAux39V in
theorem WJ_bnd_aux {n D r d : ℕ} (hr : 1 ≤ r) (C : StabilizerCode n) (hC : C.IsValid)
    (c : Circuit n D r) (η : ℝ) (hη : |η| ≤ Real.pi / 2) (ha : 2 * Real.sin |η| ≤ 1)
    (Cs : C.Syn → PauliWord n) (hCs : C.IsMWCorrection Cs)
    (J : Finset (Finset (Fin n))) (hJ : J.Nonempty) (hJc : C.IsCompatible d J) :
    CQAux39V.BndH (R := Lq C.k) (C.WJ c Cs η d J)
      (lambdaMW D r (2 * Real.sin |η|) ^ (J.biUnion id).card) := by
  classical
  set a := 2 * Real.sin |η| with ha_def
  have ha0 : 0 ≤ a := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η) (by linarith [Real.pi_pos])
    rw [ha_def]; linarith
  set LJ := touch c (Jset J) with hLJ
  set LB := touch c (bdry C J) with hLB
  set Tset := (LJ \ LB).powerset with hTset
  set good : Finset (Loc c.size) → Prop := fun T => ∀ K ∈ J, K.card ≤ 2 * (K ∩ c.suppSet T).card
    with hgood
  set term : Finset (Loc c.size) → Map (Lq C.k) (Lq C.k) := fun T =>
    ∑ s ∈ SigJ C c Cs J T, ∑ B ∈ (Oset C c J).powerset, C.mwBlock Cs s ∘ c.FB η (T ∪ B) ∘ C.encode
    with hterm_def
  have hWJ : C.WJ c Cs η d J = ∑ T ∈ Tset, term T := WJ_eq C c Cs η J hJc
  -- bad `T` contribute nothing (Lemma 16)
  have hbad : ∀ T ∈ Tset, ¬ good T → term T = 0 := by
    intro T hT hng
    simp only [hgood, not_forall, not_le] at hng
    obtain ⟨K, hK, hKc⟩ := hng
    rw [hTset, Finset.mem_powerset] at hT
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun B' hB' => ?_
    rw [Finset.mem_powerset] at hB'
    have hB'LJ : Disjoint B' LJ := by
      rw [Finset.disjoint_left]
      intro α hα hαJ
      have := hB' hα
      simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        not_or] at this
      exact this.1 hαJ
    have hB'LB : Disjoint B' LB := by
      rw [Finset.disjoint_left]
      intro α hα hαB
      have := hB' hα
      simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        not_or] at this
      exact this.2 hαB
    have hTLJ : T ⊆ LJ := fun α hα => (Finset.mem_sdiff.mp (hT hα)).1
    have hlcc : C.LargeComponentsContain c Cs d J (T ∪ B') s := by
      rw [lcc_iff C c Cs J hJc]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_of_subset_left hT Finset.sdiff_disjoint, hB'LB⟩
      · have : (T ∪ B') ∩ touch c (Jset J) = T := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hTLJ,
            Finset.disjoint_iff_inter_eq_empty.mp hB'LJ, Finset.union_empty]
        rw [this]; exact hs
    by_contra hne
    have hd0 : C.DistanceAtLeast 0 := fun p hp => absurd hp (Nat.not_lt_zero _)
    have h16 := (CoherentQLDPC.lemma_16 C hC hd0 c η Cs hCs (T ∪ B') s).2 hne K (hlcc K hK).1
    have hKeq : K ∩ c.suppSet (T ∪ B') = K ∩ c.suppSet T := by
      ext x
      simp only [Finset.mem_inter, mem_suppSet, Finset.mem_union]
      constructor
      · rintro ⟨hxK, α, hα, hxα⟩
        refine ⟨hxK, α, ?_, hxα⟩
        rcases hα with h | h
        · exact h
        · exfalso
          have hxJ : x ∈ Jset J := (mem_Jset J).mpr ⟨K, hK, hxK⟩
          have : α ∈ LJ := by
            simp only [hLJ, touch, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.not_disjoint_iff]
            exact ⟨x, hxα, hxJ⟩
          exact Finset.disjoint_left.mp hB'LJ h this
      · rintro ⟨hxK, α, hα, hxα⟩
        exact ⟨hxK, α, Or.inl hα, hxα⟩
    rw [hKeq] at h16
    omega
  -- bounds for the terms
  have hterm : ∀ T ∈ Tset, BndH (R := Lq C.k) (term T) (if good T then a ^ T.card else 0) := by
    intro T hT
    split_ifs with hg
    · have hTO : Disjoint T (Oset C c J) := by
        rw [hTset, Finset.mem_powerset] at hT
        rw [Finset.disjoint_left]
        intro α hα hαO
        simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or] at hαO
        exact hαO.1 (Finset.mem_sdiff.mp (hT hα)).1
      have e : term T = (∑ s ∈ SigJ C c Cs J T, C.mwBlock Cs s) ∘
          (∑ B ∈ (Oset C c J).powerset, c.FB η (T ∪ B)) ∘ C.encode := term_eq C c Cs η J T
      rw [e]
      have h1 := bndH_Rom (R := Lq C.k) C hC Cs (SigJ C c Cs J T)
      have h2 := bndH_FJT (R := Lq C.k) c η hη T (Oset C c J) hTO
      have h3 : BndH (R := Lq C.k) C.encode 1 := bndH_isometry C.V hC.2.1
      have := bndH_comp h1 (bndH_comp h2 h3 (pow_nonneg ha0 _)) zero_le_one
      simpa using this
    · rw [hbad T hT hg]
      exact bndH_zero
  -- the counting estimate
  set m := (J.biUnion id).card with hm
  have hmJ : m = (Jset J).card := rfl
  have hgoodT : ∀ T, good T → a ^ T.card ≤ a ^ ((m : ℝ) / (2 * r)) := by
    intro T hg
    have hc := card_Jset_le C c J hJc T hg
    have hr0 : (0 : ℝ) < 2 * r := by have : (1 : ℝ) ≤ r := by exact_mod_cast hr
                                     linarith
    have hle : (m : ℝ) / (2 * r) ≤ (T.card : ℝ) := by
      rw [div_le_iff₀ hr0, hmJ]
      have : ((Jset J).card : ℝ) ≤ 2 * (r * T.card) := by exact_mod_cast hc
      linarith
    rw [← Real.rpow_natCast]
    rcases eq_or_lt_of_le ha0 with h0 | hpos
    · rw [← h0]
      rcases Nat.eq_zero_or_pos T.card with hT0 | hTpos
      · have hm0 : (m : ℝ) / (2 * r) ≤ 0 := by rw [hT0] at hle; simpa using hle
        have hm0' : (m : ℝ) / (2 * r) = 0 := le_antisymm hm0 (by positivity)
        rw [hm0', hT0]
        simp
      · rw [Real.zero_rpow (by exact_mod_cast hTpos.ne')]
        exact Real.rpow_nonneg le_rfl _
    · exact Real.rpow_le_rpow_of_exponent_ge hpos ha hle
  have hcardT : (Tset.card : ℝ) ≤ 2 ^ (D * m) := by
    rw [hTset, Finset.card_powerset]
    have h1 : (LJ \ LB).card ≤ LJ.card := Finset.card_le_card Finset.sdiff_subset
    have h2 : LJ.card ≤ D * m := by rw [hmJ]; exact card_touch_le c (Jset J)
    have : 2 ^ (LJ \ LB).card ≤ 2 ^ (D * m) := Nat.pow_le_pow_right (by norm_num) (h1.trans h2)
    exact_mod_cast this
  have hsumK : ∑ T ∈ Tset, (if good T then a ^ T.card else 0) ≤ lambdaMW D r a ^ m := by
    calc ∑ T ∈ Tset, (if good T then a ^ T.card else 0)
        ≤ ∑ T ∈ Tset, a ^ ((m : ℝ) / (2 * r)) := by
          refine Finset.sum_le_sum fun T _ => ?_
          split_ifs with hg
          · exact hgoodT T hg
          · exact Real.rpow_nonneg ha0 _
      _ = Tset.card * a ^ ((m : ℝ) / (2 * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ (D * m) * a ^ ((m : ℝ) / (2 * r)) :=
          mul_le_mul_of_nonneg_right hcardT (Real.rpow_nonneg ha0 _)
      _ = lambdaMW D r a ^ m := by
          unfold lambdaMW
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (a ^ ((1 : ℝ) / (2 * r))) m,
            ← Real.rpow_mul ha0]
          congr 2
          ring
  have hB : BndH (R := Lq C.k) (C.WJ c Cs η d J) (lambdaMW D r a ^ m) := by
    rw [hWJ]
    exact bndH_mono (bndH_sum _ _ _ hterm) hsumK
  exact hB

namespace CQAux39V

open CQAux39T CQAux39U
open scoped MatrixOrder ComplexOrder

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section kraus2

variable {a b ι0 : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype ι0]
  [DecidableEq ι0]

/-- The stacked Kraus operator. -/
def stackK (K : ι0 → Matrix b a ℂ) : Matrix (ι0 × b) a ℂ := Matrix.of fun p y => K p.1 p.2 y

lemma stack_conj (K : ι0 → Matrix b a ℂ) (M : Matrix b b ℂ) :
    (stackK K)ᴴ * Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι0 ι0 ℂ) M * stackK K =
      ∑ i, (K i)ᴴ * M * K i := by
  ext y y'
  simp only [stackK, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => ?_
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tn_kraus (K : ι0 → Matrix b a ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (Y : Matrix a a ℂ) :
    N (∑ i, K i * Y * (K i)ᴴ) ≤ N Y := by
  set Z := ∑ i, K i * Y * (K i)ᴴ with hZ
  set W := polW Z with hWdef
  have hW := one_sub_WWs_psd Z
  rw [← hWdef] at hW
  set Kh := stackK K
  set Wh := Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι0 ι0 ℂ) W
  have hKK : Khᴴ * Kh = 1 := by
    have := stack_conj K 1
    rw [Matrix.one_kronecker_one, Matrix.mul_one] at this
    simp only [Matrix.mul_one] at this
    rw [this, hK]
  set X := Khᴴ * Wh * Kh with hX
  have hXs : X = ∑ i, (K i)ᴴ * W * K i := stack_conj K W
  have htr : (Wᴴ * Z).trace = (Xᴴ * Y).trace := by
    rw [hZ, hXs, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
      Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Wᴴ * (K i * Y * (K i)ᴴ) = (Wᴴ * K i * Y) * (K i)ᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hWh : (1 - Wh * Whᴴ).PosSemidef := by
    have e : (1 : Matrix (ι0 × b) (ι0 × b) ℂ) - Wh * Whᴴ =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι0 ι0 ℂ) (1 - W * Wᴴ) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]
    rw [e]
    exact Matrix.PosSemidef.one.kronecker hW
  have hKK' : (1 - Kh * Khᴴ).PosSemidef := by
    apply one_sub_proj_psd
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · rw [show Kh * Khᴴ * (Kh * Khᴴ) = Kh * (Khᴴ * Kh) * Khᴴ by simp only [Matrix.mul_assoc], hKK,
        Matrix.mul_one]
  have hpsd : (1 - X * Xᴴ).PosSemidef := by
    have e : 1 - X * Xᴴ = Khᴴ * (1 - Wh * Whᴴ) * Kh + (Khᴴ * Wh) * (1 - Kh * Khᴴ) * (Khᴴ * Wh)ᴴ := by
      rw [hX]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [hKK]
      abel
    rw [e]
    exact (hWh.conjTranspose_mul_mul_same Kh).add (hKK'.mul_mul_conjTranspose_same (Khᴴ * Wh))
  rw [traceNorm_eq_polW, ← hWdef, htr]
  exact (Complex.re_le_norm _).trans (hold_contr X Y hpsd)

variable {R : Type} [Fintype R] [DecidableEq R]

lemma bndH_kraus (K : ι0 → Matrix b a ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (f : Map a b)
    (hf : ∀ X, f X = ∑ i, K i * X * (K i)ᴴ) : BndH (R := R) f 1 := by
  intro Y
  have hfe : f = ∑ i, (Ad (K i) : Map a b) := by
    funext X
    rw [hf, Finset.sum_apply]
    rfl
  rw [hfe, stabH_sum, one_mul]
  simp only [stabH_Ad_rect]
  apply tn_kraus
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  have := congrFun (congrFun hK p2) q2
  rw [Matrix.sum_apply] at this
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
    ← Finset.mul_sum, this]
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]

end kraus2


section resol

variable {n : ℕ}

lemma sum_ofFn_prod : ∀ (m : ℕ) (f : Fin m → Bool → QOp n),
    ∑ t : Fin m → Bool, (List.ofFn fun j => f j (t j)).prod =
      (List.ofFn fun j => f j false + f j true).prod := by
  intro m
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, List.prod_cons, Fin.cons_zero,
      Fin.cons_succ]
    simp only [← Finset.mul_sum, ih (fun j => f j.succ), Fintype.sum_bool, ← add_mul]
    rw [add_comm (f 0 true)]

variable (C : StabilizerCode n)

lemma sum_synProj : ∑ t : Fin C.m → Bool, C.synProj t = 1 := by
  unfold StabilizerCode.synProj
  rw [sum_ofFn_prod C.m (fun j b => ((1 / 2 : ℂ)) • (1 + (if b then (-1 : ℂ) else 1) • C.gen j))]
  have : ∀ j : Fin C.m, ((1 / 2 : ℂ)) • (1 + (if false = true then (-1 : ℂ) else 1) • C.gen j) +
      ((1 / 2 : ℂ)) • (1 + (if true = true then (-1 : ℂ) else 1) • C.gen j) = 1 := by
    intro j
    simp only [Bool.false_eq_true, if_false, if_true, one_smul, neg_smul, ← smul_add]
    rw [show (1 : QOp n) + C.gen j + (1 + -C.gen j) = (2 : ℂ) • 1 by rw [two_smul]; abel,
      smul_smul]
    norm_num
  apply List.prod_eq_one
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact this j

lemma sum_proj : ∑ s : C.Syn, C.proj s = 1 := by
  unfold StabilizerCode.proj
  calc ∑ s : C.Syn, C.synProj s.1
      = ∑ t ∈ Finset.univ.filter (fun t => C.synProj t ≠ 0), C.synProj t :=
        (Finset.sum_subtype (p := fun t => C.synProj t ≠ 0)
          (Finset.univ.filter fun t => C.synProj t ≠ 0) (by simp) (fun t => C.synProj t)).symm
    _ = ∑ t, C.synProj t := Finset.sum_filter_ne_zero _
    _ = 1 := sum_synProj C

end resol


section tp

variable {a b ι0 : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype ι0]
  [DecidableEq ι0]

lemma trace_kraus (K : ι0 → Matrix b a ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (X : Matrix a a ℂ) :
    (∑ i, K i * X * (K i)ᴴ).trace = X.trace := by
  rw [Matrix.trace_sum]
  have : ∀ i, (K i * X * (K i)ᴴ).trace = ((K i)ᴴ * K i * X).trace := by
    intro i
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [this, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

lemma tn_psd' {κ : Type} [Fintype κ] [DecidableEq κ] {Y : Matrix κ κ ℂ} (hY : Y.PosSemidef) :
    N Y = Y.trace.re := by
  apply le_antisymm
  · rw [traceNorm_eq_polW]
    have hW := one_sub_WWs_psd Y
    have hX : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) -
        ((polW Y)ᴴ)ᴴ * (polW Y)ᴴ).PosSemidef := by
      rw [Matrix.conjTranspose_conjTranspose]
      simpa using hW
    have h := abs_trace_mul_psd_le (polW Y)ᴴ Y hY 1 zero_le_one hX
    rw [one_mul] at h
    exact (Complex.re_le_norm _).trans h
  · have h1 : (1 - (1 : Matrix κ κ ℂ) * (1 : Matrix κ κ ℂ)ᴴ).PosSemidef := by
      simp only [Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
      exact Matrix.PosSemidef.zero
    have h := hold_contr 1 Y h1
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
    exact (Complex.re_le_norm _).trans h

lemma abs_trace_le_tn {κ : Type} [Fintype κ] [DecidableEq κ] (Z : Matrix κ κ ℂ) :
    ‖Z.trace‖ ≤ N Z := by
  have h1 : (1 - (1 : Matrix κ κ ℂ) * (1 : Matrix κ κ ℂ)ᴴ).PosSemidef := by
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  have h := hold_contr 1 Z h1
  rwa [Matrix.conjTranspose_one, Matrix.one_mul] at h

lemma tn_single (x0 : a) : N (Matrix.single (x0, x0) (x0, x0) (1 : ℂ) : Matrix (a × a) (a × a) ℂ) = 1 := by
  set e : a × a → ℂ := fun p => if p = (x0, x0) then 1 else 0
  have hY : (Matrix.single (x0, x0) (x0, x0) (1 : ℂ) : Matrix (a × a) (a × a) ℂ) =
      Matrix.vecMulVec e (star e) := by
    ext p q
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, e]
    by_cases hp : p = (x0, x0) <;> by_cases hq : q = (x0, x0) <;> simp [hp, hq, eq_comm]
  rw [tn_psd' (by rw [hY]; exact Matrix.posSemidef_vecMulVec_self_star e)]
  simp [Matrix.trace_single_eq_same]

lemma trace_stab_single (Φ : Map a b) (hΦ0 : Φ 0 = 0) (x0 : a) :
    (stab Φ (Matrix.single (x0, x0) (x0, x0) (1 : ℂ) : Matrix (a × a) (a × a) ℂ)).trace =
      (Φ (Matrix.single x0 x0 1)).trace := by
  unfold RandomDimReduction.Channel.stabilize
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x0]
  · congr 1
    funext y
    congr 2
    ext x x'
    simp only [Matrix.single_apply, Prod.mk.injEq]
    by_cases hx : x = x0 <;> by_cases hx' : x' = x0 <;> simp [hx, hx', eq_comm]
  · intro r _ hr
    have : (fun x y => (Matrix.single (x0, x0) (x0, x0) (1 : ℂ) : Matrix (a × a) (a × a) ℂ)
        (r, x) (r, y)) = (0 : Matrix a a ℂ) := by
      funext x y
      rw [Matrix.single_apply, if_neg]
      · rfl
      · rintro ⟨h1, _⟩
        exact hr (Prod.mk.inj h1).1.symm
    simp only [this, hΦ0, Matrix.zero_apply, Finset.sum_const_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end tp

section meas

variable {n : ℕ} (C : StabilizerCode n)
variable {R : Type} [Fintype R] [DecidableEq R]

/-- Kraus operators of the syndrome measurement. -/
noncomputable def Km (s : C.Syn) : Matrix (C.Syn × Qb n) (Qb n) ℂ :=
  Matrix.of fun p y => if p.1 = s then C.proj s p.2 y else 0

lemma measure_kraus (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i) (Y : QOp n) :
    C.measure Y = ∑ s, Km C s * Y * (Km C s)ᴴ := by
  unfold StabilizerCode.measure
  refine Finset.sum_congr rfl fun s _ => ?_
  have hP : (C.proj s)ᴴ = C.proj s := synProj_herm C hcomm s.1
  have hPe : ∀ u v, C.proj s u v = star (C.proj s v u) := fun u v => by
    rw [← Matrix.conjTranspose_apply, hP]
  ext ⟨s1, x⟩ ⟨s2, y⟩
  unfold StabilizerCode.blockOp
  simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.mul_apply, Km, Matrix.of_apply,
    Matrix.conjTranspose_apply]
  by_cases h1 : s1 = s <;> by_cases h2 : s2 = s
  · subst h1; subst h2
    simp only [and_self, if_true, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hPe j y]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1]

lemma Km_sum (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i) :
    ∑ s, (Km C s)ᴴ * Km C s = 1 := by
  rw [← sum_proj C]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hP : (C.proj s)ᴴ = C.proj s := synProj_herm C hcomm s.1
  have hPP : C.proj s * C.proj s = C.proj s := synProj_idem C hcomm s.1
  ext y y'
  simp only [Matrix.mul_apply, Km, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp only [if_true]
    conv_rhs => rw [← hPP]
    conv_rhs => rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Matrix.conjTranspose_apply (C.proj s), hP]
  · intro t _ ht
    simp [ht]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma bndH_measure (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i) :
    BndH (R := R) C.measure 1 :=
  bndH_kraus (Km C) (Km_sum C hcomm) C.measure (measure_kraus C hcomm)

lemma trace_measure (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i) (Y : QOp n) :
    (C.measure Y).trace = Y.trace := by
  rw [measure_kraus C hcomm, trace_kraus _ (Km_sum C hcomm)]

lemma bndH_cptp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : Map a b) (hΦ : IsCPTP Φ) : BndH (R := R) Φ 1 := by
  obtain ⟨r, K, hK, hΦK⟩ := hΦ
  exact bndH_kraus K hK Φ hΦK

lemma trace_cptp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : Map a b) (hΦ : IsCPTP Φ) (X : Matrix a a ℂ) : (Φ X).trace = X.trace := by
  obtain ⟨r, K, hK, hΦK⟩ := hΦ
  rw [hΦK, trace_kraus K hK]

end meas


section expansion

variable {n D r : ℕ} (C : StabilizerCode n) (U : Circuit n D r) (η : ℝ) (Cs : C.Syn → PauliWord n)

lemma R_measure (R : Map (C.Syn × Qb n) (Lq C.k)) (hR : C.IsMWRecovery Cs R) :
    R ∘ C.measure = ∑ s, C.mwBlock Cs s := by
  obtain ⟨⟨r, K, hK, hRK⟩, hR2⟩ := hR
  funext Y
  simp only [Function.comp_apply, Finset.sum_apply]
  unfold StabilizerCode.measure
  rw [hRK]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hRK, hR2]

lemma AdU_eq : (Ad (U.unitary η) : Map (Qb n) (Qb n)) = ∑ B, U.FB η B := by
  have := CQAux39U.sum_FB U η Finset.univ
  rw [Finset.powerset_univ] at this
  rw [this]
  unfold Circuit.unitary
  congr 2
  funext α
  simp

lemma T1_eq (R : Map (C.Syn × Qb n) (Lq C.k)) (hR : C.IsMWRecovery Cs R) :
    R ∘ C.channelU (U.unitary η) = ∑ B, ∑ s, C.mwBlock Cs s ∘ U.FB η B ∘ C.encode := by
  unfold StabilizerCode.channelU
  rw [show R ∘ (C.measure ∘ Ad (U.unitary η) ∘ C.encode) =
    (R ∘ C.measure) ∘ Ad (U.unitary η) ∘ C.encode from rfl, R_measure C Cs R hR, AdU_eq U η]
  funext X
  simp only [Function.comp_apply, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mwBlock_sum]

end expansion

section comps

variable {V : Type} (G : SimpleGraph V)

lemma comp_sub {X K K' : Finset V} (hK : IsComponentOf G X K) (hK' : IsComponentOf G X K')
    {x : V} (hx : x ∈ K) (hx' : x ∈ K') : K ⊆ K' := by
  intro y hy
  have hconn : (G.induce (K : Set V)).Connected := hK.2.1
  have hreach := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  have key : ∀ z : (K : Set V), Relation.ReflTransGen (G.induce (K : Set V)).Adj ⟨x, hx⟩ z →
      z.1 ∈ K' := by
    intro z hz
    induction hz with
    | refl => exact hx'
    | @tail b c _ hbc ih =>
      by_contra hc
      have hadj : G.Adj b.1 c.1 := by simpa using hbc
      exact hK'.2.2 b.1 ih c.1 (hK.1 c.2) hc hadj
  exact key ⟨y, hy⟩ hreach

lemma comp_disj {X K K' : Finset V} (hK : IsComponentOf G X K) (hK' : IsComponentOf G X K')
    (hne : K ≠ K') : Disjoint K K' ∧ ∀ x ∈ K, ∀ y ∈ K', ¬ G.Adj x y := by
  have hdisj : Disjoint K K' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne (Finset.Subset.antisymm (comp_sub G hK hK' hx hx') (comp_sub G hK' hK hx' hx))
  refine ⟨hdisj, fun x hx y hy hadj => ?_⟩
  exact hK.2.2 x hx y (hK'.1 hy) (Finset.disjoint_right.mp hdisj hy) hadj

end comps

lemma lcc_compat {n D r d : ℕ} (C : StabilizerCode n) (c : Circuit n D r) (Cs : C.Syn → PauliWord n)
    (J : Finset (Finset (Fin n))) (B : Finset (Loc c.size)) (s : C.Syn)
    (h : C.LargeComponentsContain c Cs d J B s) : C.IsCompatible d J := by
  refine ⟨fun K hK => ⟨(h K hK).1.2.1, (h K hK).2⟩, fun K hK K' hK' hne => ?_⟩
  exact comp_disj C.checkGraph (h K hK).1 (h K' hK').1 hne


section inclexcl

variable {R : Type} [Fintype R] [DecidableEq R]

lemma bndH_smul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {f : Map a b} {K : ℝ} (hf : BndH (R := R) f K) (z : ℂ) : BndH (R := R) (z • f) (‖z‖ * K) := by
  intro Y
  rw [stabH_smul, tn_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf Y) (norm_nonneg _)

lemma sum_scalar {ι : Type} {a : Type} [Fintype a] [DecidableEq a] (t : Finset ι)
    (f : ι → Map a a) (h : ∀ i ∈ t, ∃ μ : ℂ, ∀ X, f i X = μ • X) :
    ∃ μ : ℂ, ∀ X, (∑ i ∈ t, f i) X = μ • X := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun X => by simp⟩
  | insert x t hx ih =>
    obtain ⟨μ1, h1⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨μ2, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨μ1 + μ2, fun X => ?_⟩
    rw [Finset.sum_insert hx, Pi.add_apply, h1, h2, add_smul]

lemma incl_excl_coeff {α : Type} [Fintype α] [DecidableEq α] (L : Finset α) :
    ∑ J ∈ (Finset.univ : Finset (Finset α)).filter (· ≠ ∅),
      (if J ⊆ L then (-1 : ℂ) ^ (J.card + 1) else 0) = if L = ∅ then 0 else 1 := by
  rw [← Finset.sum_filter, Finset.filter_filter]
  have e : (Finset.univ : Finset (Finset α)).filter (fun J => J ≠ ∅ ∧ J ⊆ L) =
      L.powerset.erase ∅ := by
    ext J
    simp [and_comm]
  rw [e]
  have h := Finset.sum_powerset_neg_one_pow_card (x := L)
  have h' : ∑ m ∈ L.powerset, ((-1 : ℂ) ^ m.card) = if L = ∅ then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) h
    simpa [apply_ite] using this
  have hsplit := Finset.sum_erase_add L.powerset (fun J => (-1 : ℂ) ^ (J.card + 1))
    (Finset.empty_mem_powerset L)
  simp only [Finset.card_empty, zero_add, pow_one] at hsplit
  have hneg : ∑ J ∈ L.powerset, (-1 : ℂ) ^ (J.card + 1) = -(if L = ∅ then 1 else 0) := by
    rw [← h']
    simp only [pow_succ, mul_neg_one, Finset.sum_neg_distrib]
  rw [hneg] at hsplit
  split_ifs at hsplit ⊢ with hL
  · linear_combination hsplit
  · linear_combination hsplit

end inclexcl

section mainexp

variable {n D r d : ℕ} (C : StabilizerCode n) (c : Circuit n D r) (Cs : C.Syn → PauliWord n)
  (η : ℝ)

open Classical in
/-- The large components of `Γ[S_{B,s}]`. -/
noncomputable def LC (d : ℕ) (B : Finset (Loc c.size)) (s : C.Syn) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun K => IsComponentOf C.checkGraph (C.suppBs c Cs B s) K ∧ d ≤ K.card

lemma lcc_iff_sub (J : Finset (Finset (Fin n))) (B : Finset (Loc c.size)) (s : C.Syn) :
    C.LargeComponentsContain c Cs d J B s ↔ J ⊆ LC C c Cs d B s := by
  constructor
  · intro h K hK
    simp only [LC, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h K hK
  · intro h K hK
    have := h hK
    simp only [LC, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this

lemma T1_sub_T0 :
    (∑ B, ∑ s, C.mwBlock Cs s ∘ c.FB η B ∘ C.encode) -
      (∑ B, ∑ s ∈ Finset.univ.filter (fun s => LC C c Cs d B s = ∅),
        C.mwBlock Cs s ∘ c.FB η B ∘ C.encode) =
    ∑ J ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅),
      ((-1 : ℂ) ^ (J.card + 1)) • C.WJ c Cs η d J := by
  classical
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ B, (∑ s, C.mwBlock Cs s ∘ c.FB η B ∘ C.encode) -
      ∑ s ∈ Finset.univ.filter (fun s => LC C c Cs d B s = ∅),
        C.mwBlock Cs s ∘ c.FB η B ∘ C.encode =
      ∑ s, ∑ J ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅),
        (if J ⊆ LC C c Cs d B s then (-1 : ℂ) ^ (J.card + 1) else 0) •
          (C.mwBlock Cs s ∘ c.FB η B ∘ C.encode) := by
    intro B
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_smul, incl_excl_coeff]
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C.Syn))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold StabilizerCode.WJ
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lcc_iff_sub C c Cs J B s]
  split_ifs <;> simp

end mainexp


section numeric

lemma min_exp_le (x : ℝ) (hx : 0 ≤ x) : min (Real.exp x - 1) 1 ≤ 2 * x := by
  by_cases h : 1 / 2 ≤ x
  · exact (min_le_right _ _).trans (by linarith)
  · push Not at h
    have h1 : |x| ≤ 1 := by rw [abs_of_nonneg hx]; linarith
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 : Real.exp x - 1 - x ≤ x ^ 2 := (le_abs_self _).trans h2
    refine (min_le_left _ _).trans ?_
    nlinarith

lemma geom_tail_le (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (d m : ℕ) :
    ∑ j ∈ Finset.Ico d m, ρ ^ j ≤ ρ ^ d / (1 - ρ) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_or_gt m d with hmd | hdm
  · rw [Finset.Ico_eq_empty_of_le hmd, Finset.sum_empty, zero_mul]
    positivity
  · have : (∑ j ∈ Finset.Ico d m, ρ ^ j) * (1 - ρ) = ρ ^ d - ρ ^ m := by
      induction m with
      | zero => omega
      | succ m ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hdm with h | h
        · rw [Finset.sum_Ico_succ_top h.le, add_mul, ih h]
          ring
        · subst h
          simp
          ring
    rw [this]
    have : 0 ≤ ρ ^ m := pow_nonneg hρ0 m
    linarith

end numeric

section degree

variable {n : ℕ} (C : StabilizerCode n)

open Classical in
lemma checkGraph_degree (w ℓ : ℕ) (hL : C.IsLDPC w ℓ) (v : Fin n) :
    (Finset.univ.filter (C.checkGraph.Adj v)).card ≤ ℓ * (w - 1) := by
  set Jv := Finset.univ.filter fun j => v ∈ pauliSupp (C.word j)
  have hsub : Finset.univ.filter (C.checkGraph.Adj v) ⊆
      Jv.biUnion fun j => (pauliSupp (C.word j)).erase v := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    unfold StabilizerCode.checkGraph at hy
    rw [SimpleGraph.fromRel_adj] at hy
    obtain ⟨hne, h⟩ := hy
    rw [Finset.mem_biUnion]
    rcases h with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
    · exact ⟨j, by simp [Jv, h1], Finset.mem_erase.mpr ⟨Ne.symm hne, h2⟩⟩
    · exact ⟨j, by simp [Jv, h2], Finset.mem_erase.mpr ⟨Ne.symm hne, h1⟩⟩
  calc (Finset.univ.filter (C.checkGraph.Adj v)).card
      ≤ (Jv.biUnion fun j => (pauliSupp (C.word j)).erase v).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Jv, ((pauliSupp (C.word j)).erase v).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Jv, (w - 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hvj : v ∈ pauliSupp (C.word j) := (Finset.mem_filter.mp hj).2
        rw [Finset.card_erase_of_mem hvj]
        have := hL.1 j
        unfold weight at this
        omega
    _ = Jv.card * (w - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ℓ * (w - 1) := Nat.mul_le_mul_right _ (hL.2 v)

end degree


section xi

variable {n : ℕ} (C : StabilizerCode n)

open Classical in
/-- The connected sets with at least `d` qubits. -/
noncomputable def Cd (d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun K => IsConnectedSet C.checkGraph K ∧ d ≤ K.card

open Classical in
lemma Xi_bound (w ℓ d : ℕ) (hL : C.IsLDPC w ℓ) (hd : 1 ≤ d) (lam : ℝ) (hlam : 0 ≤ lam)
    (hρ : chiMW w ℓ * lam < 1) :
    ∑ K ∈ Cd C d, lam ^ K.card ≤
      (n / chiMW w ℓ) * ((chiMW w ℓ * lam) ^ d / (1 - chiMW w ℓ * lam)) := by
  set χ := chiMW w ℓ with hχ
  have hχ1 : 1 ≤ χ := le_max_left _ _
  have hχ0 : 0 < χ := by linarith
  set ρ := χ * lam with hρdef
  have hρ0 : 0 ≤ ρ := mul_nonneg hχ0.le hlam
  have hmaps : ∀ K ∈ Cd C d, K.card ∈ Finset.range (n + 1) := by
    intro K _
    rw [Finset.mem_range]
    have := Finset.card_le_univ K
    simp only [Fintype.card_fin] at this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ∑ K ∈ (Cd C d).filter (fun K => K.card = j), lam ^ K.card ≤
        if d ≤ j then (n : ℝ) / χ * ρ ^ j else 0 := by
    intro j _
    have e : ∑ K ∈ (Cd C d).filter (fun K => K.card = j), lam ^ K.card =
        ((Cd C d).filter (fun K => K.card = j)).card * lam ^ j := by
      rw [Finset.sum_congr rfl (fun K hK => by rw [(Finset.mem_filter.mp hK).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [e]
    split_ifs with hdj
    · have hj1 : 1 ≤ j := le_trans hd hdj
      have hsub : (Cd C d).filter (fun K => K.card = j) ⊆
          (Finset.univ : Finset (Finset (Fin n))).filter
            (fun K => K.card = j ∧ IsConnectedSet C.checkGraph K) := by
        intro K hK
        simp only [Cd, Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
        exact ⟨hK.2, hK.1.1⟩
      have h13 := CoherentQLDPC.lemma_13 C.checkGraph (ℓ * (w - 1))
        (fun v => checkGraph_degree C w ℓ hL v) j hj1
      simp only [Fintype.card_fin] at h13
      have hcard : (((Cd C d).filter (fun K => K.card = j)).card : ℝ) ≤ n * χ ^ (j - 1) := by
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (le_of_le_of_eq h13 rfl)
      calc (((Cd C d).filter (fun K => K.card = j)).card : ℝ) * lam ^ j
          ≤ n * χ ^ (j - 1) * lam ^ j := mul_le_mul_of_nonneg_right hcard (pow_nonneg hlam _)
        _ = n / χ * ρ ^ j := by
            rw [hρdef, mul_pow]
            have : χ ^ j = χ ^ (j - 1) * χ := by
              rw [← pow_succ]; congr 1; omega
            rw [this]
            field_simp
    · have : (Cd C d).filter (fun K => K.card = j) = ∅ := by
        ext K
        simp only [Cd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2
        omega
      rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]
  calc ∑ j ∈ Finset.range (n + 1), ∑ K ∈ (Cd C d).filter (fun K => K.card = j), lam ^ K.card
      ≤ ∑ j ∈ Finset.range (n + 1), (if d ≤ j then (n : ℝ) / χ * ρ ^ j else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.Ico d (n + 1), (n : ℝ) / χ * ρ ^ j := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
    _ = (n : ℝ) / χ * ∑ j ∈ Finset.Ico d (n + 1), ρ ^ j := by rw [Finset.mul_sum]
    _ ≤ (n : ℝ) / χ * (ρ ^ d / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left (geom_tail_le ρ hρ0 hρ d (n + 1)) (by positivity)

open Classical in
lemma S_bound (d : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∑ J ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅),
      (if C.IsCompatible d J then lam ^ (J.biUnion id).card else 0) ≤
        Real.exp (∑ K ∈ Cd C d, lam ^ K.card) - 1 := by
  classical
  rw [← Finset.sum_filter]
  set A := ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅)).filter
    (fun J => C.IsCompatible d J)
  have hA : A ⊆ (Cd C d).powerset.erase ∅ := by
    intro J hJ
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    rw [Finset.mem_erase, Finset.mem_powerset]
    refine ⟨hJ.1, fun K hK => ?_⟩
    simp only [Cd, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ.2.1 K hK
  have hval : ∀ J ∈ A, lam ^ (J.biUnion id).card = ∏ K ∈ J, lam ^ K.card := by
    intro J hJ
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    have hdisj : (J : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro K hK K' hK' hne
      exact (hJ.2.2 K hK K' hK' hne).1
    rw [Finset.card_biUnion hdisj, Finset.prod_pow_eq_pow_sum]
    rfl
  calc ∑ J ∈ A, lam ^ (J.biUnion id).card
      = ∑ J ∈ A, ∏ K ∈ J, lam ^ K.card := Finset.sum_congr rfl hval
    _ ≤ ∑ J ∈ (Cd C d).powerset.erase ∅, ∏ K ∈ J, lam ^ K.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hA
          (fun J _ _ => Finset.prod_nonneg fun K _ => pow_nonneg hlam _)
    _ = ∏ K ∈ Cd C d, (1 + lam ^ K.card) - 1 := by
        rw [Finset.prod_one_add, Finset.sum_erase_eq_sub (Finset.empty_mem_powerset _),
          Finset.prod_empty]
    _ ≤ Real.exp (∑ K ∈ Cd C d, lam ^ K.card) - 1 := by
        rw [Real.exp_sum]
        have : ∏ K ∈ Cd C d, (1 + lam ^ K.card) ≤ ∏ K ∈ Cd C d, Real.exp (lam ^ K.card) :=
          Finset.prod_le_prod (fun K _ => by positivity)
            (fun K _ => by linarith [Real.add_one_le_exp (lam ^ K.card)])
        linarith

end xi

end CQAux39V

open CQAux39T CQAux39U CQAux39V in
theorem part_a (w ℓ D r : ℕ) (hr : 1 ≤ r) {n : ℕ} (C : StabilizerCode n) (hC : C.IsValid)
    (hL : C.IsLDPC w ℓ) (d : ℕ) (hd1 : 1 ≤ d) (hd : C.DistanceAtLeast d) (η : ℝ)
    (hη : |η| ≤ Real.pi / 2) (hρ : chiMW w ℓ * lambdaMW D r (2 * Real.sin |η|) < 1)
    (U : Circuit n D r) (Cs : C.Syn → PauliWord n) (hCs : C.IsMWCorrection Cs)
    (R : Map (C.Syn × Qb n) (Lq C.k)) (hR : C.IsMWRecovery Cs R) :
    C.decErr R (C.channelU (U.unitary η)) ≤
      ENNReal.ofReal (2 * n / (chiMW w ℓ * (1 - chiMW w ℓ * lambdaMW D r (2 * Real.sin |η|)))
        * (chiMW w ℓ * lambdaMW D r (2 * Real.sin |η|)) ^ d) := by
  classical
  obtain ⟨hcomm, hVV, hVV'⟩ := hC
  set a := 2 * Real.sin |η| with ha_def
  have ha0 : 0 ≤ a := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η) (by linarith [Real.pi_pos])
    rw [ha_def]; linarith
  set lam := lambdaMW D r a with hlam_def
  set χ := chiMW w ℓ with hχ_def
  have hχ1 : 1 ≤ χ := le_max_left _ _
  have hlam0 : 0 ≤ lam := by
    rw [hlam_def]; unfold lambdaMW; exact mul_nonneg (by positivity) (Real.rpow_nonneg ha0 _)
  set ρ := χ * lam with hρ_def
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) hlam0
  have ha1 : a ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 ≤ a ^ ((1 : ℝ) / (2 * r)) := Real.one_le_rpow hcon.le (by positivity)
    have h2 : a ^ ((1 : ℝ) / (2 * r)) ≤ lam := by
      rw [hlam_def]; unfold lambdaMW
      have : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
      nlinarith [Real.rpow_nonneg ha0 ((1 : ℝ) / (2 * r))]
    have h3 : lam ≤ ρ := by rw [hρ_def]; nlinarith
    linarith
  -- the expansion
  set X : Finset (Loc U.size) → C.Syn → Map (Lq C.k) (Lq C.k) := fun B s =>
    C.mwBlock Cs s ∘ U.FB η B ∘ C.encode with hX
  set T1 := R ∘ C.channelU (U.unitary η) with hT1
  have hT1e : T1 = ∑ B, ∑ s, X B s := T1_eq C U η Cs R hR
  set T0 := ∑ B, ∑ s ∈ Finset.univ.filter (fun s => LC C U Cs d B s = ∅), X B s with hT0
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, ∀ Y, T0 Y = μ • Y := by
    rw [hT0]
    apply sum_scalar
    intro B _
    have := sum_scalar (Finset.univ.filter (fun s => LC C U Cs d B s = ∅)) (fun s => X B s)
    apply this
    intro s hs
    rw [Finset.mem_filter] at hs
    have hsmall : AllComponentsSmall C.checkGraph (C.suppBs U Cs B s) d := by
      intro K hK
      by_contra hcon
      push Not at hcon
      have : K ∈ LC C U Cs d B s := by
        simp only [LC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hK, hcon⟩
      rw [hs.2] at this
      exact Finset.notMem_empty K this
    exact (CoherentQLDPC.lemma_16 C ⟨hcomm, hVV, hVV'⟩ hd U η Cs hCs B s).1 hsmall
  have hdiff : T1 - T0 = ∑ J ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅),
      ((-1 : ℂ) ^ (J.card + 1)) • C.WJ U Cs η d J := by
    rw [hT1e, hT0]
    exact T1_sub_T0 C U Cs η
  set S := ∑ J ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅),
      (if C.IsCompatible d J then lam ^ (J.biUnion id).card else 0) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun J _ => by split_ifs <;> positivity
  have hB : BndH (R := Lq C.k) (T1 - T0) S := by
    rw [hdiff, hS]
    apply bndH_sum
    intro J hJ
    have hJne : J ≠ ∅ := (Finset.mem_filter.mp hJ).2
    split_ifs with hcomp
    · have h1 := WJ_bnd_aux hr C ⟨hcomm, hVV, hVV'⟩ U η hη ha1 Cs hCs J
        (Finset.nonempty_iff_ne_empty.mpr hJne) hcomp
      have h2 := bndH_smul h1 ((-1 : ℂ) ^ (J.card + 1))
      simpa using h2
    · have hW : C.WJ U Cs η d J = 0 := by
        unfold StabilizerCode.WJ
        refine Finset.sum_eq_zero fun B _ => ?_
        have : Finset.univ.filter (fun s => C.LargeComponentsContain U Cs d J B s) = ∅ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun h => hcomp (lcc_compat C U Cs J B s h)
        rw [this, Finset.sum_empty]
      rw [hW, smul_zero]
      exact bndH_zero
  -- the numeric bound
  set Ξb := (n / χ) * (ρ ^ d / (1 - ρ)) with hΞb
  have hΞb0 : 0 ≤ Ξb := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have hSle : S ≤ Real.exp Ξb - 1 := by
    refine (S_bound C d lam hlam0).trans ?_
    have := Xi_bound C w ℓ d hL hd1 lam hlam0 hρ
    have := Real.exp_le_exp.mpr this
    linarith
  -- contraction of `T1`
  have hU := CQAux39U.layered_unitary U (U.gate η) (fun α => by
    have := CQAux39U.gate_mem_unitary U η Finset.univ α
    simpa using this)
  have hT1b : BndH (R := Lq C.k) T1 1 := by
    have h := bndH_comp (bndH_cptp (R := Lq C.k) R hR.1)
      (bndH_comp (bndH_measure (R := Lq C.k) C hcomm)
        (bndH_comp (bndH_Ad_unitary (R := Lq C.k) hU.1 hU.2)
          (bndH_isometry (R := Lq C.k) C.V hVV) zero_le_one) zero_le_one) zero_le_one
    simp only [mul_one] at h
    exact h
  -- `|1 − μ| ≤ S`
  have hT1zero : T1 0 = 0 := by
    rw [hT1]
    simp only [Function.comp_apply, StabilizerCode.channelU, StabilizerCode.encode, Ad,
      Matrix.mul_zero, Matrix.zero_mul]
    unfold StabilizerCode.measure StabilizerCode.blockOp
    obtain ⟨r', K, hK, hRK⟩ := hR.1
    rw [hRK]
    simp
  have hμ1 : ‖1 - μ‖ ≤ S := by
    set x0 : Lq C.k := fun _ => 0
    have htr := trace_stab_single (T1 - T0) (by rw [Pi.sub_apply, hT1zero, hμ, smul_zero,
      sub_zero]) x0
    have hσ : (Matrix.single x0 x0 (1 : ℂ)).trace = 1 := Matrix.trace_single_eq_same _ _
    have hT1tr : (T1 (Matrix.single x0 x0 1)).trace = 1 := by
      rw [hT1]
      simp only [Function.comp_apply, StabilizerCode.channelU, StabilizerCode.encode]
      rw [trace_cptp R hR.1, trace_measure C hcomm]
      simp only [Ad]
      have hU1' : (U.unitary η)ᴴ * U.unitary η = 1 := hU.1
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1', Matrix.one_mul,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul, hσ]
    have hT0tr : (T0 (Matrix.single x0 x0 1)).trace = μ := by
      rw [hμ, Matrix.trace_smul, hσ, smul_eq_mul, mul_one]
    rw [Pi.sub_apply, Matrix.trace_sub, hT1tr, hT0tr] at htr
    have h1 := abs_trace_le_tn (RandomDimReduction.Channel.stabilize (T1 - T0) (Matrix.single (x0, x0) (x0, x0) (1 : ℂ)))
    rw [htr] at h1
    have h2 := hB (Matrix.single (x0, x0) (x0, x0) (1 : ℂ))
    rw [tn_single, mul_one] at h2
    exact h1.trans h2
  -- the diamond norm of `T1 − id`
  have hmain : ∀ Y : Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ,
      QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (T1 - id) Y) ≤ 2 * min S 1 * QAlgorithms.traceNorm Y := by
    intro Y
    have hY0 := tn_nonneg Y
    have e1 : RandomDimReduction.Channel.stabilize (T1 - id) Y = RandomDimReduction.Channel.stabilize (T1 - T0) Y + ((μ - 1) • Y) := by
      have : (T1 - id : Map (Lq C.k) (Lq C.k)) = (T1 - T0) + (μ - 1) • (id : Map (Lq C.k) (Lq C.k)) := by
        funext Z
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hμ, id, sub_smul, one_smul]
        abel
      rw [this, stabH_add, stabH_smul]
      congr 1
    have b1 : QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (T1 - id) Y) ≤ 2 * S * QAlgorithms.traceNorm Y := by
      rw [e1]
      refine (tn_add _ _).trans ?_
      rw [tn_smul]
      have := hB Y
      have h' : ‖μ - 1‖ = ‖1 - μ‖ := norm_sub_rev _ _
      rw [h']
      nlinarith [mul_le_mul_of_nonneg_right hμ1 hY0]
    have b2 : QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (T1 - id) Y) ≤ 2 * QAlgorithms.traceNorm Y := by
      have e2 : RandomDimReduction.Channel.stabilize (T1 - id) Y = RandomDimReduction.Channel.stabilize T1 Y - Y := by
        rw [sub_eq_add_neg, stabH_add]
        have : RandomDimReduction.Channel.stabilize (-id : Map (Lq C.k) (Lq C.k)) Y = -Y := by
          have := stabH_smul (R := Lq C.k) (-1 : ℂ) (id : Map (Lq C.k) (Lq C.k)) Y
          simp only [neg_one_smul] at this
          rw [this]
          ext i j; rfl
        rw [this, ← sub_eq_add_neg]
      rw [e2, sub_eq_add_neg]
      refine (tn_add _ _).trans ?_
      rw [tn_neg]
      have := hT1b Y
      linarith
    rcases le_total S 1 with h | h
    · rw [min_eq_left h]; exact b1
    · rw [min_eq_right h]; linarith
  have hdn : dnorm (T1 - id) ≤ ENNReal.ofReal (2 * min S 1) := by
    show RandomDimReduction.Channel.diamond _ ≤ _
    unfold RandomDimReduction.Channel.diamond
    refine iSup₂_le fun Y hY => ENNReal.ofReal_le_ofReal ?_
    have hY' : QAlgorithms.traceNorm Y ≤ 1 := (tn_congr_inst _ _ Y).trans_le hY
    have hm0 : 0 ≤ 2 * min S 1 := by positivity
    calc _ = QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (T1 - id) Y) := tn_congr_inst _ _ _
      _ ≤ 2 * min S 1 * QAlgorithms.traceNorm Y := hmain Y
      _ ≤ 2 * min S 1 * 1 := mul_le_mul_of_nonneg_left hY' hm0
      _ = 2 * min S 1 := mul_one _
  have hfin : min S 1 ≤ 2 * n / (χ * (1 - ρ)) * ρ ^ d := by
    have h1 : min S 1 ≤ min (Real.exp Ξb - 1) 1 := min_le_min_right _ hSle
    have h2 := min_exp_le Ξb hΞb0
    have h3 : 2 * Ξb = 2 * n / (χ * (1 - ρ)) * ρ ^ d := by
      rw [hΞb]
      have : 0 < 1 - ρ := by linarith
      have : 0 < χ := by linarith
      field_simp
    linarith
  unfold StabilizerCode.decErr
  rw [← hT1]
  calc dnorm (T1 - id) / 2 ≤ ENNReal.ofReal (2 * min S 1) / 2 := by gcongr
    _ = ENNReal.ofReal (min S 1) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    _ ≤ ENNReal.ofReal (2 * n / (χ * (1 - ρ)) * ρ ^ d) := ENNReal.ofReal_le_ofReal hfin

namespace CQAux39W

open Filter

lemma rho_lt (D r : ℕ) (hr : 1 ≤ r) (χ : ℝ) (hχ : 0 < χ) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (η : ℝ) (hη : |η| < Real.arcsin ((1 / 2) * q ^ (2 * r))) :
    |η| ≤ Real.pi / 2 ∧ χ * lambdaMW D r (2 * Real.sin |η|) < χ * 2 ^ D * q := by
  have hy0 : 0 < (1 / 2) * q ^ (2 * r) := by positivity
  have hy1 : (1 / 2) * q ^ (2 * r) ≤ 1 / 2 := by
    have : q ^ (2 * r) ≤ 1 := pow_le_one₀ hq.le hq1
    linarith
  have harc : Real.arcsin ((1 / 2) * q ^ (2 * r)) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  refine ⟨by linarith, ?_⟩
  have hsin : Real.sin |η| < (1 / 2) * q ^ (2 * r) := by
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg η, Real.pi_pos]) harc hη
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at this
  set a := 2 * Real.sin |η| with ha
  have ha0 : 0 ≤ a := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg η) (by linarith [Real.pi_pos])
    rw [ha]; linarith
  have ha' : a < q ^ (2 * r) := by rw [ha]; linarith
  have hr0 : (0 : ℝ) < 1 / (2 * r) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  have h1 : a ^ ((1 : ℝ) / (2 * r)) < (q ^ (2 * r)) ^ ((1 : ℝ) / (2 * r)) :=
    Real.rpow_lt_rpow ha0 ha' hr0
  have h2 : (q ^ (2 * r)) ^ ((1 : ℝ) / (2 * r)) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    have : ((2 * r : ℕ) : ℝ) * (1 / (2 * r)) = 1 := by
      push_cast
      have : (2 : ℝ) * r ≠ 0 := by
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        positivity
      field_simp
    rw [this, Real.rpow_one]
  rw [h2] at h1
  unfold lambdaMW
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  calc χ * (2 ^ D * a ^ ((1 : ℝ) / (2 * r))) = χ * 2 ^ D * a ^ ((1 : ℝ) / (2 * r)) := by ring
    _ < χ * 2 ^ D * q := mul_lt_mul_of_pos_left h1 (by positivity)

lemma asym_b (cd : ℝ) (hcd : 0 < cd) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < Real.exp (-(1 / cd)))
    (N d : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hd1 : ∀ i, 1 ≤ d i)
    (hcdN : ∀ i, cd * Real.log (N i) ≤ d i) (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, K * N i * ρ ^ d i ≤ ε := by
  rcases eq_or_lt_of_le hρ0 with h0 | hpos
  · refine ⟨0, fun i _ => ?_⟩
    rw [← h0, zero_pow (by have := hd1 i; omega), mul_zero]
    exact hε.le
  have hexp1 : Real.exp (-(1 / cd)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < 1 / cd := by positivity
    linarith
  have hρ1 : ρ < 1 := lt_of_lt_of_le hρ hexp1
  have hlog : Real.log ρ < -(1 / cd) := by
    rw [← Real.exp_lt_exp, Real.exp_log hpos]; exact hρ
  set δ := -(1 + cd * Real.log ρ) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    have : cd * Real.log ρ < cd * (-(1 / cd)) := mul_lt_mul_of_pos_left hlog hcd
    rw [mul_neg, mul_one_div_cancel hcd.ne'] at this
    linarith
  have hlim : Tendsto (fun i => ((N i : ℕ) : ℝ) ^ (-δ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδpos).comp (tendsto_natCast_atTop_atTop.comp hN)
  have hev : ∀ᶠ i in atTop, ((N i : ℕ) : ℝ) ^ (-δ) ≤ ε / K ∧ 1 ≤ N i := by
    refine (hlim.eventually (ge_mem_nhds (by positivity))).and ?_
    exact hN.eventually (eventually_ge_atTop 1)
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hev
  refine ⟨i₀, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hi₀ i hi
  have hx : (0 : ℝ) < N i := by exact_mod_cast h2
  have hρd : ρ ^ d i ≤ ρ ^ (cd * Real.log (N i)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hρ1.le (hcdN i)
  have hkey : (N i : ℝ) * ρ ^ (cd * Real.log (N i)) = (N i : ℝ) ^ (-δ) := by
    rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hx, hδ]
    calc (N i : ℝ) * Real.exp (Real.log ρ * (cd * Real.log (N i)))
        = Real.exp (Real.log (N i)) * Real.exp (Real.log ρ * (cd * Real.log (N i))) := by
          rw [Real.exp_log hx]
      _ = Real.exp (Real.log (N i) * -(-(1 + cd * Real.log ρ))) := by
          rw [← Real.exp_add]; congr 1; ring
  calc K * N i * ρ ^ d i ≤ K * (N i * ρ ^ (cd * Real.log (N i))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρd hx.le) hK.le
    _ = K * (N i : ℝ) ^ (-δ) := by rw [hkey]
    _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left h1 hK.le
    _ = ε := by field_simp

lemma asym_c (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (N d : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hd1 : ∀ i, 1 ≤ d i)
    (hdiv : Tendsto (fun i => (d i : ℝ) / Real.log (N i)) atTop atTop)
    (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, K * N i * ρ ^ d i ≤ ε := by
  rcases eq_or_lt_of_le hρ0 with h0 | hpos
  · refine ⟨0, fun i _ => ?_⟩
    rw [← h0, zero_pow (by have := hd1 i; omega), mul_zero]
    exact hε.le
  have hlog : Real.log ρ < 0 := Real.log_neg hpos hρ1
  set M := 2 / (-Real.log ρ) with hM
  have hMpos : 0 < M := by rw [hM]; apply div_pos (by norm_num); linarith
  have hlim : Tendsto (fun i => ((N i : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hev : ∀ᶠ i in atTop, ((N i : ℕ) : ℝ)⁻¹ ≤ ε / K ∧ 3 ≤ N i ∧ M ≤ (d i : ℝ) / Real.log (N i) := by
    refine (hlim.eventually (ge_mem_nhds (by positivity))).and
      ((hN.eventually (eventually_ge_atTop 3)).and (hdiv.eventually (eventually_ge_atTop M)))
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hev
  refine ⟨i₀, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hi₀ i hi
  have hx : (0 : ℝ) < N i := by have : (3 : ℝ) ≤ N i := by exact_mod_cast h2
                                linarith
  have hlogN : 0 < Real.log (N i) := Real.log_pos (by have : (3 : ℝ) ≤ N i := by exact_mod_cast h2
                                                      linarith)
  have hdM : M * Real.log (N i) ≤ d i := by
    rwa [le_div_iff₀ hlogN] at h3
  have hρd : (N i : ℝ) * ρ ^ d i ≤ ((N i : ℕ) : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos]
    conv_lhs => rw [← Real.exp_log hx]
    rw [← Real.exp_add]
    rw [← Real.exp_log (inv_pos.mpr hx), Real.log_inv]
    apply Real.exp_le_exp.mpr
    have : Real.log ρ * d i ≤ Real.log ρ * (M * Real.log (N i)) :=
      mul_le_mul_of_nonpos_left hdM hlog.le
    have e : Real.log ρ * (M * Real.log (N i)) = -2 * Real.log (N i) := by
      rw [hM, show Real.log ρ * (2 / -Real.log ρ * Real.log (N i)) =
        -2 * Real.log (N i) * (Real.log ρ / Real.log ρ) by ring, div_self hlog.ne, mul_one]
    linarith
  calc K * N i * ρ ^ d i = K * (N i * ρ ^ d i) := by ring
    _ ≤ K * ((N i : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hρd hK.le
    _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left h1 hK.le
    _ = ε := by field_simp

end CQAux39W


namespace CQAux39R

open scoped MatrixOrder ComplexOrder

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]

lemma spec_nonneg (M : Matrix ρ κ ℂ) : ∀ x ∈ spectrum ℝ (Mᴴ * M), 0 ≤ x := by
  intro x hx
  have hA := posSemidef_conjTranspose_mul_self M
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma sa (M : Matrix ρ κ ℂ) : IsSelfAdjoint (Mᴴ * M) :=
  (posSemidef_conjTranspose_mul_self M).isHermitian

lemma fin_cont (M : Matrix ρ κ ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (Mᴴ * M)) :=
  Matrix.finite_real_spectrum.continuousOn _

noncomputable def absM (M : Matrix ρ κ ℂ) : Matrix κ κ ℂ := cfc Real.sqrt (Mᴴ * M)
noncomputable def pinvM (M : Matrix ρ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
noncomputable def projM (M : Matrix ρ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
noncomputable def polW (M : Matrix ρ κ ℂ) : Matrix ρ κ ℂ := M * pinvM M

lemma pinvM_herm (M : Matrix ρ κ ℂ) : (pinvM M)ᴴ = pinvM M := by
  have : IsSelfAdjoint (pinvM M) := cfc_predicate _ _
  exact this

lemma projM_herm (M : Matrix ρ κ ℂ) : (projM M)ᴴ = projM M := by
  have : IsSelfAdjoint (projM M) := cfc_predicate _ _
  exact this

lemma absM_herm (M : Matrix ρ κ ℂ) : (absM M)ᴴ = absM M := by
  have : IsSelfAdjoint (absM M) := cfc_predicate _ _
  exact this

lemma absM_sq (M : Matrix ρ κ ℂ) : absM M * absM M = Mᴴ * M := by
  unfold absM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  calc cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) (Mᴴ * M) = cfc (fun x : ℝ => x) (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        exact Real.mul_self_sqrt (spec_nonneg M x hx)
    _ = Mᴴ * M := cfc_id' ℝ (Mᴴ * M) (sa M)

lemma pinv_abs (M : Matrix ρ κ ℂ) : pinvM M * absM M = projM M := by
  unfold pinvM absM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x hx => ?_
  have hx0 := spec_nonneg M x hx
  split_ifs with h
  · subst h; simp
  · have : Real.sqrt x ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
    exact inv_mul_cancel₀ this

lemma mul_projM (M : Matrix ρ κ ℂ) : M * projM M = M := by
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

lemma polW_abs (M : Matrix ρ κ ℂ) : polW M * absM M = M := by
  unfold polW
  rw [Matrix.mul_assoc, pinv_abs, mul_projM]

lemma polW_star_polW (M : Matrix ρ κ ℂ) : (polW M)ᴴ * polW M = projM M := by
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

lemma projM_idem (M : Matrix ρ κ ℂ) : projM M * projM M = projM M := by
  unfold projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs <;> simp

lemma pinv_proj (M : Matrix ρ κ ℂ) : pinvM M * projM M = pinvM M := by
  unfold pinvM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs with h
  · subst h; simp
  · simp

lemma polW_polW_star_idem (M : Matrix ρ κ ℂ) :
    polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) = polW M * (polW M)ᴴ := by
  have e : polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) =
      polW M * ((polW M)ᴴ * polW M) * (polW M)ᴴ := by simp only [Matrix.mul_assoc]
  rw [e, polW_star_polW]
  have h : polW M * projM M = polW M := by
    unfold polW; rw [Matrix.mul_assoc, pinv_proj]
  rw [h]

lemma one_sub_WWs_psd (M : Matrix ρ κ ℂ) : (1 - polW M * (polW M)ᴴ).PosSemidef := by
  apply CQAux39T.one_sub_proj_psd
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · exact polW_polW_star_idem M

lemma one_sub_WsW_psd (M : Matrix ρ κ ℂ) : (1 - (polW M)ᴴ * polW M).PosSemidef := by
  rw [polW_star_polW]
  exact CQAux39T.one_sub_proj_psd (projM_herm M) (projM_idem M)

end CQAux39R

namespace CQAux39V

open CQAux39T CQAux39U
open scoped MatrixOrder ComplexOrder

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section blockport

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

lemma re_trace_mul_nonneg'' {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨Cm, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h1 : (star Cm * Cm * B).trace = (Cm * B * Cmᴴ).trace := by
    rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hB.mul_mul_conjTranspose_same Cm).trace_nonneg
  rw [h1]
  exact (Complex.nonneg_iff.mp h2).1

lemma real_amgm (x A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → 2 * x ≤ t * A + C / t) : x ≤ Real.sqrt (A * C) := by
  by_contra hcon
  push_neg at hcon
  have hx : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) hcon
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · -- `A = 0`
    have := h (C / x + 1) (by positivity)
    rw [← hA0, mul_zero, zero_add] at this
    have h2 : C / (C / x + 1) < x := by
      rw [div_lt_iff₀ (by positivity)]
      have : C < x * (C / x + 1) := by
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hx), mul_one]; linarith
      linarith
    linarith
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have := h (x / A) (by positivity)
    rw [← hC0, zero_div, add_zero, div_mul_cancel₀ _ (ne_of_gt hApos)] at this
    linarith
  · set t := Real.sqrt C / Real.sqrt A with ht
    have htpos : 0 < t := by positivity
    have := h t htpos
    have e1 : t * A = Real.sqrt (A * C) := by
      rw [ht, Real.sqrt_mul hA]
      have hsA : Real.sqrt A ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt hA]
    have e2 : C / t = Real.sqrt (A * C) := by
      rw [ht, Real.sqrt_mul hA]
      have hsA : Real.sqrt A ≠ 0 := by positivity
      have hsC : Real.sqrt C ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt hC]
    rw [e1, e2] at this
    linarith

lemma block_ineq (A B C : Matrix ρ ρ ℂ) (hM : (Matrix.fromBlocks A B Bᴴ C).PosSemidef) :
    N B ≤ Real.sqrt (A.trace.re * C.trace.re) := by
  have hA : A.PosSemidef := by
    have := hM.submatrix (Sum.inl : ρ → ρ ⊕ ρ)
    have e : (Matrix.fromBlocks A B Bᴴ C).submatrix (Sum.inl : ρ → ρ ⊕ ρ) Sum.inl = A := by
      ext i j; rfl
    rwa [e] at this
  have hC : C.PosSemidef := by
    have := hM.submatrix (Sum.inr : ρ → ρ ⊕ ρ)
    have e : (Matrix.fromBlocks A B Bᴴ C).submatrix (Sum.inr : ρ → ρ ⊕ ρ) Sum.inr = C := by
      ext i j; rfl
    rwa [e] at this
  set W := polW B
  have hW1 : (1 - Wᴴ * W).PosSemidef := one_sub_WsW_psd B
  have hkey : ∀ t : ℝ, 0 < t → 2 * N B ≤ t * A.trace.re + C.trace.re / t := by
    intro t ht
    set u : ℂ := ((Real.sqrt t : ℝ) : ℂ) with hu
    set v : ℂ := (((Real.sqrt t)⁻¹ : ℝ) : ℂ) with hv
    set R : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) ℂ := Matrix.fromBlocks (u • 1) 0 ((-v) • Wᴴ) 0 with hR
    have hpsd := hM.conjTranspose_mul_mul_same R
    have hsu : star u = u := by rw [hu, Complex.star_def, Complex.conj_ofReal]
    have hsv : star v = v := by rw [hv, Complex.star_def, Complex.conj_ofReal]
    have huu : u * u = ((t : ℝ) : ℂ) := by
      rw [hu, ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
    have hvv : v * v = ((t⁻¹ : ℝ) : ℂ) := by
      rw [hv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ht.le]
    have huv : u * v = 1 := by
      rw [hu, hv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
    have hRh : Rᴴ = Matrix.fromBlocks (u • 1) ((-v) • W) 0 0 := by
      rw [hR, Matrix.fromBlocks_conjTranspose]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_conjTranspose, star_neg, hsu, hsv]
    have hexp : Rᴴ * Matrix.fromBlocks A B Bᴴ C * R = Matrix.fromBlocks
        (((t : ℝ) : ℂ) • A - B * Wᴴ - W * Bᴴ + ((t⁻¹ : ℝ) : ℂ) • (W * C * Wᴴ)) 0 0 0 := by
      rw [hRh, hR, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      congr 1
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add,
        smul_smul, Matrix.add_mul, Matrix.mul_assoc]
      rw [← huu, ← hvv]
      have e1 : (-v) * u = -1 := by rw [neg_mul, mul_comm, huv]
      have e2 : u * (-v) = -1 := by rw [mul_neg, huv]
      have e3 : (-v) * (-v) = v * v := by ring
      rw [e1, e2, e3]
      module
    have htr := hpsd.trace_nonneg
    have htrB : ∀ X : Matrix ρ ρ ℂ, (Matrix.fromBlocks X 0 0 0 : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) ℂ).trace =
        X.trace := by
      intro X
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Finset.sum_const_zero, add_zero]
    rw [hexp, htrB] at htr
    have hre := (Complex.nonneg_iff.mp htr).1
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at hre
    have h1 : (B * Wᴴ).trace.re = N B := by
      rw [Matrix.trace_mul_comm, traceNorm_eq_polW]
    have h2 : (W * Bᴴ).trace.re = N B := by
      rw [← h1, ← Matrix.conjTranspose_conjTranspose W, ← Matrix.conjTranspose_mul,
        Matrix.trace_conjTranspose, Matrix.conjTranspose_conjTranspose]
      simp
    have h3 : (W * C * Wᴴ).trace.re ≤ C.trace.re := by
      have e : C.trace - (W * C * Wᴴ).trace = (C * (1 - Wᴴ * W)).trace := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
        congr 1
        rw [Matrix.trace_mul_comm (W * C) Wᴴ, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      have hnn := re_trace_mul_nonneg'' hC hW1
      rw [← e, Complex.sub_re] at hnn
      linarith
    rw [h1, h2] at hre
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    have : t⁻¹ * (W * C * Wᴴ).trace.re ≤ t⁻¹ * C.trace.re :=
      mul_le_mul_of_nonneg_left h3 htinv.le
    rw [div_eq_inv_mul]
    linarith
  exact real_amgm (N B) A.trace.re C.trace.re ((Complex.nonneg_iff.mp hA.trace_nonneg).1)
    ((Complex.nonneg_iff.mp hC.trace_nonneg).1) hkey

end blockport

lemma block_ineq' {ρ : Type} [Fintype ρ] [DecidableEq ρ] (M : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) ℂ)
    (hM : M.PosSemidef) :
    N M.toBlocks₁₂ ≤ Real.sqrt (M.toBlocks₁₁.trace.re * M.toBlocks₂₂.trace.re) := by
  have h21 : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.conjTranspose_apply]
    rw [← Matrix.conjTranspose_apply M, hM.isHermitian.eq]
  have hM' := hM
  rw [← Matrix.fromBlocks_toBlocks M, h21] at hM'
  exact block_ineq _ _ _ hM'


section svdport

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma svd_decomp (X : Matrix κ κ ℂ) : ∃ (σ : κ → ℝ) (x v : κ → κ → ℂ), (∀ k, 0 ≤ σ k) ∧
    ∑ k, σ k = N X ∧ (∀ k, (star (x k) ⬝ᵥ x k).re ≤ 1) ∧ (∀ k, (star (v k) ⬝ᵥ v k).re ≤ 1) ∧
    X = ∑ k, ((σ k : ℝ) : ℂ) • Matrix.vecMulVec (x k) (star (v k)) := by
  have hP := absM_psd X
  set V : Matrix κ κ ℂ := (hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hP.isHermitian.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hspec : absM X = V * Matrix.diagonal (fun k => (hP.isHermitian.eigenvalues k : ℂ)) * Vᴴ := by
    have := hP.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set W := polW X
  have hW1 : (1 - Wᴴ * W).PosSemidef := one_sub_WsW_psd X
  refine ⟨hP.isHermitian.eigenvalues, fun k => W *ᵥ (fun i => V i k), fun k => fun i => V i k,
    hP.eigenvalues_nonneg, ?_, ?_, ?_, ?_⟩
  · have : N X = (absM X).trace.re := rfl
    rw [this, hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  · intro k
    have hv : (star (fun i => V i k) ⬝ᵥ (fun i => V i k)) = 1 := by
      have := congrFun (congrFun hVV k) k
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using this
    have h := hW1.dotProduct_mulVec_nonneg (fun i => V i k)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv] at h
    have e : star (W *ᵥ fun i => V i k) ⬝ᵥ (W *ᵥ fun i => V i k) =
        star (fun i => V i k) ⬝ᵥ ((Wᴴ * W) *ᵥ fun i => V i k) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [e]
    have := (Complex.nonneg_iff.mp h).1
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  · intro k
    have := congrFun (congrFun hVV k) k
    have hv : (star (fun i => V i k) ⬝ᵥ (fun i => V i k)) = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using this
    rw [hv, Complex.one_re]
  · conv_lhs => rw [← polW_abs X, hspec]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, Pi.star_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

end svdport


section saturation

lemma tn_rank1 {κ : Type} [Fintype κ] [DecidableEq κ] (u u' : κ → ℂ) :
    N (Matrix.vecMulVec u (star u')) ≤
      Real.sqrt ((star u ⬝ᵥ u).re) * Real.sqrt ((star u' ⬝ᵥ u').re) := by
  set z : κ ⊕ κ → ℂ := Sum.elim u u'
  have hM := Matrix.posSemidef_vecMulVec_self_star z
  have h := block_ineq' _ hM
  have e12 : (Matrix.vecMulVec z (star z)).toBlocks₁₂ = Matrix.vecMulVec u (star u') := by
    ext i j; rfl
  have e11 : (Matrix.vecMulVec z (star z)).toBlocks₁₁ = Matrix.vecMulVec u (star u) := by
    ext i j; rfl
  have e22 : (Matrix.vecMulVec z (star z)).toBlocks₂₂ = Matrix.vecMulVec u' (star u') := by
    ext i j; rfl
  rw [e12, e11, e22, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm u,
    dotProduct_comm u'] at h
  have h0 : 0 ≤ (star u ⬝ᵥ u).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]; simp [Complex.normSq_nonneg]
  rwa [Real.sqrt_mul h0] at h

lemma tn_contr2 {k m : Type} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    (P Q : Matrix k m ℂ) (hP : (1 - Pᴴ * P).PosSemidef) (hQ : (1 - Q * Qᴴ).PosSemidef)
    (M : Matrix m m ℂ) : N (P * M * Qᴴ) ≤ N M := by
  set Z := P * M * Qᴴ with hZ
  set W := polW Z with hWdef
  have hW := one_sub_WWs_psd Z
  rw [← hWdef] at hW
  set X := Pᴴ * W * Q with hX
  have htr : (Wᴴ * Z).trace = (Xᴴ * M).trace := by
    rw [hZ, hX, show Wᴴ * (P * M * Qᴴ) = (Wᴴ * P * M) * Qᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hpsd : (1 - X * Xᴴ).PosSemidef := by
    have e : 1 - X * Xᴴ = (1 - Pᴴ * P) + Pᴴ * (1 - W * Wᴴ) * P +
        (Pᴴ * W) * (1 - Q * Qᴴ) * (Pᴴ * W)ᴴ := by
      rw [hX]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hP.add (hW.conjTranspose_mul_mul_same P)).add (hQ.mul_mul_conjTranspose_same (Pᴴ * W))
  rw [traceNorm_eq_polW, ← hWdef, htr]
  exact (Complex.re_le_norm _).trans (hold_contr X M hpsd)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [Fintype R] [DecidableEq R]

/-- The reference-side map `B ⊗ 1`. -/
def refK (B : Matrix R ι ℂ) : Matrix (R × ι) (ι × ι) ℂ :=
  Matrix.kroneckerMap (fun x1 x2 => x1 * x2) B (1 : Matrix ι ι ℂ)

lemma star_ite01 (p : Prop) [Decidable p] : star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

lemma refK_entry (B B' : Matrix R ι ℂ) (Z : Matrix (ι × ι) (ι × ι) ℂ) (r r' : R) (x y : ι) :
    (refK B * Z * (refK B')ᴴ) (r, x) (r', y) =
      ∑ a1 : ι, ∑ a2 : ι, B r a1 * star (B' r' a2) * Z (a1, x) (a2, y) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, refK, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, star_mul', star_ite01]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  ring

lemma stab_ref_conj (φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (B B' : Matrix R ι ℂ)
    (Z : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (φ : Map ι ι) (refK B * Z * (refK B')ᴴ) = refK B * stab (φ : Map ι ι) Z * (refK B')ᴴ := by
  have hblk : ∀ r r' : R, (fun x y => (refK B * Z * (refK B')ᴴ) (r, x) (r', y)) =
      ∑ a1 : ι, ∑ a2 : ι, (B r a1 * star (B' r' a2)) •
        (Matrix.of fun x y => Z (a1, x) (a2, y) : Matrix ι ι ℂ) := by
    intro r r'
    funext x y
    rw [refK_entry]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  ext ⟨r, b⟩ ⟨r', b'⟩
  rw [refK_entry]
  unfold RandomDimReduction.Channel.stabilize
  rw [hblk r r']
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

lemma vecMulVec_mulVec2 {k m : Type} [Fintype k] [Fintype m] (M M' : Matrix k m ℂ) (a b : m → ℂ) :
    Matrix.vecMulVec (M *ᵥ a) (star (M' *ᵥ b)) = M * Matrix.vecMulVec a (star b) * M'ᴴ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
    star_mul', Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  ring

lemma schmidt (x : R × ι → ℂ) :
    ∃ (B : Matrix R ι ℂ) (ω : ι × ι → ℂ), x = refK B *ᵥ ω ∧
      (star ω ⬝ᵥ ω).re = (star x ⬝ᵥ x).re ∧ (1 - (refK B)ᴴ * refK B).PosSemidef ∧
      (1 - refK B * (refK B)ᴴ).PosSemidef := by
  set X : Matrix R ι ℂ := Matrix.of fun r a => x (r, a)
  set B := CQAux39R.polW X
  set T := CQAux39R.absM X
  refine ⟨B, fun p => T p.1 p.2, ?_, ?_, ?_, ?_⟩
  · funext ⟨r, a⟩
    have h := congrFun (congrFun (CQAux39R.polW_abs X) r) a
    simp only [Matrix.mul_apply] at h
    simp only [refK, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h]
    rfl
  · have hT : Tᴴ * T = Xᴴ * X := by rw [CQAux39R.absM_herm, CQAux39R.absM_sq]
    have h1 : star (fun p : ι × ι => T p.1 p.2) ⬝ᵥ (fun p : ι × ι => T p.1 p.2) = (Tᴴ * T).trace := by
      simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
    have h2 : star x ⬝ᵥ x = (Xᴴ * X).trace := by
      simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.conjTranspose_apply, X, Matrix.of_apply]
      rw [Finset.sum_comm]
    rw [h1, h2, hT]
  · have e : (1 : Matrix (ι × ι) (ι × ι) ℂ) - (refK B)ᴴ * refK B =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 - Bᴴ * B) (1 : Matrix ι ι ℂ) := by
      simp only [refK, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]
    rw [e]
    exact (CQAux39R.one_sub_WsW_psd X).kronecker Matrix.PosSemidef.one
  · have e : (1 : Matrix (R × ι) (R × ι) ℂ) - refK B * (refK B)ᴴ =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 - B * Bᴴ) (1 : Matrix ι ι ℂ) := by
      simp only [refK, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]
    rw [e]
    exact (CQAux39R.one_sub_WWs_psd X).kronecker Matrix.PosSemidef.one

lemma stab_lin {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (φ : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) {β : Type} (t : Finset β) (c : β → ℂ)
    (Y : β → Matrix (R × a) (R × a) ℂ) :
    stab (φ : Map a b) (∑ k ∈ t, c k • Y k) = ∑ k ∈ t, c k • stab (φ : Map a b) (Y k) := by
  ext i j
  unfold RandomDimReduction.Channel.stabilize
  have : (fun x y => (∑ k ∈ t, c k • Y k) (i.1, x) (j.1, y)) =
      ∑ k ∈ t, c k • (Matrix.of fun x y => Y k (i.1, x) (j.1, y) : Matrix a a ℂ) := by
    funext x y
    simp [Matrix.sum_apply]
  rw [this]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  rfl

lemma bndH_saturate (φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : BndH (R := ι) (φ : Map ι ι) K) : BndH (R := R) (φ : Map ι ι) K := by
  intro Y
  obtain ⟨σ, x, v, hσ, hsum, hx, hv, hY⟩ := svd_decomp Y
  have hrank : ∀ k, N (stab (φ : Map ι ι) (Matrix.vecMulVec (x k) (star (v k)))) ≤ K := by
    intro k
    obtain ⟨Bx, ωx, hxe, hωx, hPx, hPx'⟩ := schmidt (x k)
    obtain ⟨Bv, ωv, hve, hωv, hPv, hPv'⟩ := schmidt (v k)
    rw [hxe, hve, vecMulVec_mulVec2, stab_ref_conj]
    refine (tn_contr2 _ _ hPx hPv' _).trans ?_
    refine (h _).trans ?_
    have h1 := tn_rank1 ωx ωv
    rw [hωx, hωv] at h1
    have hx1 : Real.sqrt ((star (x k) ⬝ᵥ x k).re) ≤ 1 := Real.sqrt_le_one.mpr (hx k)
    have hv1 : Real.sqrt ((star (v k) ⬝ᵥ v k).re) ≤ 1 := Real.sqrt_le_one.mpr (hv k)
    have h2 : Real.sqrt ((star (x k) ⬝ᵥ x k).re) * Real.sqrt ((star (v k) ⬝ᵥ v k).re) ≤ 1 :=
      mul_le_one₀ hx1 (Real.sqrt_nonneg _) hv1
    calc K * N (Matrix.vecMulVec ωx (star ωv)) ≤ K * 1 :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hK
      _ = K := mul_one K
  conv_lhs => rw [hY]
  rw [stab_lin]
  calc N (∑ k, ((σ k : ℝ) : ℂ) • stab (φ : Map ι ι) (Matrix.vecMulVec (x k) (star (v k))))
      ≤ ∑ k, N (((σ k : ℝ) : ℂ) • stab (φ : Map ι ι) (Matrix.vecMulVec (x k) (star (v k)))) :=
        tn_sum _ _
    _ = ∑ k, σ k * N (stab (φ : Map ι ι) (Matrix.vecMulVec (x k) (star (v k)))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [tn_smul, Complex.norm_real, Real.norm_of_nonneg (hσ k)]
    _ ≤ ∑ k, σ k * K := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrank k) (hσ k)
    _ = K * N Y := by rw [← Finset.sum_mul, hsum, mul_comm]

end saturation


section localext

variable {n : ℕ}

lemma tn_submatrix_equiv {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) : N (M.submatrix e e) = N M := by
  set P : Matrix α β ℂ := Matrix.of fun a b => if e a = b then 1 else 0 with hP
  have hPP : Pᴴ * P = 1 := by
    ext b b'
    simp only [hP, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm b)]
    · simp only [Equiv.apply_symm_apply, if_true, star_one, one_mul]
    · intro a _ ha
      have : e a ≠ b := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPP' : P * Pᴴ = 1 := by
    ext a a'
    simp only [hP, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e a)]
    · simp only [if_true, one_mul]
      by_cases h : a = a'
      · subst h; simp
      · have : e a' ≠ e a := fun h' => h (e.injective h').symm
        simp [this, h]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub : M.submatrix e e = P * M * Pᴴ := by
    ext a a'
    simp only [hP, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      star_ite01, mul_ite, mul_one, mul_zero]
  have hinv : M = Pᴴ * (M.submatrix e e) * Pᴴᴴ := by
    rw [hsub, Matrix.conjTranspose_conjTranspose]
    rw [show Pᴴ * (P * M * Pᴴ) * P = (Pᴴ * P) * M * (Pᴴ * P) by simp only [Matrix.mul_assoc],
      hPP, Matrix.one_mul, Matrix.mul_one]
  have h1 : (1 - Pᴴ * P).PosSemidef := by rw [hPP, sub_self]; exact Matrix.PosSemidef.zero
  have h2 : (1 - P * Pᴴ).PosSemidef := by rw [hPP', sub_self]; exact Matrix.PosSemidef.zero
  have h3 : (1 - Pᴴᴴ * Pᴴ).PosSemidef := by
    rw [Matrix.conjTranspose_conjTranspose, hPP', sub_self]; exact Matrix.PosSemidef.zero
  have h4 : (1 - Pᴴ * Pᴴᴴ).PosSemidef := by
    rw [Matrix.conjTranspose_conjTranspose, hPP, sub_self]; exact Matrix.PosSemidef.zero
  apply le_antisymm
  · rw [hsub]; exact tn_contr2 P P h1 h2 M
  · conv_lhs => rw [hinv]
    exact tn_contr2 Pᴴ Pᴴ h3 h4 _

/-- `Qb n ≃ (S^c bits) × (S bits)`. -/
def splitE (S : Finset (Fin n)) : Qb n ≃ (↥Sᶜ → Fin 2) × (↥S → Fin 2) where
  toFun x := (restr Sᶜ x, restr S x)
  invFun p := fun i => if h : i ∈ S then p.2 ⟨i, h⟩ else p.1 ⟨i, Finset.mem_compl.mpr h⟩
  left_inv x := by
    funext i
    simp only [restr]
    split_ifs <;> rfl
  right_inv p := by
    obtain ⟨c, a⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext ⟨i, hi⟩
      have : i ∉ S := Finset.mem_compl.mp hi
      simp [restr, this]
    · funext ⟨i, hi⟩
      simp [restr, hi]

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The reindexing `R × Qb n ≃ (R × S^c bits) × S bits`. -/
def fE (S : Finset (Fin n)) : R × Qb n ≃ (R × (↥Sᶜ → Fin 2)) × (↥S → Fin 2) :=
  ((Equiv.refl R).prodCongr (splitE S)).trans (Equiv.prodAssoc _ _ _).symm

lemma stab_localExtend (S : Finset (Fin n)) (ψ : Map (↥S → Fin 2) (↥S → Fin 2))
    (Y : Matrix (R × Qb n) (R × Qb n) ℂ) :
    stab (localExtend S ψ) Y =
      (stab ψ (Y.submatrix (fE S).symm (fE S).symm)).submatrix (fE S) (fE S) := by
  ext ⟨r, x⟩ ⟨r', y⟩
  unfold RandomDimReduction.Channel.stabilize localExtend
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have hm : ∀ (a : ↥S → Fin 2) (z : Qb n), (splitE S).symm (restr Sᶜ z, a) = merge S a z := by
    intro a z
    funext i
    simp only [splitE, Equiv.coe_fn_symm_mk, merge, restr]
  congr 1

lemma bndH_localExtend (S : Finset (Fin n)) (ψ : Map (↥S → Fin 2) (↥S → Fin 2)) (K : ℝ)
    (h : BndH (R := R × (↥Sᶜ → Fin 2)) ψ K) : BndH (R := R) (localExtend S ψ) K := by
  intro Y
  rw [stab_localExtend, tn_submatrix_equiv]
  refine (h _).trans ?_
  rw [show Y.submatrix (fE S).symm (fE S).symm = Y.submatrix (fE S).symm (fE S).symm from rfl,
    tn_submatrix_equiv]

lemma localExtend_id (S : Finset (Fin n)) : localExtend S (id : Map (↥S → Fin 2) (↥S → Fin 2)) = id := by
  funext Y
  ext x y
  simp only [localExtend, id, Matrix.of_apply]
  congr 1 <;> funext i <;> simp [merge, restr]

lemma localExtend_sub (S : Finset (Fin n)) (ψ ψ' : Map (↥S → Fin 2) (↥S → Fin 2)) :
    localExtend S (ψ - ψ') = localExtend S ψ - localExtend S ψ' := by
  funext Y
  ext x y
  simp [localExtend]

end localext

end CQAux39V

namespace CQAux39L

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


theorem lemma16_gen {n d : ℕ} (C : StabilizerCode n) (hC : C.IsValid)
    (hd : C.DistanceAtLeast d) (Cs : C.Syn → PauliWord n)
    (hCs : C.IsMWCorrection Cs) (SB : Finset (Fin n)) (G : Map (Qb n) (Qb n))
    (hG : CQAux39.GoodMap SB G) (s : C.Syn) :
    (AllComponentsSmall C.checkGraph (SB ∪ pauliSupp (Cs s)) d →
        ∃ μ : ℂ, ∀ X, (C.mwBlock Cs s ∘ G ∘ C.encode) X = μ • X) ∧
      (C.mwBlock Cs s ∘ G ∘ C.encode ≠ 0 →
        ∀ K, IsComponentOf C.checkGraph (SB ∪ pauliSupp (Cs s)) K →
          K.card ≤ 2 * (K ∩ SB).card) := by
  classical
  obtain ⟨hcomm, hVV, hVV'⟩ := hC
  obtain ⟨L, hL, hΦL⟩ := hG
  set R := SB ∪ pauliSupp (Cs s) with hR
  have hSR : SB ⊆ R := Finset.subset_union_left
  have hCsR : pauliOp (Cs s) ∈ Submodule.span ℂ (pauliSet R) :=
    Submodule.subset_span ⟨Cs s, Finset.subset_union_right, rfl⟩
  have hPV : C.codeProj * C.V = C.V := by
    rw [← hVV', Matrix.mul_assoc, hVV, Matrix.mul_one]
  have hVP : C.Vᴴ * C.codeProj = C.Vᴴ := by
    rw [← hVV', ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hexpr : ∀ X, (C.mwBlock Cs s ∘ G ∘ C.encode) X =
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
    push Not at hlt
    apply hne
    -- `Π_s O P_C = 0` for every `O` in the span of the Pauli words on `S_B`
    have hzero : ∀ O ∈ Submodule.span ℂ (pauliSet (SB)),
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

end CQAux39L

namespace CQAux39L

open CQAux39

section localgood

variable {n : ℕ}

/-- The extension `K ⊗ 1` of an operator on the qubits of `S`. -/
noncomputable def extOp (S : Finset (Fin n)) (K : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => if (∀ i, i ∉ S → x i = y i) then K (restr S x) (restr S y) else 0

lemma extOp_supported (S : Finset (Fin n)) (K : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    SupportedOn (extOp S K) S := ⟨K, fun x y => rfl⟩

lemma sum_merge (S : Finset (Fin n)) (x : Qb n) (g : (↥S → Fin 2) → Qb n → ℂ) :
    ∑ x' : Qb n, (if (∀ i, i ∉ S → x i = x' i) then g (restr S x') x' else 0) =
      ∑ a : ↥S → Fin 2, g a (merge S a x) := by
  classical
  rw [← Equiv.sum_comp (CQAux39V.splitE S).symm, Fintype.sum_prod_type,
    Finset.sum_eq_single (restr Sᶜ x)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : (CQAux39V.splitE S).symm (restr Sᶜ x, a) = merge S a x := by
      funext i
      simp only [CQAux39V.splitE, Equiv.coe_fn_symm_mk, merge, restr]
    rw [e1, if_pos]
    · congr 1
      funext ⟨i, hi⟩
      simp [merge, restr, hi]
    · intro i hi
      simp [merge, hi]
  · intro c _ hc
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro h
    apply hc
    funext ⟨i, hi⟩
    have hiS : i ∉ S := Finset.mem_compl.mp hi
    have := h i hiS
    simp only [CQAux39V.splitE, Equiv.coe_fn_symm_mk, hiS, dif_neg, not_false_eq_true] at this
    simp only [restr]
    exact this.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma localExtend_kraus (S : Finset (Fin n)) {m : ℕ}
    (K : Fin m → Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) (Y : QOp n) :
    localExtend S (fun X => ∑ i, K i * X * (K i)ᴴ) Y =
      ∑ i, extOp S (K i) * Y * (extOp S (K i))ᴴ := by
  ext x y
  simp only [localExtend, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, extOp]
  -- right side: sum over `y'` then `x'`
  have hR : ∀ y' : Qb n, (∑ x' : Qb n, (if (∀ j, j ∉ S → x j = x' j) then
      K i (restr S x) (restr S x') else 0) * Y x' y') =
      ∑ a : ↥S → Fin 2, K i (restr S x) a * Y (merge S a x) y' := by
    intro y'
    have := sum_merge S x (fun a x' => K i (restr S x) a * Y x' y')
    rw [← this]
    refine Finset.sum_congr rfl fun x' _ => ?_
    split_ifs <;> simp
  simp only [hR]
  have := sum_merge S y (fun b y' => (∑ a : ↥S → Fin 2, K i (restr S x) a * Y (merge S a x) y') *
    star (K i (restr S y) b))
  rw [show (∑ y' : Qb n, (∑ a : ↥S → Fin 2, K i (restr S x) a * Y (merge S a x) y') *
      star (if (∀ j, j ∉ S → y j = y' j) then K i (restr S y) (restr S y') else 0)) =
      ∑ y' : Qb n, (if (∀ j, j ∉ S → y j = y' j) then
        (∑ a : ↥S → Fin 2, K i (restr S x) a * Y (merge S a x) y') *
          star (K i (restr S y) (restr S y')) else 0) by
    refine Finset.sum_congr rfl fun y' _ => ?_
    split_ifs <;> simp]
  rw [this]

lemma goodMap_zero' (S : Finset (Fin n)) : GoodMap S (0 : Map (Qb n) (Qb n)) :=
  ⟨[], by simp, fun Y => by simp⟩

lemma goodMap_add' {S : Finset (Fin n)} {Φ1 Φ2 : Map (Qb n) (Qb n)} (h1 : GoodMap S Φ1)
    (h2 : GoodMap S Φ2) : GoodMap S (Φ1 + Φ2) := by
  obtain ⟨L1, hL1, e1⟩ := h1
  obtain ⟨L2, hL2, e2⟩ := h2
  refine ⟨L1 ++ L2, fun p hp => ?_, fun Y => ?_⟩
  · rcases List.mem_append.mp hp with h | h
    · exact hL1 p h
    · exact hL2 p h
  · rw [Pi.add_apply, e1, e2, List.map_append, List.sum_append]

lemma goodMap_neg' {S : Finset (Fin n)} {Φ : Map (Qb n) (Qb n)} (h : GoodMap S Φ) :
    GoodMap S (-Φ) := by
  obtain ⟨L, hL, e⟩ := h
  refine ⟨L.map (fun p => (-p.1, p.2)), fun p hp => ?_, fun Y => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hL q hq
  · rw [Pi.neg_apply, e, List.map_map]
    have hneg : ∀ L' : List (ℂ × QOp n),
        (L'.map ((fun p => p.1 • (p.2 * Y * p.2ᴴ)) ∘ fun p => (-p.1, p.2))).sum =
          -(L'.map fun p => p.1 • (p.2 * Y * p.2ᴴ)).sum := by
      intro L'
      induction L' with
      | nil => simp
      | cons q L' ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_add]
        simp [neg_smul]
    exact (hneg L).symm

lemma goodMap_Adcomp {S : Finset (Fin n)} {u : QOp n} (hu : u ∈ Submodule.span ℂ (pauliSet S))
    {Φ : Map (Qb n) (Qb n)} (h : GoodMap S Φ) : GoodMap S (Ad u ∘ Φ) := by
  obtain ⟨L, hL, e⟩ := h
  refine ⟨L.map (fun p => (p.1, u * p.2)), fun p hp => ?_, fun Y => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact mul_mem_pauliSpan hu (hL q hq)
  · simp only [Function.comp_apply, Ad, e, conj_list_sum, List.map_map]
    rfl

lemma goodMap_finsum {S : Finset (Fin n)} {ι : Type} (t : Finset ι) (f : ι → Map (Qb n) (Qb n))
    (h : ∀ i ∈ t, GoodMap S (f i)) : GoodMap S (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using goodMap_zero' S
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact goodMap_add' (h x (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end localgood

end CQAux39L

namespace CQAux39L

open CQAux39 CQAux39T CQAux39U CQAux39V

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section noise

variable {n D r : ℕ} (Φ : LocalNoise n D r)

/-- A circuit carrying the supports of `Φ` (generators `0`). -/
noncomputable def dummyC : Circuit n D r where
  size := Φ.size
  supp := Φ.supp
  gen := fun _ => 0
  supp_nonempty := Φ.supp_nonempty
  supp_card := Φ.supp_card
  supp_disjoint := Φ.supp_disjoint
  gen_hermitian := fun _ => Matrix.isHermitian_zero
  gen_norm := fun _ => by simp [opNorm]
  gen_supported := fun _ => ⟨0, fun x y => by simp⟩

/-- `F_α = Φ_α − id`. -/
noncomputable def Fl (α : Loc Φ.size) : Map (Qb n) (Qb n) :=
  localExtend (Φ.supp α) (Φ.chan α) - id

/-- `F_B`, composed in circuit order. -/
noncomputable def FBl (B : Finset (Loc Φ.size)) : Map (Qb n) (Qb n) :=
  ((locList Φ.size).filter (fun α => decide (α ∈ B))).foldl (fun acc α => Fl Φ α ∘ acc) id

lemma chanExt_kraus (α : Loc Φ.size) : ∃ (m : ℕ) (K : Fin m → QOp n),
    (∀ i, K i ∈ Submodule.span ℂ (pauliSet (Φ.supp α))) ∧
    (∀ Y, localExtend (Φ.supp α) (Φ.chan α) Y = ∑ i, K i * Y * (K i)ᴴ) := by
  obtain ⟨m, Kc, _, hchan⟩ := Φ.chan_cptp α
  refine ⟨m, fun i => extOp (Φ.supp α) (Kc i), fun i => supported_mem_span (extOp_supported _ _),
    fun Y => ?_⟩
  have : Φ.chan α = fun X => ∑ i, Kc i * X * (Kc i)ᴴ := funext hchan
  rw [this, localExtend_kraus]

lemma Fl_comp_sum {β : Type} (α : Loc Φ.size) (t : Finset β) (G : β → Map (Qb n) (Qb n)) :
    Fl Φ α ∘ (∑ b ∈ t, G b) = ∑ b ∈ t, Fl Φ α ∘ G b := by
  obtain ⟨m, K, _, hK⟩ := chanExt_kraus Φ α
  funext X
  simp only [Function.comp_apply, Finset.sum_apply, Fl, Pi.sub_apply, id, hK, Matrix.mul_sum,
    Matrix.sum_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

lemma goodMap_Fl_comp (α : Loc Φ.size) (S : Finset (Fin n)) (hS : Φ.supp α ⊆ S)
    (acc : Map (Qb n) (Qb n)) (h : GoodMap S acc) : GoodMap S (Fl Φ α ∘ acc) := by
  obtain ⟨m, K, hKs, hK⟩ := chanExt_kraus Φ α
  have e : Fl Φ α ∘ acc = (∑ i, Ad (K i) ∘ acc) + (-acc) := by
    funext Y
    simp only [Function.comp_apply, Fl, Pi.sub_apply, id, hK, Pi.add_apply, Finset.sum_apply,
      Pi.neg_apply, Ad]
    abel
  rw [e]
  exact goodMap_add' (goodMap_finsum _ _ fun i _ => goodMap_Adcomp (pauliSet_mono hS (hKs i)) h)
    (goodMap_neg' h)

lemma goodMap_FBl (B : Finset (Loc Φ.size)) : GoodMap ((dummyC Φ).suppSet B) (FBl Φ B) := by
  unfold FBl
  have key : ∀ (L : List (Loc Φ.size)) (acc : Map (Qb n) (Qb n)),
      (∀ α ∈ L, Φ.supp α ⊆ (dummyC Φ).suppSet B) → GoodMap ((dummyC Φ).suppSet B) acc →
        GoodMap ((dummyC Φ).suppSet B) (L.foldl (fun acc α => Fl Φ α ∘ acc) acc) := by
    intro L
    induction L with
    | nil => intro acc _ h; exact h
    | cons α L ih =>
      intro acc hL h
      rw [List.foldl_cons]
      exact ih _ (fun β hβ => hL β (List.mem_cons_of_mem _ hβ))
        (goodMap_Fl_comp Φ α _ (hL α List.mem_cons_self) acc h)
  refine key _ _ ?_ (goodMap_id _)
  intro α hα x hx
  rw [List.mem_filter] at hα
  have hαB : α ∈ B := by simpa using hα.2
  exact Finset.mem_biUnion.mpr ⟨α, hαB, hx⟩

variable {R : Type} [Fintype R] [DecidableEq R]

lemma bndH_chanExt (α : Loc Φ.size) :
    BndH (R := R) (localExtend (Φ.supp α) (Φ.chan α)) 1 :=
  bndH_localExtend _ _ 1 (bndH_cptp _ (Φ.chan_cptp α))

lemma bndH_Fl (p : ℝ) (hp0 : 0 ≤ p) (hp : Φ.StrengthLE p) (α : Loc Φ.size) :
    BndH (R := R) (Fl Φ α) (2 * p) := by
  unfold Fl
  rw [← localExtend_id, ← localExtend_sub]
  apply bndH_localExtend
  obtain ⟨m, Kc, hKc, hchan⟩ := Φ.chan_cptp α
  set φL : Matrix (↥(Φ.supp α) → Fin 2) (↥(Φ.supp α) → Fin 2) ℂ →ₗ[ℂ]
      Matrix (↥(Φ.supp α) → Fin 2) (↥(Φ.supp α) → Fin 2) ℂ :=
    { toFun := Φ.chan α - id
      map_add' := fun X Y => by
        simp only [Pi.sub_apply, id, hchan, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        abel
      map_smul' := fun z X => by
        simp only [Pi.sub_apply, id, hchan, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
          Finset.smul_sum, smul_sub] } with hφL
  have hcoe : (φL : Map _ _) = Φ.chan α - id := rfl
  rw [← hcoe]
  apply bndH_saturate φL (2 * p) (by linarith)
  have h1 := bnd_of_dnorm (Φ := (φL : Map _ _)) (fun z X => φL.map_smul z X) (by linarith) (hp α)
  exact h1

end noise

end CQAux39L

namespace CQAux39G

open CQAux39T CQAux39U CQAux39V
open scoped MatrixOrder ComplexOrder

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

section fjtg

variable {n D r : ℕ} (c : Circuit n D r) (F E : Loc c.size → Map (Qb n) (Qb n))
  (hFsum : ∀ (α : Loc c.size) (t : Finset (Finset (Loc c.size)))
    (Ψ : Finset (Loc c.size) → Map (Qb n) (Qb n)), F α ∘ (∑ b ∈ t, Ψ b) = ∑ b ∈ t, F α ∘ Ψ b)
  (hE : ∀ α, (id : Map (Qb n) (Qb n)) + F α = E α)

/-- The factor at a location: `F_α` on `T`, `Ad u_α` on `O`, `id` elsewhere. -/
noncomputable def Gfacg (T O : Finset (Loc c.size)) (α : Loc c.size) : Map (Qb n) (Qb n) :=
  if α ∈ T then F α else if α ∈ O then E α else id

include hFsum hE in
lemma expandTg (T : Finset (Loc c.size)) : ∀ (L : List (Loc c.size)), L.Nodup →
    ∀ O : Finset (Loc c.size), Disjoint T O → (∀ α ∈ O, α ∈ L) →
    ∑ B ∈ O.powerset, (L.filter (fun α => decide (α ∈ T ∪ B))).foldl
      (fun acc α => F α ∘ acc) id = foldF c (Gfacg c F E T O) L := by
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
    have hfoldl : ∀ X : List (Loc c.size), (X ++ [α]).foldl (fun acc α => F α ∘ acc) id =
        F α ∘ X.foldl (fun acc α => F α ∘ acc) id := by
      intro X; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldF_concat]
    by_cases hαT : α ∈ T
    · have hαO : α ∉ O := Finset.disjoint_left.mp hTO hαT
      have hOL : ∀ β ∈ O, β ∈ L := by
        intro β hβ
        rcases List.mem_append.mp (hO β hβ) with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h ▸ hβ) hαO
      have hG : Gfacg c F E T O α = F α := by simp [Gfacg, hαT]
      rw [hG, ← ih hndL O hTO hOL, hFsum α]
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
        have hGL : foldF c (Gfacg c F E T O) L = foldF c (Gfacg c F E T O') L := by
          unfold foldF
          apply List.foldl_ext
          intro acc β hβ
          have hβα : β ≠ α := fun h => hαL (h ▸ hβ)
          have : (β ∈ O) ↔ (β ∈ O') := by
            rw [hO', Finset.mem_erase]; exact ⟨fun h => ⟨hβα, h⟩, fun h => h.2⟩
          simp only [Gfacg, this]
        have hG : Gfacg c F E T O α = E α := by simp [Gfacg, hαT, hαO]
        rw [hG, hGL, ← ih hndL O' hTO' hO'L, ← hE α, hOins, Finset.powerset_insert,
          Finset.sum_union, Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          have hdist : ((id : Map (Qb n) (Qb n)) + F α) ∘
              (∑ B ∈ O'.powerset, (L.filter (fun β => decide (β ∈ T ∪ B))).foldl
                (fun acc α => F α ∘ acc) id) =
              ∑ B ∈ O'.powerset, ((L.filter (fun β => decide (β ∈ T ∪ B))).foldl
                (fun acc α => F α ∘ acc) id + F α ∘
                (L.filter (fun β => decide (β ∈ T ∪ B))).foldl (fun acc α => F α ∘ acc) id) := by
            rw [Finset.sum_add_distrib, ← hFsum α]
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
        have hG : Gfacg c F E T O α = id := by simp [Gfacg, hαT, hαO]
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

end fjtg

section fjtbndg

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n D r : ℕ} (c : Circuit n D r) (F E : Loc c.size → Map (Qb n) (Qb n))

lemma bndH_foldFg (a : ℝ) (ha0 : 0 ≤ a) (hFb : ∀ α, BndH (R := R) (F α) a)
    (hEb : ∀ α, BndH (R := R) (E α) 1) (T O : Finset (Loc c.size)) :
    ∀ L : List (Loc c.size), BndH (R := R) (foldF c (Gfacg c F E T O) L)
      (a ^ (L.filter (fun α => decide (α ∈ T))).length) := by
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
      have hG : Gfacg c F E T O α = F α := by simp [Gfacg, hαT]
      rw [hG]
      exact bndH_comp (hFb α) ih ha0
    · have : [α].filter (fun β => decide (β ∈ T)) = [] := by simp [hαT]
      rw [this, List.append_nil]
      have h1 : BndH (R := R) (Gfacg c F E T O α) 1 := by
        unfold Gfacg
        rw [if_neg hαT]
        split_ifs
        · exact hEb α
        · exact bndH_id
      have := bndH_comp h1 ih zero_le_one
      rwa [one_mul] at this

/-- `F_B` for a general family `F`. -/
def FBg (B : Finset (Loc c.size)) : Map (Qb n) (Qb n) :=
  ((locList c.size).filter (fun α => decide (α ∈ B))).foldl (fun acc α => F α ∘ acc) id

lemma bndH_FJTg
    (hFsum : ∀ (α : Loc c.size) (t : Finset (Finset (Loc c.size)))
      (Ψ : Finset (Loc c.size) → Map (Qb n) (Qb n)), F α ∘ (∑ b ∈ t, Ψ b) = ∑ b ∈ t, F α ∘ Ψ b)
    (hE : ∀ α, (id : Map (Qb n) (Qb n)) + F α = E α)
    (a : ℝ) (ha0 : 0 ≤ a) (hFb : ∀ α, BndH (R := R) (F α) a)
    (hEb : ∀ α, BndH (R := R) (E α) 1) (T O : Finset (Loc c.size)) (hTO : Disjoint T O) :
    BndH (R := R) (∑ B ∈ O.powerset, FBg c F (T ∪ B)) (a ^ T.card) := by
  have e : ∑ B ∈ O.powerset, FBg c F (T ∪ B) = foldF c (Gfacg c F E T O) (locList c.size) :=
    expandTg c F E hFsum hE T (locList c.size) (CQAux39U.locList_nodup c) O hTO
      (fun α _ => CQAux39U.mem_locList c α)
  rw [e]
  have := bndH_foldFg (R := R) c F E a ha0 hFb hEb T O (locList c.size)
  rwa [CQAux39U.filter_length c T _ (fun α => by simp)] at this

end fjtbndg

section reindexg

variable {n D r d : ℕ} (C : StabilizerCode n) (c : Circuit n D r) (Cs : C.Syn → PauliWord n)
  (G : Finset (Loc c.size) → Map (Qb n) (Qb n)) (J : Finset (Finset (Fin n)))

open Classical in
/-- `W_J` for a general family `F_B = G B`. -/
noncomputable def WJg (d : ℕ) (J : Finset (Finset (Fin n))) : Map (Lq C.k) (Lq C.k) :=
  ∑ B : Finset (Loc c.size), ∑ s ∈ Finset.univ.filter
    (fun s => C.LargeComponentsContain c Cs d J B s), C.mwBlock Cs s ∘ G B ∘ C.encode

lemma term_eq_g (T : Finset (Loc c.size)) :
    ∑ s ∈ SigJ C c Cs J T, ∑ B ∈ (Oset C c J).powerset, C.mwBlock Cs s ∘ G (T ∪ B) ∘ C.encode =
      (∑ s ∈ SigJ C c Cs J T, C.mwBlock Cs s) ∘ (∑ B ∈ (Oset C c J).powerset, G (T ∪ B)) ∘
        C.encode := by
  funext X
  simp only [Finset.sum_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mwBlock_sum]

lemma WJ_eq_g (hJc : C.IsCompatible d J) :
    WJg C c Cs G d J = ∑ T ∈ (touch c (Jset J) \ touch c (bdry C J)).powerset,
      ∑ s ∈ SigJ C c Cs J T, ∑ B ∈ (Oset C c J).powerset,
        C.mwBlock Cs s ∘ G (T ∪ B) ∘ C.encode := by
  classical
  set LJ := touch c (Jset J) with hLJ
  set LB := touch c (bdry C J) with hLB
  set g : Finset (Loc c.size) → Map (Lq C.k) (Lq C.k) := fun B =>
    if Disjoint B LB then ∑ s ∈ SigJ C c Cs J (B ∩ LJ), C.mwBlock Cs s ∘ G B ∘ C.encode
    else 0 with hg
  have h1 : WJg C c Cs G d J = ∑ B : Finset (Loc c.size), g B := by
    unfold WJg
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
        ∑ s ∈ SigJ C c Cs J (B ∩ LJ), C.mwBlock Cs s ∘ G B ∘ C.encode := by
    rw [Finset.sum_filter]
  have h3 : ∑ B ∈ Finset.univ.filter (fun B => Disjoint B LB),
        ∑ s ∈ SigJ C c Cs J (B ∩ LJ), C.mwBlock Cs s ∘ G B ∘ C.encode =
      ∑ p ∈ (LJ \ LB).powerset ×ˢ (Oset C c J).powerset,
        ∑ s ∈ SigJ C c Cs J p.1, C.mwBlock Cs s ∘ G (p.1 ∪ p.2) ∘ C.encode := by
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


end reindexg

section mainexpg

variable {n D r d : ℕ} (C : StabilizerCode n) (c : Circuit n D r) (Cs : C.Syn → PauliWord n)
  (G : Finset (Loc c.size) → Map (Qb n) (Qb n))

lemma T1_sub_T0_g :
    (∑ B, ∑ s, C.mwBlock Cs s ∘ G B ∘ C.encode) -
      (∑ B, ∑ s ∈ Finset.univ.filter (fun s => LC C c Cs d B s = ∅),
        C.mwBlock Cs s ∘ G B ∘ C.encode) =
    ∑ J ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅),
      ((-1 : ℂ) ^ (J.card + 1)) • WJg C c Cs G d J := by
  classical
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ B, (∑ s, C.mwBlock Cs s ∘ G B ∘ C.encode) -
      ∑ s ∈ Finset.univ.filter (fun s => LC C c Cs d B s = ∅),
        C.mwBlock Cs s ∘ G B ∘ C.encode =
      ∑ s, ∑ J ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅),
        (if J ⊆ LC C c Cs d B s then (-1 : ℂ) ^ (J.card + 1) else 0) •
          (C.mwBlock Cs s ∘ G B ∘ C.encode) := by
    intro B
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_smul, incl_excl_coeff]
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C.Syn))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold WJg
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lcc_iff_sub C c Cs J B s]
  split_ifs <;> simp


end mainexpg

end CQAux39G

open CQAux39T CQAux39U CQAux39V CQAux39G in
theorem WJg_bnd {n D r d : ℕ} (hr : 1 ≤ r) (C : StabilizerCode n) (hC : C.IsValid)
    (c : Circuit n D r) (G : Finset (Loc c.size) → Map (Qb n) (Qb n)) (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ 1) (Cs : C.Syn → PauliWord n) (hCs : C.IsMWCorrection Cs)
    (hFJT : ∀ T O : Finset (Loc c.size), Disjoint T O →
      CQAux39V.BndH (R := Lq C.k) (∑ B ∈ O.powerset, G (T ∪ B)) (a ^ T.card))
    (h16 : ∀ (B : Finset (Loc c.size)) (s : C.Syn), C.mwBlock Cs s ∘ G B ∘ C.encode ≠ 0 →
      ∀ K, IsComponentOf C.checkGraph (C.suppBs c Cs B s) K → K.card ≤ 2 * (K ∩ c.suppSet B).card)
    (J : Finset (Finset (Fin n))) (hJ : J.Nonempty) (hJc : C.IsCompatible d J) :
    CQAux39V.BndH (R := Lq C.k) (CQAux39G.WJg C c Cs G d J) (lambdaMW D r a ^ (J.biUnion id).card) := by
  classical
  set LJ := touch c (Jset J) with hLJ
  set LB := touch c (bdry C J) with hLB
  set Tset := (LJ \ LB).powerset with hTset
  set good : Finset (Loc c.size) → Prop := fun T => ∀ K ∈ J, K.card ≤ 2 * (K ∩ c.suppSet T).card
    with hgood
  set term : Finset (Loc c.size) → Map (Lq C.k) (Lq C.k) := fun T =>
    ∑ s ∈ SigJ C c Cs J T, ∑ B ∈ (Oset C c J).powerset, C.mwBlock Cs s ∘ G (T ∪ B) ∘ C.encode
    with hterm_def
  have hWJ : WJg C c Cs G d J = ∑ T ∈ Tset, term T := WJ_eq_g C c Cs G J hJc
  -- bad `T` contribute nothing (Lemma 16)
  have hbad : ∀ T ∈ Tset, ¬ good T → term T = 0 := by
    intro T hT hng
    simp only [hgood, not_forall, not_le] at hng
    obtain ⟨K, hK, hKc⟩ := hng
    rw [hTset, Finset.mem_powerset] at hT
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun B' hB' => ?_
    rw [Finset.mem_powerset] at hB'
    have hB'LJ : Disjoint B' LJ := by
      rw [Finset.disjoint_left]
      intro α hα hαJ
      have := hB' hα
      simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        not_or] at this
      exact this.1 hαJ
    have hB'LB : Disjoint B' LB := by
      rw [Finset.disjoint_left]
      intro α hα hαB
      have := hB' hα
      simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        not_or] at this
      exact this.2 hαB
    have hTLJ : T ⊆ LJ := fun α hα => (Finset.mem_sdiff.mp (hT hα)).1
    have hlcc : C.LargeComponentsContain c Cs d J (T ∪ B') s := by
      rw [lcc_iff C c Cs J hJc]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_of_subset_left hT Finset.sdiff_disjoint, hB'LB⟩
      · have : (T ∪ B') ∩ touch c (Jset J) = T := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hTLJ,
            Finset.disjoint_iff_inter_eq_empty.mp hB'LJ, Finset.union_empty]
        rw [this]; exact hs
    by_contra hne
    have h16 := h16 (T ∪ B') s hne K (hlcc K hK).1
    have hKeq : K ∩ c.suppSet (T ∪ B') = K ∩ c.suppSet T := by
      ext x
      simp only [Finset.mem_inter, mem_suppSet, Finset.mem_union]
      constructor
      · rintro ⟨hxK, α, hα, hxα⟩
        refine ⟨hxK, α, ?_, hxα⟩
        rcases hα with h | h
        · exact h
        · exfalso
          have hxJ : x ∈ Jset J := (mem_Jset J).mpr ⟨K, hK, hxK⟩
          have : α ∈ LJ := by
            simp only [hLJ, touch, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.not_disjoint_iff]
            exact ⟨x, hxα, hxJ⟩
          exact Finset.disjoint_left.mp hB'LJ h this
      · rintro ⟨hxK, α, hα, hxα⟩
        exact ⟨hxK, α, Or.inl hα, hxα⟩
    rw [hKeq] at h16
    omega
  -- bounds for the terms
  have hterm : ∀ T ∈ Tset, BndH (R := Lq C.k) (term T) (if good T then a ^ T.card else 0) := by
    intro T hT
    split_ifs with hg
    · have hTO : Disjoint T (Oset C c J) := by
        rw [hTset, Finset.mem_powerset] at hT
        rw [Finset.disjoint_left]
        intro α hα hαO
        simp only [Oset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or] at hαO
        exact hαO.1 (Finset.mem_sdiff.mp (hT hα)).1
      have e : term T = (∑ s ∈ SigJ C c Cs J T, C.mwBlock Cs s) ∘
          (∑ B ∈ (Oset C c J).powerset, G (T ∪ B)) ∘ C.encode := term_eq_g C c Cs G J T
      rw [e]
      have h1 := bndH_Rom (R := Lq C.k) C hC Cs (SigJ C c Cs J T)
      have h2 := hFJT T (Oset C c J) hTO
      have h3 : BndH (R := Lq C.k) C.encode 1 := bndH_isometry C.V hC.2.1
      have := bndH_comp h1 (bndH_comp h2 h3 (pow_nonneg ha0 _)) zero_le_one
      simpa using this
    · rw [hbad T hT hg]
      exact bndH_zero
  -- the counting estimate
  set m := (J.biUnion id).card with hm
  have hmJ : m = (Jset J).card := rfl
  have hgoodT : ∀ T, good T → a ^ T.card ≤ a ^ ((m : ℝ) / (2 * r)) := by
    intro T hg
    have hc := card_Jset_le C c J hJc T hg
    have hr0 : (0 : ℝ) < 2 * r := by have : (1 : ℝ) ≤ r := by exact_mod_cast hr
                                     linarith
    have hle : (m : ℝ) / (2 * r) ≤ (T.card : ℝ) := by
      rw [div_le_iff₀ hr0, hmJ]
      have : ((Jset J).card : ℝ) ≤ 2 * (r * T.card) := by exact_mod_cast hc
      linarith
    rw [← Real.rpow_natCast]
    rcases eq_or_lt_of_le ha0 with h0 | hpos
    · rw [← h0]
      rcases Nat.eq_zero_or_pos T.card with hT0 | hTpos
      · have hm0 : (m : ℝ) / (2 * r) ≤ 0 := by rw [hT0] at hle; simpa using hle
        have hm0' : (m : ℝ) / (2 * r) = 0 := le_antisymm hm0 (by positivity)
        rw [hm0', hT0]
        simp
      · rw [Real.zero_rpow (by exact_mod_cast hTpos.ne')]
        exact Real.rpow_nonneg le_rfl _
    · exact Real.rpow_le_rpow_of_exponent_ge hpos ha hle
  have hcardT : (Tset.card : ℝ) ≤ 2 ^ (D * m) := by
    rw [hTset, Finset.card_powerset]
    have h1 : (LJ \ LB).card ≤ LJ.card := Finset.card_le_card Finset.sdiff_subset
    have h2 : LJ.card ≤ D * m := by rw [hmJ]; exact card_touch_le c (Jset J)
    have : 2 ^ (LJ \ LB).card ≤ 2 ^ (D * m) := Nat.pow_le_pow_right (by norm_num) (h1.trans h2)
    exact_mod_cast this
  have hsumK : ∑ T ∈ Tset, (if good T then a ^ T.card else 0) ≤ lambdaMW D r a ^ m := by
    calc ∑ T ∈ Tset, (if good T then a ^ T.card else 0)
        ≤ ∑ T ∈ Tset, a ^ ((m : ℝ) / (2 * r)) := by
          refine Finset.sum_le_sum fun T _ => ?_
          split_ifs with hg
          · exact hgoodT T hg
          · exact Real.rpow_nonneg ha0 _
      _ = Tset.card * a ^ ((m : ℝ) / (2 * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ (D * m) * a ^ ((m : ℝ) / (2 * r)) :=
          mul_le_mul_of_nonneg_right hcardT (Real.rpow_nonneg ha0 _)
      _ = lambdaMW D r a ^ m := by
          unfold lambdaMW
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (a ^ ((1 : ℝ) / (2 * r))) m,
            ← Real.rpow_mul ha0]
          congr 2
          ring
  have hB : BndH (R := Lq C.k) (WJg C c Cs G d J) (lambdaMW D r a ^ m) := by
    rw [hWJ]
    exact bndH_mono (bndH_sum _ _ _ hterm) hsumK
  exact hB


namespace CQAux39L

open CQAux39 CQAux39T CQAux39U CQAux39V CQAux39G

section noise2

variable {n D r : ℕ} (Φ : LocalNoise n D r)

lemma id_add_Fl (α : Loc Φ.size) :
    (id : Map (Qb n) (Qb n)) + Fl Φ α = localExtend (Φ.supp α) (Φ.chan α) := by
  funext Y
  simp [Fl]

lemma channel_eq_sum :
    Φ.channel = ∑ B : Finset (Loc (dummyC Φ).size), FBg (dummyC Φ) (Fl Φ) B := by
  have h := expandTg (dummyC Φ) (Fl Φ) (fun α => localExtend (Φ.supp α) (Φ.chan α))
    (fun α t Ψ => Fl_comp_sum Φ α t Ψ) (id_add_Fl Φ) ∅ (locList Φ.size)
    (CQAux39U.locList_nodup (dummyC Φ)) Finset.univ (Finset.disjoint_empty_left _)
    (fun α _ => CQAux39U.mem_locList (dummyC Φ) α)
  rw [Finset.powerset_univ] at h
  simp only [Finset.empty_union] at h
  have h2 : Φ.channel = foldF (dummyC Φ) (Gfacg (dummyC Φ) (Fl Φ)
      (fun α => localExtend (Φ.supp α) (Φ.chan α)) ∅ Finset.univ) (locList Φ.size) := by
    unfold foldF LocalNoise.channel
    congr 1
    funext acc α
    unfold Gfacg
    split_ifs with h1 h2
    · exact absurd h1 (Finset.notMem_empty _)
    · rfl
    · exact absurd (Finset.mem_univ _) h2
  rw [h2, ← h]
  rfl

lemma localExtend_zero (S : Finset (Fin n)) (ψ : Map (↥S → Fin 2) (↥S → Fin 2)) (h0 : ψ 0 = 0) :
    localExtend S ψ 0 = 0 := by
  ext x y
  simp only [localExtend, Matrix.of_apply, Matrix.zero_apply]
  have : (Matrix.of fun (a b : ↥S → Fin 2) => (0 : ℂ)) = 0 := by ext a b; simp
  rw [this, h0]
  rfl

lemma chan_zero (α : Loc Φ.size) : Φ.chan α 0 = 0 := by
  obtain ⟨m, K, _, hK⟩ := Φ.chan_cptp α
  rw [hK]; simp

lemma trace_localExtend (S : Finset (Fin n)) (ψ : Map (↥S → Fin 2) (↥S → Fin 2))
    (hψ : ∀ X, (ψ X).trace = X.trace) (Y : QOp n) : (localExtend S ψ Y).trace = Y.trace := by
  unfold Matrix.trace Matrix.diag
  rw [← Equiv.sum_comp (CQAux39V.splitE S).symm, Fintype.sum_prod_type,
    ← Equiv.sum_comp (CQAux39V.splitE S).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  set Yc : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ :=
    Matrix.of fun a b => Y ((CQAux39V.splitE S).symm (c, a)) ((CQAux39V.splitE S).symm (c, b))
  have h1 : ∀ a, localExtend S ψ Y ((CQAux39V.splitE S).symm (c, a))
      ((CQAux39V.splitE S).symm (c, a)) = ψ Yc a a := by
    intro a
    simp only [localExtend, Matrix.of_apply]
    have e1 : restr S ((CQAux39V.splitE S).symm (c, a)) = a := by
      have := (CQAux39V.splitE S).apply_symm_apply (c, a)
      simp only [CQAux39V.splitE, Equiv.coe_fn_mk, Prod.mk.injEq] at this
      exact this.2
    have e2 : ∀ b, merge S b ((CQAux39V.splitE S).symm (c, a)) = (CQAux39V.splitE S).symm (c, b) := by
      intro b
      funext i
      simp only [merge, CQAux39V.splitE, Equiv.coe_fn_symm_mk]
      split_ifs <;> rfl
    rw [e1]
    congr 2
    ext b b'
    simp only [Matrix.of_apply, Yc, e2]
  simp only [h1]
  have := hψ Yc
  simp only [Matrix.trace, Matrix.diag] at this
  rw [this]
  rfl

lemma trace_chanExt (α : Loc Φ.size) (Y : QOp n) :
    (localExtend (Φ.supp α) (Φ.chan α) Y).trace = Y.trace :=
  trace_localExtend _ _ (fun X => trace_cptp _ (Φ.chan_cptp α) X) Y

lemma channel_facts :
    Φ.channel 0 = 0 ∧ ∀ Y, (Φ.channel Y).trace = Y.trace := by
  unfold LocalNoise.channel
  have key : ∀ (L : List (Loc Φ.size)) (acc : Map (Qb n) (Qb n)), acc 0 = 0 →
      (∀ Y, (acc Y).trace = Y.trace) →
      (L.foldl (fun acc α => localExtend (Φ.supp α) (Φ.chan α) ∘ acc) acc) 0 = 0 ∧
        ∀ Y, ((L.foldl (fun acc α => localExtend (Φ.supp α) (Φ.chan α) ∘ acc) acc) Y).trace =
          Y.trace := by
    intro L
    induction L with
    | nil => intro acc h0 htr; exact ⟨h0, htr⟩
    | cons α L ih =>
      intro acc h0 htr
      rw [List.foldl_cons]
      apply ih
      · simp only [Function.comp_apply, h0]
        exact localExtend_zero _ _ (chan_zero Φ α)
      · intro Y
        simp only [Function.comp_apply]
        rw [trace_chanExt, htr]
  exact key _ _ rfl (fun Y => rfl)

variable {R : Type} [Fintype R] [DecidableEq R]

lemma bndH_channel : BndH (R := R) Φ.channel 1 := by
  unfold LocalNoise.channel
  have key : ∀ (L : List (Loc Φ.size)) (acc : Map (Qb n) (Qb n)), BndH (R := R) acc 1 →
      BndH (R := R) (L.foldl (fun acc α => localExtend (Φ.supp α) (Φ.chan α) ∘ acc) acc) 1 := by
    intro L
    induction L with
    | nil => intro acc h; exact h
    | cons α L ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      have := bndH_comp (bndH_chanExt (R := R) Φ α) h zero_le_one
      rwa [one_mul] at this
  exact key _ _ bndH_id

end noise2

end CQAux39L

open CQAux39T CQAux39U CQAux39V CQAux39G in
theorem part_a_l (w ℓ D r : ℕ) (hr : 1 ≤ r) {n : ℕ} (C : StabilizerCode n) (hC : C.IsValid)
    (hL : C.IsLDPC w ℓ) (d : ℕ) (hd1 : 1 ≤ d) (hd : C.DistanceAtLeast d) (p : ℝ) (hp0 : 0 ≤ p)
    (hρ : chiMW w ℓ * lambdaMW D r (2 * p) < 1)
    (Φ : LocalNoise n D r) (hΦ : Φ.StrengthLE p) (Cs : C.Syn → PauliWord n)
    (hCs : C.IsMWCorrection Cs)
    (R : Map (C.Syn × Qb n) (Lq C.k)) (hR : C.IsMWRecovery Cs R) :
    C.decErr R (C.measure ∘ Φ.channel ∘ C.encode) ≤
      ENNReal.ofReal (2 * n / (chiMW w ℓ * (1 - chiMW w ℓ * lambdaMW D r (2 * p)))
        * (chiMW w ℓ * lambdaMW D r (2 * p)) ^ d) := by
  classical
  obtain ⟨hcomm, hVV, hVV'⟩ := hC
  set a := 2 * p with ha_def
  have ha0 : 0 ≤ a := by rw [ha_def]; linarith
  set lam := lambdaMW D r a with hlam_def
  set χ := chiMW w ℓ with hχ_def
  have hχ1 : 1 ≤ χ := le_max_left _ _
  have hlam0 : 0 ≤ lam := by
    rw [hlam_def]; unfold lambdaMW; exact mul_nonneg (by positivity) (Real.rpow_nonneg ha0 _)
  set ρ := χ * lam with hρ_def
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) hlam0
  have ha1 : a ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 ≤ a ^ ((1 : ℝ) / (2 * r)) := Real.one_le_rpow hcon.le (by positivity)
    have h2 : a ^ ((1 : ℝ) / (2 * r)) ≤ lam := by
      rw [hlam_def]; unfold lambdaMW
      have : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
      nlinarith [Real.rpow_nonneg ha0 ((1 : ℝ) / (2 * r))]
    have h3 : lam ≤ ρ := by rw [hρ_def]; nlinarith
    linarith
  -- the expansion
  set c := CQAux39L.dummyC Φ with hc
  set F : Loc c.size → Map (Qb n) (Qb n) := CQAux39L.Fl Φ with hF
  set G := FBg c F with hG
  set X : Finset (Loc c.size) → C.Syn → Map (Lq C.k) (Lq C.k) := fun B s =>
    C.mwBlock Cs s ∘ G B ∘ C.encode with hX
  set T1 := R ∘ (C.measure ∘ Φ.channel ∘ C.encode) with hT1
  have hT1e' : R ∘ (C.measure ∘ Φ.channel ∘ C.encode) =
      ∑ B : Finset (Loc c.size), ∑ s, C.mwBlock Cs s ∘ G B ∘ C.encode := by
    rw [show R ∘ (C.measure ∘ Φ.channel ∘ C.encode) =
      (R ∘ C.measure) ∘ Φ.channel ∘ C.encode from rfl, R_measure C Cs R hR,
      CQAux39L.channel_eq_sum Φ]
    funext Y
    simp only [Function.comp_apply, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mwBlock_sum]
  have hT1e : T1 = ∑ B, ∑ s, X B s := hT1e'
  have hFJT : ∀ T O : Finset (Loc c.size), Disjoint T O →
      BndH (R := Lq C.k) (∑ B ∈ O.powerset, G (T ∪ B)) (a ^ T.card) := fun T O hTO =>
    bndH_FJTg (R := Lq C.k) c F (fun α => localExtend (Φ.supp α) (Φ.chan α))
      (fun α t Ψ => CQAux39L.Fl_comp_sum Φ α t Ψ) (CQAux39L.id_add_Fl Φ) a ha0
      (fun α => CQAux39L.bndH_Fl Φ p hp0 hΦ α) (fun α => CQAux39L.bndH_chanExt Φ α) T O hTO
  have h16 : ∀ (B : Finset (Loc c.size)) (s : C.Syn), C.mwBlock Cs s ∘ G B ∘ C.encode ≠ 0 →
      ∀ K, IsComponentOf C.checkGraph (C.suppBs c Cs B s) K →
        K.card ≤ 2 * (K ∩ c.suppSet B).card := fun B s hne K hK =>
    (CQAux39L.lemma16_gen C ⟨hcomm, hVV, hVV'⟩ hd Cs hCs (c.suppSet B) (G B)
      (CQAux39L.goodMap_FBl Φ B) s).2 hne K hK
  set T0 := ∑ B, ∑ s ∈ Finset.univ.filter (fun s => LC C c Cs d B s = ∅), X B s with hT0
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, ∀ Y, T0 Y = μ • Y := by
    rw [hT0]
    apply sum_scalar
    intro B _
    have := sum_scalar (Finset.univ.filter (fun s => LC C c Cs d B s = ∅)) (fun s => X B s)
    apply this
    intro s hs
    rw [Finset.mem_filter] at hs
    have hsmall : AllComponentsSmall C.checkGraph (C.suppBs c Cs B s) d := by
      intro K hK
      by_contra hcon
      push Not at hcon
      have : K ∈ LC C c Cs d B s := by
        simp only [LC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hK, hcon⟩
      rw [hs.2] at this
      exact Finset.notMem_empty K this
    exact (CQAux39L.lemma16_gen C ⟨hcomm, hVV, hVV'⟩ hd Cs hCs (c.suppSet B) (G B)
      (CQAux39L.goodMap_FBl Φ B) s).1 hsmall
  have hdiff : T1 - T0 = ∑ J ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅),
      ((-1 : ℂ) ^ (J.card + 1)) • WJg C c Cs G d J := by
    rw [hT1e, hT0]
    exact T1_sub_T0_g C c Cs G
  set S := ∑ J ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (· ≠ ∅),
      (if C.IsCompatible d J then lam ^ (J.biUnion id).card else 0) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun J _ => by split_ifs <;> positivity
  have hB : BndH (R := Lq C.k) (T1 - T0) S := by
    rw [hdiff, hS]
    apply bndH_sum
    intro J hJ
    have hJne : J ≠ ∅ := (Finset.mem_filter.mp hJ).2
    split_ifs with hcomp
    · have h1 := WJg_bnd hr C ⟨hcomm, hVV, hVV'⟩ c G a ha0 ha1 Cs hCs hFJT h16 J
        (Finset.nonempty_iff_ne_empty.mpr hJne) hcomp
      have h2 := bndH_smul h1 ((-1 : ℂ) ^ (J.card + 1))
      simpa using h2
    · have hW : WJg C c Cs G d J = 0 := by
        unfold WJg
        refine Finset.sum_eq_zero fun B _ => ?_
        have : Finset.univ.filter (fun s => C.LargeComponentsContain c Cs d J B s) = ∅ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun h => hcomp (lcc_compat C c Cs J B s h)
        rw [this, Finset.sum_empty]
      rw [hW, smul_zero]
      exact bndH_zero
  -- the numeric bound
  set Ξb := (n / χ) * (ρ ^ d / (1 - ρ)) with hΞb
  have hΞb0 : 0 ≤ Ξb := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have hSle : S ≤ Real.exp Ξb - 1 := by
    refine (S_bound C d lam hlam0).trans ?_
    have := Xi_bound C w ℓ d hL hd1 lam hlam0 hρ
    have := Real.exp_le_exp.mpr this
    linarith
  -- contraction of `T1`
  have hT1b : BndH (R := Lq C.k) T1 1 := by
    have h := bndH_comp (bndH_cptp (R := Lq C.k) R hR.1)
      (bndH_comp (bndH_measure (R := Lq C.k) C hcomm)
        (bndH_comp (CQAux39L.bndH_channel (R := Lq C.k) Φ)
          (bndH_isometry (R := Lq C.k) C.V hVV) zero_le_one) zero_le_one) zero_le_one
    simp only [mul_one] at h
    exact h
  -- `|1 − μ| ≤ S`
  have hT1zero : T1 0 = 0 := by
    rw [hT1]
    simp only [Function.comp_apply, StabilizerCode.encode, Ad, Matrix.mul_zero, Matrix.zero_mul]
    rw [(CQAux39L.channel_facts Φ).1]
    unfold StabilizerCode.measure StabilizerCode.blockOp
    obtain ⟨r', K, hK, hRK⟩ := hR.1
    rw [hRK]
    simp
  have hμ1 : ‖1 - μ‖ ≤ S := by
    set x0 : Lq C.k := fun _ => 0
    have htr := trace_stab_single (T1 - T0) (by rw [Pi.sub_apply, hT1zero, hμ, smul_zero,
      sub_zero]) x0
    have hσ : (Matrix.single x0 x0 (1 : ℂ)).trace = 1 := Matrix.trace_single_eq_same _ _
    have hT1tr : (T1 (Matrix.single x0 x0 1)).trace = 1 := by
      rw [hT1]
      simp only [Function.comp_apply, StabilizerCode.encode]
      rw [trace_cptp R hR.1, trace_measure C hcomm, (CQAux39L.channel_facts Φ).2]
      simp only [Ad]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul, hσ]
    have hT0tr : (T0 (Matrix.single x0 x0 1)).trace = μ := by
      rw [hμ, Matrix.trace_smul, hσ, smul_eq_mul, mul_one]
    rw [Pi.sub_apply, Matrix.trace_sub, hT1tr, hT0tr] at htr
    have h1 := abs_trace_le_tn (RandomDimReduction.Channel.stabilize (T1 - T0) (Matrix.single (x0, x0) (x0, x0) (1 : ℂ)))
    rw [htr] at h1
    have h2 := hB (Matrix.single (x0, x0) (x0, x0) (1 : ℂ))
    rw [tn_single, mul_one] at h2
    exact h1.trans h2
  -- the diamond norm of `T1 − id`
  have hmain : ∀ Y : Matrix (Lq C.k × Lq C.k) (Lq C.k × Lq C.k) ℂ,
      QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (T1 - id) Y) ≤ 2 * min S 1 * QAlgorithms.traceNorm Y := by
    intro Y
    have hY0 := tn_nonneg Y
    have e1 : RandomDimReduction.Channel.stabilize (T1 - id) Y = RandomDimReduction.Channel.stabilize (T1 - T0) Y + ((μ - 1) • Y) := by
      have : (T1 - id : Map (Lq C.k) (Lq C.k)) = (T1 - T0) + (μ - 1) • (id : Map (Lq C.k) (Lq C.k)) := by
        funext Z
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hμ, id, sub_smul, one_smul]
        abel
      rw [this, stabH_add, stabH_smul]
      congr 1
    have b1 : QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (T1 - id) Y) ≤ 2 * S * QAlgorithms.traceNorm Y := by
      rw [e1]
      refine (tn_add _ _).trans ?_
      rw [tn_smul]
      have := hB Y
      have h' : ‖μ - 1‖ = ‖1 - μ‖ := norm_sub_rev _ _
      rw [h']
      nlinarith [mul_le_mul_of_nonneg_right hμ1 hY0]
    have b2 : QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (T1 - id) Y) ≤ 2 * QAlgorithms.traceNorm Y := by
      have e2 : RandomDimReduction.Channel.stabilize (T1 - id) Y = RandomDimReduction.Channel.stabilize T1 Y - Y := by
        rw [sub_eq_add_neg, stabH_add]
        have : RandomDimReduction.Channel.stabilize (-id : Map (Lq C.k) (Lq C.k)) Y = -Y := by
          have := stabH_smul (R := Lq C.k) (-1 : ℂ) (id : Map (Lq C.k) (Lq C.k)) Y
          simp only [neg_one_smul] at this
          rw [this]
          ext i j; rfl
        rw [this, ← sub_eq_add_neg]
      rw [e2, sub_eq_add_neg]
      refine (tn_add _ _).trans ?_
      rw [tn_neg]
      have := hT1b Y
      linarith
    rcases le_total S 1 with h | h
    · rw [min_eq_left h]; exact b1
    · rw [min_eq_right h]; linarith
  have hdn : dnorm (T1 - id) ≤ ENNReal.ofReal (2 * min S 1) := by
    show RandomDimReduction.Channel.diamond _ ≤ _
    unfold RandomDimReduction.Channel.diamond
    refine iSup₂_le fun Y hY => ENNReal.ofReal_le_ofReal ?_
    have hY' : QAlgorithms.traceNorm Y ≤ 1 := (tn_congr_inst _ _ Y).trans_le hY
    have hm0 : 0 ≤ 2 * min S 1 := by positivity
    calc _ = QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (T1 - id) Y) := tn_congr_inst _ _ _
      _ ≤ 2 * min S 1 * QAlgorithms.traceNorm Y := hmain Y
      _ ≤ 2 * min S 1 * 1 := mul_le_mul_of_nonneg_left hY' hm0
      _ = 2 * min S 1 := mul_one _
  have hfin : min S 1 ≤ 2 * n / (χ * (1 - ρ)) * ρ ^ d := by
    have h1 : min S 1 ≤ min (Real.exp Ξb - 1) 1 := min_le_min_right _ hSle
    have h2 := min_exp_le Ξb hΞb0
    have h3 : 2 * Ξb = 2 * n / (χ * (1 - ρ)) * ρ ^ d := by
      rw [hΞb]
      have : 0 < 1 - ρ := by linarith
      have : 0 < χ := by linarith
      field_simp
    linarith
  unfold StabilizerCode.decErr
  rw [← hT1]
  calc dnorm (T1 - id) / 2 ≤ ENNReal.ofReal (2 * min S 1) / 2 := by gcongr
    _ = ENNReal.ofReal (min S 1) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    _ ≤ ENNReal.ofReal (2 * n / (χ * (1 - ρ)) * ρ ^ d) := ENNReal.ofReal_le_ofReal hfin


namespace CQAux39W

lemma rho_lt_p (D r : ℕ) (hr : 1 ≤ r) (χ : ℝ) (hχ : 0 < χ) (q : ℝ) (hq : 0 < q)
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < (1 / 2) * q ^ (2 * r)) :
    χ * lambdaMW D r (2 * p) < χ * 2 ^ D * q := by
  set a := 2 * p with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha' : a < q ^ (2 * r) := by rw [ha]; linarith
  have hr0 : (0 : ℝ) < 1 / (2 * r) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  have h1 : a ^ ((1 : ℝ) / (2 * r)) < (q ^ (2 * r)) ^ ((1 : ℝ) / (2 * r)) :=
    Real.rpow_lt_rpow ha0 ha' hr0
  have h2 : (q ^ (2 * r)) ^ ((1 : ℝ) / (2 * r)) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    have : ((2 * r : ℕ) : ℝ) * (1 / (2 * r)) = 1 := by
      push_cast
      have : (2 : ℝ) * r ≠ 0 := by
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        positivity
      field_simp
    rw [this, Real.rpow_one]
  rw [h2] at h1
  unfold lambdaMW
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  calc χ * (2 ^ D * a ^ ((1 : ℝ) / (2 * r))) = χ * 2 ^ D * a ^ ((1 : ℝ) / (2 * r)) := by ring
    _ < χ * 2 ^ D * q := mul_lt_mul_of_pos_left h1 (by positivity)

end CQAux39W

open Filter in
open CQAux39W in
theorem solution (w ℓ D r : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (N : ℕ → ℕ) (C : (i : ℕ) → StabilizerCode (N i)) (d : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hC : ∀ i, (C i).IsValid) (hLDPC : ∀ i, (C i).IsLDPC w ℓ)
    (hd : ∀ i, 1 ≤ d i ∧ (C i).DistanceAtLeast (d i)) :
    (∀ (i : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → chiMW w ℓ * lambdaMW D r (2 * p) < 1 →
      ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
        ∀ (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
          ∀ R, (C i).IsMWRecovery Cs R →
            (C i).decErr R ((C i).measure ∘ Φ.channel ∘ (C i).encode) ≤
              ENNReal.ofReal (2 * N i / (chiMW w ℓ * (1 - chiMW w ℓ * lambdaMW D r (2 * p)))
                * (chiMW w ℓ * lambdaMW D r (2 * p)) ^ d i)) ∧
    (∀ cd : ℝ, 0 < cd → (∀ i, cd * Real.log (N i) ≤ d i) →
      ∀ p : ℝ, 0 ≤ p → p < (1 / 2) * (Real.exp (-(1 / cd)) / (2 ^ D * chiMW w ℓ)) ^ (2 * r) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
          ∀ (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
            ∀ R, (C i).IsMWRecovery Cs R →
              (C i).decErr R ((C i).measure ∘ Φ.channel ∘ (C i).encode) ≤ ENNReal.ofReal ε) ∧
    (Tendsto (fun i => (d i : ℝ) / Real.log (N i)) atTop atTop →
      ∀ p : ℝ, 0 ≤ p → p < 1 / (2 * (2 ^ D * chiMW w ℓ) ^ (2 * r)) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
          ∀ (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
            ∀ R, (C i).IsMWRecovery Cs R →
              (C i).decErr R ((C i).measure ∘ Φ.channel ∘ (C i).encode) ≤ ENNReal.ofReal ε) := by
  have hA : ∀ (i : ℕ) (p : ℝ), 0 ≤ p → chiMW w ℓ * lambdaMW D r (2 * p) < 1 →
      ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
        ∀ (Cs : (C i).Syn → PauliWord (N i)), (C i).IsMWCorrection Cs →
          ∀ R, (C i).IsMWRecovery Cs R →
            (C i).decErr R ((C i).measure ∘ Φ.channel ∘ (C i).encode) ≤
              ENNReal.ofReal (2 * N i / (chiMW w ℓ * (1 - chiMW w ℓ * lambdaMW D r (2 * p)))
                * (chiMW w ℓ * lambdaMW D r (2 * p)) ^ d i) :=
    fun i p hp0 hρ Φ hΦ Cs hCs R hR =>
      part_a_l w ℓ D r hr (C i) (hC i) (hLDPC i) (d i) (hd i).1 (hd i).2 p hp0 hρ Φ hΦ Cs hCs R hR
  have hχ1 : 1 ≤ chiMW w ℓ := le_max_left _ _
  have hχ0 : 0 < chiMW w ℓ := by linarith
  have h2D : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hρnn : ∀ p : ℝ, 0 ≤ p → 0 ≤ chiMW w ℓ * lambdaMW D r (2 * p) := by
    intro p hp
    unfold lambdaMW
    exact mul_nonneg hχ0.le (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  refine ⟨fun i p hp0 _ hρ => hA i p hp0 hρ, ?_, ?_⟩
  · intro cd hcd hcdN p hp0 hp ε hε
    set χ := chiMW w ℓ with hχ
    set q := Real.exp (-(1 / cd)) / (2 ^ D * χ) with hq_def
    have hexp1 : Real.exp (-(1 / cd)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 < 1 / cd := by positivity
      linarith
    have hq : 0 < q := by positivity
    have hρlt := rho_lt_p D r hr χ hχ0 q hq p hp0 hp
    have hρ' : χ * lambdaMW D r (2 * p) < Real.exp (-(1 / cd)) := by
      calc _ < χ * 2 ^ D * q := hρlt
        _ = Real.exp (-(1 / cd)) := by rw [hq_def]; field_simp
    set ρ := χ * lambdaMW D r (2 * p) with hρ_def
    have hρ0 : 0 ≤ ρ := hρnn p hp0
    have hρ1 : ρ < 1 := lt_of_lt_of_le hρ' hexp1
    have hK : 0 < 2 / (χ * (1 - ρ)) := by
      have : 0 < 1 - ρ := by linarith
      positivity
    obtain ⟨i₀, hi₀⟩ := asym_b cd hcd ρ hρ0 hρ' N d hN (fun i => (hd i).1) hcdN _ hK ε hε
    refine ⟨i₀, fun i hi Φ hΦ Cs hCs R hR => ?_⟩
    refine (hA i p hp0 hρ1 Φ hΦ Cs hCs R hR).trans (ENNReal.ofReal_le_ofReal ?_)
    have := hi₀ i hi
    calc 2 * (N i : ℝ) / (χ * (1 - ρ)) * ρ ^ d i = 2 / (χ * (1 - ρ)) * N i * ρ ^ d i := by ring
      _ ≤ ε := this
  · intro hdiv p hp0 hp ε hε
    set χ := chiMW w ℓ with hχ
    set q := 1 / (2 ^ D * χ) with hq_def
    have hq : 0 < q := by positivity
    have hp' : p < (1 / 2) * q ^ (2 * r) := by
      convert hp using 1
      rw [hq_def, div_pow, one_pow]
      field_simp
    have hρlt := rho_lt_p D r hr χ hχ0 q hq p hp0 hp'
    have hρ1 : χ * lambdaMW D r (2 * p) < 1 := by
      calc _ < χ * 2 ^ D * q := hρlt
        _ = 1 := by rw [hq_def]; field_simp
    set ρ := χ * lambdaMW D r (2 * p) with hρ_def
    have hρ0 : 0 ≤ ρ := hρnn p hp0
    have hK : 0 < 2 / (χ * (1 - ρ)) := by
      have : 0 < 1 - ρ := by linarith
      positivity
    obtain ⟨i₀, hi₀⟩ := asym_c ρ hρ0 hρ1 N d hN (fun i => (hd i).1) hdiv _ hK ε hε
    refine ⟨i₀, fun i hi Φ hΦ Cs hCs R hR => ?_⟩
    refine (hA i p hp0 hρ1 Φ hΦ Cs hCs R hR).trans (ENNReal.ofReal_le_ofReal ?_)
    have := hi₀ i hi
    calc 2 * (N i : ℝ) / (χ * (1 - ρ)) * ρ ^ d i = 2 / (χ * (1 - ρ)) * N i * ρ ^ d i := by ring
      _ ≤ ε := this
