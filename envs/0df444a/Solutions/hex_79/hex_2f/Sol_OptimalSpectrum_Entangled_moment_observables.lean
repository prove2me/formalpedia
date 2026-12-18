-- Prove2me | solution 1 for OptimalSpectrum.Entangled.moment_observables
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:33:19.108872+00:00
-- url     : https://prove2.me/submissions/82bbaa5d-60f2-452f-b6cf-f2577449623d

import Mathlib
import Definitions.hex_42.hex_5f.Def_QAlgorithms_Defs_GeneralPOVMs
import Definitions.hex_92.hex_de.Def_QAlgorithms_Defs_GradientMethods
import Definitions.hex_88.hex_7a.Def_OptimalSpectrum_Entangled_permOp
import Definitions.hex_19.hex_07.Def_OptimalSpectrum_Entangled_momentObs
import Definitions.hex_52.hex_2a.Def_OptimalSpectrum_Entangled_Fobs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Matrix

namespace MOAux

open OptimalSpectrum.Entangled

variable {d n : ℕ}

/-! ### Kronecker families and permutation operators -/

lemma kron_mul {r : ℕ} (H H' : Fin r → Matrix (Fin d) (Fin d) ℂ) :
    kronFamily H * kronFamily H' = kronFamily (fun j => H j * H' j) := by
  ext x z
  simp only [kronFamily, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.prod_mul_distrib]

lemma kron_conjTranspose {r : ℕ} (H : Fin r → Matrix (Fin d) (Fin d) ℂ) :
    (kronFamily H)ᴴ = kronFamily (fun j => (H j)ᴴ) := by
  ext x z
  simp [kronFamily, Matrix.conjTranspose_apply, star_prod]

lemma kron_one {r : ℕ} : kronFamily (fun _ : Fin r => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext x z
  simp only [kronFamily, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ z j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma permOp_mul {r : ℕ} (π σ : Equiv.Perm (Fin r)) :
    (permOp (π * σ) : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) = permOp π * permOp σ := by
  ext x z
  simp only [permOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (z ∘ ⇑σ.symm)]
  · simp only [if_true, mul_one]
    congr 1
  · intro y _ hy
    rw [if_neg hy, mul_zero]
  · simp

lemma permOp_one {r : ℕ} : (permOp (1 : Equiv.Perm (Fin r)) : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) = 1 := by
  ext x z
  simp only [permOp, Matrix.of_apply, Matrix.one_apply]
  rfl

lemma permOp_conjTranspose {r : ℕ} (π : Equiv.Perm (Fin r)) :
    (permOp π : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)ᴴ = permOp π⁻¹ := by
  ext x z
  simp only [permOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : (z = x ∘ ⇑π.symm) ↔ (x = z ∘ ⇑(π⁻¹).symm) := by
    constructor
    · intro h; rw [h]; funext j; simp [Equiv.Perm.inv_def]
    · intro h; rw [h]; funext j; simp [Equiv.Perm.inv_def]
  by_cases h : z = x ∘ ⇑π.symm
  · rw [if_pos h, if_pos (this.mp h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]; simp

lemma permOp_kron {r : ℕ} (π : Equiv.Perm (Fin r)) (H : Fin r → Matrix (Fin d) (Fin d) ℂ) :
    permOp π * kronFamily H = kronFamily (fun j => H (π.symm j)) * permOp π := by
  ext x z
  simp only [permOp, kronFamily, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (x ∘ ⇑π), Finset.sum_eq_single (z ∘ ⇑π.symm)]
  · rw [if_pos (show x = (x ∘ ⇑π) ∘ ⇑π.symm by funext j; simp), if_pos rfl, one_mul, mul_one]
    rw [← Equiv.prod_comp π.symm]
    apply Finset.prod_congr rfl
    intro j _
    simp
  · intro y _ hy
    rw [if_neg hy, mul_zero]
  · simp
  · intro y _ hy
    have : ¬ x = y ∘ ⇑π.symm := by
      intro h; apply hy; rw [h]; funext j; simp
    rw [if_neg this, zero_mul]
  · simp

/-! ### Projector families -/

/-- `P` on the copies in `S`, identity elsewhere. -/
def PS (P : Matrix (Fin d) (Fin d) ℂ) (S : Finset (Fin n)) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  kronFamily (fun j => if j ∈ S then P else 1)

lemma PS_mul (P : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (S T : Finset (Fin n)) :
    PS P S * PS P T = PS P (S ∪ T) := by
  unfold PS
  rw [kron_mul]
  congr 1
  funext j
  by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ T <;> simp [h1, h2, hP2]

lemma PS_empty (P : Matrix (Fin d) (Fin d) ℂ) : PS P (∅ : Finset (Fin n)) = 1 := by
  unfold PS
  simp only [Finset.notMem_empty, if_false]
  exact kron_one

lemma PS_conjTranspose (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.IsHermitian) (S : Finset (Fin n)) :
    (PS P S)ᴴ = PS P S := by
  unfold PS
  rw [kron_conjTranspose]
  congr 1
  funext j
  split_ifs
  · exact hP
  · exact Matrix.conjTranspose_one

lemma copy_prod (P : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (l : List (Fin n)) :
    (l.map (fun i => copyOp i P)).prod = PS P l.toFinset := by
  induction l with
  | nil => simp [PS_empty]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have h : copyOp a P = PS P {a} := by
      unfold copyOp PS
      congr 1
      funext j
      simp [Finset.mem_singleton]
    rw [h, PS_mul P hP2, List.toFinset_cons]
    rfl

lemma permOp_PS (P : Matrix (Fin d) (Fin d) ℂ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permOp π * PS P S = PS P (S.map π.toEmbedding) * permOp π := by
  unfold PS
  rw [permOp_kron]
  congr 2
  funext j
  simp only [Finset.mem_map_equiv]

/-! ### Cycles of embeddings -/

lemma formPerm_map (π : Equiv.Perm (Fin n)) (l : List (Fin n)) :
    (l.map π).formPerm = π * l.formPerm * π⁻¹ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons, ← List.map_cons,
        ih, Equiv.swap_apply_apply]
      group

lemma map_cycle_union (l : List (Fin n)) (S : Finset (Fin n)) :
    S.map l.formPerm.toEmbedding ∪ l.toFinset = S ∪ l.toFinset := by
  ext j
  simp only [Finset.mem_union, Finset.mem_map_equiv, List.mem_toFinset]
  by_cases hj : j ∈ l
  · simp [hj]
  · have h1 : l.formPerm j = j := List.formPerm_apply_of_notMem hj
    have h2 : l.formPerm.symm j = j := by
      conv_lhs => rw [← h1]
      exact Equiv.symm_apply_apply _ _
    simp [hj, h2]

lemma map_cycle_self (l : List (Fin n)) : l.toFinset.map l.formPerm.toEmbedding = l.toFinset := by
  have := map_cycle_union l l.toFinset
  rw [Finset.union_self] at this
  ext j
  constructor
  · intro hj
    simp only [Finset.mem_map_equiv, List.mem_toFinset] at hj ⊢
    have := List.formPerm_mem_iff_mem (l := l) (x := l.formPerm.symm j)
    rw [Equiv.apply_symm_apply] at this
    exact this.mpr hj
  · intro hj
    simp only [Finset.mem_map_equiv, List.mem_toFinset] at hj ⊢
    have := List.formPerm_mem_iff_mem (l := l) (x := l.formPerm.symm j)
    rw [Equiv.apply_symm_apply] at this
    exact this.mp hj

/-- One summand of the moment observable. -/
noncomputable def term (P : Matrix (Fin d) (Fin d) ℂ) (l : List (Fin n)) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  PS P l.toFinset * permOp l.formPerm

lemma PS_comm_term (P : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (S : Finset (Fin n)) (l : List (Fin n)) :
    PS P S * term P l = term P l * PS P S := by
  unfold term
  rw [Matrix.mul_assoc, permOp_PS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PS_mul P hP2, PS_mul P hP2,
    Finset.union_comm l.toFinset, map_cycle_union]

lemma permOp_term (P : Matrix (Fin d) (Fin d) ℂ) (π : Equiv.Perm (Fin n)) (l : List (Fin n)) :
    permOp π * term P l = term P (l.map π) * permOp π := by
  unfold term
  rw [← Matrix.mul_assoc, permOp_PS, Matrix.mul_assoc, ← permOp_mul, formPerm_map, Matrix.mul_assoc,
    ← permOp_mul]
  congr 2
  · ext j
    simp [List.mem_toFinset, Finset.mem_map_equiv, List.mem_map]
    constructor
    · intro h; exact ⟨π.symm j, h, by simp⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  · group

lemma term_conjTranspose (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.IsHermitian) (l : List (Fin n)) :
    (term P l)ᴴ = term P l.reverse := by
  unfold term
  rw [Matrix.conjTranspose_mul, permOp_conjTranspose, PS_conjTranspose P hP, List.formPerm_reverse,
    List.toFinset_reverse]
  have h := permOp_PS (d := d) P l.formPerm⁻¹ l.toFinset
  rw [h]
  congr 2
  ext j
  simp only [Finset.mem_map_equiv, List.mem_toFinset]
  have := List.formPerm_mem_iff_mem (l := l) (x := j)
  simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
  exact this

/-! ### The moment observables as sums of terms -/

lemma momentObs_eq (P : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (m : ℕ) (hm : m ≠ 0) :
    momentObs d n P m = ((n.descFactorial m : ℂ))⁻¹ • ∑ t : Fin m ↪ Fin n, term P (List.ofFn t) := by
  unfold momentObs
  rw [if_neg hm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  unfold term
  rw [← copy_prod P hP2, List.map_ofFn]
  rfl

/-- Composing embeddings with a permutation. -/
def permE {m : ℕ} (π : Equiv.Perm (Fin n)) : (Fin m ↪ Fin n) ≃ (Fin m ↪ Fin n) where
  toFun t := t.trans π.toEmbedding
  invFun t := t.trans π.symm.toEmbedding
  left_inv t := by ext i; simp
  right_inv t := by ext i; simp

/-- Reversing embeddings. -/
def revE {m : ℕ} : (Fin m ↪ Fin n) ≃ (Fin m ↪ Fin n) where
  toFun t := (Fin.revPerm.toEmbedding).trans t
  invFun t := (Fin.revPerm.toEmbedding).trans t
  left_inv t := by ext i; simp
  right_inv t := by ext i; simp

lemma ofFn_reverse {m : ℕ} (t : Fin m → Fin n) : (List.ofFn t).reverse = List.ofFn (fun i => t (Fin.rev i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext
    simp [Fin.rev]
    simp at h2
    omega

lemma sum_term_reverse (P : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    ∑ t : Fin m ↪ Fin n, term P (List.ofFn t).reverse = ∑ t : Fin m ↪ Fin n, term P (List.ofFn t) := by
  rw [← Equiv.sum_comp revE]
  apply Finset.sum_congr rfl
  intro t _
  rw [ofFn_reverse]
  congr 2
  funext i
  simp [revE]

lemma sum_term_perm (P : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    ∑ t : Fin m ↪ Fin n, term P ((List.ofFn t).map π) = ∑ t : Fin m ↪ Fin n, term P (List.ofFn t) := by
  conv_rhs => rw [← Equiv.sum_comp (permE π)]
  apply Finset.sum_congr rfl
  intro t _
  rw [List.map_ofFn]
  rfl

theorem part1 (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.IsHermitian) (hP2 : P * P = P) (m : ℕ) :
    (momentObs d n P m).IsHermitian := by
  by_cases hm : m = 0
  · subst hm
    unfold momentObs
    simp only [if_true]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  · rw [momentObs_eq P hP2 m hm]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp only [term_conjTranspose P hP]
    rw [sum_term_reverse]
    congr 1
    simp

theorem part2 (P : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    permOp π * momentObs d n P m = momentObs d n P m * permOp π := by
  by_cases hm : m = 0
  · subst hm
    unfold momentObs
    simp only [if_true]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · rw [momentObs_eq P hP2 m hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    simp only [permOp_term]
    rw [← Matrix.sum_mul, sum_term_perm, Matrix.sum_mul]

lemma PS_comm_obs (P : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (S : Finset (Fin n)) (m : ℕ) :
    PS P S * momentObs d n P m = momentObs d n P m * PS P S := by
  by_cases hm : m = 0
  · subst hm
    unfold momentObs
    simp only [if_true]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · rw [momentObs_eq P hP2 m hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    exact PS_comm_term P hP2 S _

theorem part3 (P : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (m m' : ℕ) :
    Commute (momentObs d n P m) (momentObs d n P m') := by
  by_cases hm : m = 0
  · subst hm
    unfold Commute SemiconjBy momentObs
    simp only [if_true]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  · unfold Commute SemiconjBy
    rw [momentObs_eq P hP2 m hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    unfold term
    rw [Matrix.mul_assoc, part2 P hP2 m', ← Matrix.mul_assoc, PS_comm_obs P hP2, Matrix.mul_assoc]

/-! ### Traces against product states -/

lemma piKron_eq (τ : Matrix (Fin d) (Fin d) ℂ) : QAlgorithms.piKron n τ = kronFamily (fun _ : Fin n => τ) := by
  ext x y
  simp [QAlgorithms.piKron, kronFamily]

lemma trace_kron_perm (G : Fin n → Matrix (Fin d) (Fin d) ℂ) (σ : Equiv.Perm (Fin n)) :
    (kronFamily G * permOp σ).trace = ∑ x : Fin n → Fin d, ∏ j, G j (x j) (x (σ.symm j)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kronFamily, permOp, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (x ∘ ⇑σ.symm)]
  · rw [if_pos rfl, mul_one]
    rfl
  · intro y _ hy
    rw [if_neg hy, mul_zero]
  · simp

lemma trace_kron (G : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (kronFamily G).trace = ∏ j, (G j).trace := by
  simp only [Matrix.trace, Matrix.diag, kronFamily, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Contracting two neighbouring copies of a cycle (the swap trick). -/
lemma swap_merge (G : Fin n → Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin d) ℂ) (hE : E.trace = 1)
    (a b : Fin n) (hab : a ≠ b) (c : Equiv.Perm (Fin n)) (hc : c a = a) :
    (kronFamily G * permOp (Equiv.swap a b * c)).trace =
      (kronFamily (Function.update (Function.update G b (G b * G a)) a E) * permOp c).trace := by
  rw [trace_kron_perm, trace_kron_perm]
  have hca : c.symm a = a := by rw [Equiv.symm_apply_eq]; exact hc.symm
  have hcb : c.symm b ≠ a := by
    intro h; apply hab; rw [← hca] at h; exact (c.symm.injective h).symm
  have hsym : ∀ j, (Equiv.swap a b * c).symm j = c.symm (Equiv.swap a b j) := by
    intro j; simp [Equiv.Perm.mul_def, Equiv.symm_swap]
  set rest := (Finset.univ.erase a).erase b with hrest
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
  have split : ∀ F : Fin n → ℂ, ∏ j, F j = F a * (F b * ∏ j ∈ rest, F j) := by
    intro F
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ a), ← Finset.mul_prod_erase _ F hb_mem]
  -- the remaining factors do not see the coordinate `a`
  set R : (Fin n → Fin d) → ℂ := fun x => ∏ j ∈ rest, G j (x j) (x (c.symm j)) with hR
  have hRupd : ∀ x v, R (Function.update x a v) = R x := by
    intro x v
    simp only [hR]
    apply Finset.prod_congr rfl
    intro j hj
    have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
    have hcj : c.symm j ≠ a := by
      intro h; apply hja; rw [← hca] at h; exact c.symm.injective h
    rw [Function.update_of_ne hja, Function.update_of_ne hcj]
  have hL : ∀ x : Fin n → Fin d, ∏ j, G j (x j) (x ((Equiv.swap a b * c).symm j)) =
      G a (x a) (x (c.symm b)) * (G b (x b) (x a) * R x) := by
    intro x
    rw [split]
    simp only [hsym, Equiv.swap_apply_left, Equiv.swap_apply_right, hca, hR]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
    rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
  have hRt : ∀ x : Fin n → Fin d,
      ∏ j, (Function.update (Function.update G b (G b * G a)) a E) j (x j) (x (c.symm j)) =
        E (x a) (x a) * ((G b * G a) (x b) (x (c.symm b)) * R x) := by
    intro x
    rw [split]
    simp only [Function.update_self, hca, hR]
    rw [Function.update_of_ne (Ne.symm hab), Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hja, Function.update_of_ne hjb]
  simp only [hL, hRt]
  -- insert the trace of `E` and swap the coordinate `a`
  have hE' : (∑ v : Fin d, E v v) = 1 := hE
  have lhs : (∑ x : Fin n → Fin d, G a (x a) (x (c.symm b)) * (G b (x b) (x a) * R x)) =
      ∑ p : (Fin n → Fin d) × Fin d, E p.2 p.2 * (G a (p.1 a) (p.1 (c.symm b)) * (G b (p.1 b) (p.1 a) * R p.1)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    rw [← Finset.sum_mul, hE', one_mul]
  have rhs : (∑ x : Fin n → Fin d, E (x a) (x a) * ((G b * G a) (x b) (x (c.symm b)) * R x)) =
      ∑ p : (Fin n → Fin d) × Fin d, E (p.1 a) (p.1 a) * (G b (p.1 b) p.2 * G a p.2 (p.1 (c.symm b)) * R p.1) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [lhs, rhs]
  let Φ : (Fin n → Fin d) × Fin d ≃ (Fin n → Fin d) × Fin d :=
    { toFun := fun p => (Function.update p.1 a p.2, p.1 a)
      invFun := fun p => (Function.update p.1 a p.2, p.1 a)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Equiv.sum_comp Φ]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Φ, Equiv.coe_fn_mk, Function.update_self, hRupd]
  rw [Function.update_of_ne (Ne.symm hab), Function.update_of_ne hcb]
  ring

/-- The trace of a cycle of powers of `A`, all other copies carrying a trace-one `τ`. -/
lemma cycle_claim (A τ : Matrix (Fin d) (Fin d) ℂ) (hτ : τ.trace = 1) :
    ∀ (l : List (Fin n)) (a : Fin n), (a :: l).Nodup → ∀ k : Fin n → ℕ,
      (kronFamily (fun j => if j ∈ a :: l then A ^ (k j) else τ) * permOp (a :: l).formPerm).trace =
        (A ^ ((a :: l).map k).sum).trace := by
  intro l
  induction l with
  | nil =>
    intro a _ k
    rw [List.formPerm_singleton, permOp_one, Matrix.mul_one, trace_kron]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    rw [Finset.prod_eq_one]
    · simp
    · intro j hj
      have hja : j ≠ a := (Finset.mem_erase.mp hj).1
      simp [hja, hτ]
  | cons b rest ih =>
    intro a hnd k
    have hab : a ≠ b := by
      intro h; subst h; simp at hnd
    have ha : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    have hnd' : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hb : b ∉ rest := (List.nodup_cons.mp hnd').1
    rw [List.formPerm_cons_cons, permOp_mul, ← Matrix.mul_assoc]
    have hc : (b :: rest).formPerm a = a := List.formPerm_apply_of_notMem ha
    rw [Matrix.mul_assoc, ← permOp_mul,
      swap_merge _ τ hτ a b hab _ hc]
    set k' := Function.update k b (k b + k a) with hk'
    have hG : Function.update (Function.update (fun j => if j ∈ a :: b :: rest then A ^ (k j) else τ) b
        ((fun j => if j ∈ a :: b :: rest then A ^ (k j) else τ) b *
          (fun j => if j ∈ a :: b :: rest then A ^ (k j) else τ) a)) a τ =
        fun j => if j ∈ b :: rest then A ^ (k' j) else τ := by
      funext j
      by_cases hja : j = a
      · subst hja
        rw [Function.update_self, if_neg ha]
      · rw [Function.update_of_ne hja]
        by_cases hjb : j = b
        · subst hjb
          rw [Function.update_self]
          simp only [List.mem_cons, true_or, or_true, if_true, hk', Function.update_self]
          rw [← pow_add]
        · rw [Function.update_of_ne hjb]
          have hmem : j ∈ a :: b :: rest ↔ j ∈ b :: rest := by
            simp [hja]
          simp only [hmem, hk', Function.update_of_ne hjb]
    rw [hG, ih b hnd' k']
    congr 2
    simp only [List.map_cons, List.sum_cons, hk', Function.update_self]
    have hrest : rest.map (Function.update k b (k b + k a)) = rest.map k := by
      apply List.map_congr_left
      intro j hj
      have : j ≠ b := fun h => hb (h ▸ hj)
      rw [Function.update_of_ne this]
    rw [hrest]
    ring

lemma pow_PtP (P τ : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (m : ℕ) :
    (P * τ * P) ^ (m + 1) = (P * τ) ^ (m + 1) * P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ (P * τ) (m + 1)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP2]

lemma trace_pow_PtP (P τ : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (m : ℕ) (hm : m ≠ 0) :
    ((P * τ * P) ^ m).trace = ((P * τ) ^ m).trace := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_PtP P τ hP2, Matrix.trace_mul_comm, pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2]

lemma term_trace (P τ : Matrix (Fin d) (Fin d) ℂ) (hτ : τ.trace = 1) {m : ℕ} (hm : m ≠ 0) (t : Fin m ↪ Fin n) :
    (term P (List.ofFn t) * QAlgorithms.piKron n τ).trace = ((P * τ) ^ m).trace := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hnd : (List.ofFn t).Nodup := List.nodup_ofFn.mpr t.injective
  rw [List.ofFn_succ] at hnd ⊢
  unfold term
  rw [piKron_eq, Matrix.mul_assoc, permOp_kron]
  rw [← Matrix.mul_assoc]
  unfold PS
  rw [kron_mul]
  have hfam : (fun j => (if j ∈ (t 0 :: List.ofFn fun i => t i.succ).toFinset then P else 1) * τ) =
      fun j => if j ∈ t 0 :: List.ofFn (fun i => t i.succ) then (P * τ) ^ ((fun _ => 1) j) else τ := by
    funext j
    by_cases h : j ∈ t 0 :: List.ofFn (fun i => t i.succ)
    · have h' : j ∈ (t 0 :: List.ofFn fun i => t i.succ).toFinset := List.mem_toFinset.mpr h
      rw [if_pos h', if_pos h, pow_one]
    · have h' : j ∉ (t 0 :: List.ofFn fun i => t i.succ).toFinset := fun h'' => h (List.mem_toFinset.mp h'')
      rw [if_neg h', if_neg h, Matrix.one_mul]
  rw [hfam, cycle_claim (P * τ) τ hτ _ (t 0) hnd (fun _ => 1)]
  congr 2
  simp only [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

theorem part4 (P : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (τ : Matrix (Fin d) (Fin d) ℂ)
    (hτ : τ.trace = 1) (m : ℕ) (hmn : m ≤ n) :
    (momentObs d n P m * QAlgorithms.piKron n τ).trace = ((P * τ * P) ^ m).trace := by
  by_cases hm : m = 0
  · subst hm
    unfold momentObs
    simp only [if_true, pow_zero]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, piKron_eq, trace_kron]
    simp [hτ, Matrix.trace_one]
  · rw [momentObs_eq P hP2 m hm, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
    simp only [term_trace P τ hτ hm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      trace_pow_PtP P τ hP2 m hm, smul_eq_mul, nsmul_eq_mul]
    have hne : ((n.descFactorial m : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr hmn).ne'
    field_simp

theorem part5 (P : Matrix (Fin d) (Fin d) ℂ) (hP2 : P * P = P) (τ : Matrix (Fin d) (Fin d) ℂ)
    (hτ : τ.trace = 1) (p : Polynomial ℝ) (hp : p.natDegree ≤ n) :
    (QAlgorithms.piKron n τ * Fobs d n P p).trace = (Polynomial.aeval (P * τ * P) p).trace := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.trace_sum]
  unfold Fobs
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := by
    have := Finset.mem_range.mp hm; omega
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, part4 P hP2 τ hτ m hmn,
    Matrix.trace_smul]
  simp [Complex.real_smul]

end MOAux

open MOAux OptimalSpectrum.Entangled in
/-- §7.1.2, Eqs. (38)–(39): the moment observables. -/
theorem solution (d n : ℕ) (Pbar : Matrix (Fin d) (Fin d) ℂ) (hP : Pbar.IsHermitian)
    (hP2 : Pbar * Pbar = Pbar) :
    (∀ m, m ≤ n → (momentObs d n Pbar m).IsHermitian) ∧
    (∀ m, m ≤ n → ∀ π : Equiv.Perm (Fin n),
      permOp π * momentObs d n Pbar m = momentObs d n Pbar m * permOp π) ∧
    (∀ m m', m ≤ n → m' ≤ n → Commute (momentObs d n Pbar m) (momentObs d n Pbar m')) ∧
    (∀ τ : Matrix (Fin d) (Fin d) ℂ, QAlgorithms.IsDensityMatrix τ → ∀ m, m ≤ n →
      Matrix.trace (momentObs d n Pbar m * QAlgorithms.piKron n τ) =
        Matrix.trace ((Pbar * τ * Pbar) ^ m)) ∧
    (∀ τ : Matrix (Fin d) (Fin d) ℂ, QAlgorithms.IsDensityMatrix τ → ∀ p : Polynomial ℝ,
      p.natDegree ≤ n →
      Matrix.trace (QAlgorithms.piKron n τ * Fobs d n Pbar p) =
        Matrix.trace (Polynomial.aeval (Pbar * τ * Pbar) p)) := by
  refine ⟨fun m _ => part1 Pbar hP hP2 m, fun m _ π => part2 Pbar hP2 m π,
    fun m m' _ _ => part3 Pbar hP2 m m', fun τ hτ m hm => part4 Pbar hP2 τ hτ.2 m hm,
    fun τ hτ p hp => part5 Pbar hP2 τ hτ.2 p hp⟩
