-- Prove2me | solution 1 for TransvCZAlmostGood.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:29:23.122335+00:00
-- url     : https://prove2.me/submissions/2e027b45-c234-4f8e-af46-072d2912c315

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid
import Theorems.hex_61.hex_36.Thm_TransvCZAlmostGood_lemma_4_6

set_option autoImplicit false

open Classical

namespace W3A17E

open Finset RandProdExp.TwoSided TransvCZAlmostGood

section LDsec

variable {F : Type} [Field F] {n : ℕ}

/-- every axis-parallel restriction of `g` is a polynomial of degree `≤ d j` in the evaluation
point `x j s`. -/
def LD (x : Fin 3 → Fin n → F) (g : (Fin 3 → Fin n) → F) (d : Fin 3 → ℕ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 3 → Fin n), ∃ P : Polynomial F, P.natDegree ≤ d j ∧
    ∀ s, g (Function.update y j s) = P.eval (x j s)

variable (x : Fin 3 → Fin n → F)

lemma LD.mono {g : (Fin 3 → Fin n) → F} {d d' : Fin 3 → ℕ} (h : LD x g d) (hd : ∀ j, d j ≤ d' j) :
    LD x g d' := fun j y => by
  obtain ⟨P, hP, hP'⟩ := h j y
  exact ⟨P, hP.trans (hd j), hP'⟩

lemma LD.add {g h : (Fin 3 → Fin n) → F} {d : Fin 3 → ℕ} (hg : LD x g d) (hh : LD x h d) :
    LD x (g + h) d := fun j y => by
  obtain ⟨P, hP, hP'⟩ := hg j y
  obtain ⟨Q, hQ, hQ'⟩ := hh j y
  exact ⟨P + Q, (Polynomial.natDegree_add_le _ _).trans (max_le hP hQ),
    fun s => by simp [hP', hQ']⟩

lemma LD.neg {g : (Fin 3 → Fin n) → F} {d : Fin 3 → ℕ} (hg : LD x g d) : LD x (-g) d :=
  fun j y => by
  obtain ⟨P, hP, hP'⟩ := hg j y
  exact ⟨-P, by rw [Polynomial.natDegree_neg]; exact hP, fun s => by simp [hP']⟩

lemma LD.sub {g h : (Fin 3 → Fin n) → F} {d : Fin 3 → ℕ} (hg : LD x g d) (hh : LD x h d) :
    LD x (g - h) d := by
  rw [sub_eq_add_neg]; exact hg.add x (hh.neg x)

lemma LD.smul {g : (Fin 3 → Fin n) → F} {d : Fin 3 → ℕ} (c : F) (hg : LD x g d) :
    LD x (c • g) d := fun j y => by
  obtain ⟨P, hP, hP'⟩ := hg j y
  exact ⟨Polynomial.C c * P, (Polynomial.natDegree_C_mul_le _ _).trans hP,
    fun s => by simp [hP']⟩

lemma LD.zero {d : Fin 3 → ℕ} : LD x (0 : (Fin 3 → Fin n) → F) d := fun j y =>
  ⟨0, by simp, fun s => by simp⟩

lemma LD.sum {ι : Type} (s : Finset ι) {g : ι → (Fin 3 → Fin n) → F} {d : Fin 3 → ℕ}
    (hg : ∀ i ∈ s, LD x (g i) d) : LD x (∑ i ∈ s, g i) d := by
  induction s using Finset.induction_on with
  | empty => simpa using LD.zero x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add x
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma LD.mul {g h : (Fin 3 → Fin n) → F} {d e : Fin 3 → ℕ} (hg : LD x g d) (hh : LD x h e) :
    LD x (g * h) (d + e) := fun j y => by
  obtain ⟨P, hP, hP'⟩ := hg j y
  obtain ⟨Q, hQ, hQ'⟩ := hh j y
  exact ⟨P * Q, (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hP hQ),
    fun s => by simp [hP', hQ']⟩

lemma LD.const (c : F) {d : Fin 3 → ℕ} : LD x (fun _ => c) d := fun j y =>
  ⟨Polynomial.C c, by simp, fun s => by simp⟩

/-- a function of one coordinate given by a polynomial. -/
lemma LD.uni (j : Fin 3) (P : Polynomial F) :
    LD x (fun y => P.eval (x j (y j))) (fun i => if i = j then P.natDegree else 0) := by
  intro i y
  by_cases hij : i = j
  · subst hij
    exact ⟨P, by simp, fun s => by simp⟩
  · refine ⟨Polynomial.C (P.eval (x j (y j))), by simp [hij], fun s => ?_⟩
    simp [Function.update_of_ne (Ne.symm hij)]

/-- Reed–Solomon codewords are evaluations of polynomials of degree `< m`. -/
lemma rs_poly {k m : ℕ} (hm : 0 < m) (v : Fin k → F) (w : Fin k → F) (hw : w ∈ rsCode v m) :
    ∃ P : Polynomial F, P.natDegree < m ∧ ∀ a, w a = P.eval (v a) := by
  unfold rsCode at hw
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, hc⟩ := hw
  refine ⟨∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ), ?_, fun a => ?_⟩
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := m - 1) ?_) ?_
    · intro j _
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.2; omega
    · omega
  · rw [← hc]
    simp [Polynomial.eval_finset_sum, Finset.sum_apply]

/-- evaluations of polynomials of degree `< m` are Reed–Solomon codewords. -/
lemma rs_eval_mem' {k m : ℕ} (v : Fin k → F) (P : Polynomial F) (hP : P.natDegree < m) :
    (fun a => P.eval (v a)) ∈ rsCode v m := by
  have h : (fun a => P.eval (v a)) = ∑ j : Fin m, P.coeff j • (fun a => v a ^ (j : ℕ)) := by
    funext a
    rw [Polynomial.eval_eq_sum_range' hP, Finset.sum_apply, Finset.sum_range (fun j =>
      P.coeff j * v a ^ j)]
    simp
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma LD.mem_tensorCode {m : ℕ} {g : (Fin 3 → Fin n) → F} (hm : 0 < m)
    (h : LD x g (fun _ => m - 1)) : g ∈ tensorCode (fun j => rsCode (x j) m) := by
  unfold tensorCode
  rw [Submodule.mem_iInf]
  intro j y
  obtain ⟨P, hP, hP'⟩ := h j y
  have hP2 : P.natDegree ≤ m - 1 := hP
  have : restrictLine g j y = fun s => P.eval (x j s) := by
    funext s; exact hP' s
  rw [this]
  exact rs_eval_mem' (x j) P (by omega)


lemma prod_update_eq' {t : ℕ} (y : Fin t → Fin n) (i : Fin t) (s : Fin n)
    (f : Fin t → Fin n → F) (e : Fin t → ℕ) :
    ∏ j, f j (Function.update y i s j) ^ e j =
      f i s ^ e i * ∏ j ∈ univ.erase i, f j (y j) ^ e j := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- restricting a tensor evaluation to an axis-parallel line gives a polynomial. -/
lemma tensorEval_update_poly {t d : ℕ} (w : Fin t → Fin n → F) (c : (Fin t → Fin d) → F)
    (a : Fin t → Fin n) (k : Fin t) :
    ∃ P : Polynomial F, P.natDegree ≤ d - 1 ∧
      ∀ s, tensorEval w c (Function.update a k s) = P.eval (w k s) := by
  refine ⟨∑ e : Fin t → Fin d, Polynomial.C (c e * ∏ j ∈ univ.erase k, w j (a j) ^ (e j : ℕ)) *
    Polynomial.X ^ (e k : ℕ), ?_, fun s => ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro e _
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := (e k).2; omega
  · simp only [tensorEval, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [prod_update_eq' a k s w (fun j => (e j : ℕ))]
    ring

lemma LD.tE3 {d : ℕ} (c : (Fin 3 → Fin d) → F) :
    LD x (fun a => TransvCZAlmostGood.tensorEval x c a) (fun _ => d - 1) := by
  intro j y
  exact tensorEval_update_poly x c y j

/-- the two coordinates other than `j`. -/
def emb (j : Fin 3) (y : Fin 3 → Fin n) : Fin 2 → Fin n := fun r => y (j.succAbove r)

/-- the evaluation maps of the two coordinates other than `j`. -/
def xs (j : Fin 3) : Fin 2 → Fin n → F := fun r => x (j.succAbove r)

lemma emb_update_self (j : Fin 3) (y : Fin 3 → Fin n) (s : Fin n) :
    emb j (Function.update y j s) = emb j y := by
  funext r; simp [emb, Function.update_of_ne (Fin.succAbove_ne j r)]

lemma emb_update_succAbove (j : Fin 3) (y : Fin 3 → Fin n) (r : Fin 2) (s : Fin n) :
    emb j (Function.update y (j.succAbove r) s) = Function.update (emb j y) r s := by
  funext r'
  simp only [emb]
  by_cases h : r' = r
  · subst h; simp
  · rw [Function.update_of_ne h,
      Function.update_of_ne (fun h' => h (Fin.succAbove_right_injective h'))]
    rfl

/-- a 2D tensor codeword in the coordinates other than `j`, viewed on the 3D grid. -/
lemma LD.tE2 (j : Fin 3) {d : ℕ} (c : (Fin 2 → Fin d) → F) :
    LD x (fun y => TransvCZAlmostGood.tensorEval (xs x j) c (emb j y))
      (fun k => if k = j then 0 else d - 1) := by
  intro k y
  by_cases hkj : k = j
  · subst hkj
    refine ⟨Polynomial.C (TransvCZAlmostGood.tensorEval (xs x k) c (emb k y)), by simp,
      fun s => ?_⟩
    simp [emb_update_self]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
    obtain ⟨P, hP, hP'⟩ := tensorEval_update_poly (xs x j) c (emb j y) r
    refine ⟨P, by simpa [hkj] using hP, fun s => ?_⟩
    simp only
    rw [emb_update_succAbove, hP']
    rfl


/-- restriction of `g` along direction `i` through `y` is a polynomial of degree `≤ d`. -/
def LDat (g : (Fin 3 → Fin n) → F) (i : Fin 3) (y : Fin 3 → Fin n) (d : ℕ) : Prop :=
  ∃ P : Polynomial F, P.natDegree ≤ d ∧ ∀ s, g (Function.update y i s) = P.eval (x i s)

lemma LDat.sub {g h : (Fin 3 → Fin n) → F} {i : Fin 3} {y : Fin 3 → Fin n} {d : ℕ}
    (hg : LDat x g i y d) (hh : LDat x h i y d) : LDat x (g - h) i y d := by
  obtain ⟨P, hP, hP'⟩ := hg
  obtain ⟨Q, hQ, hQ'⟩ := hh
  exact ⟨P - Q, (Polynomial.natDegree_sub_le _ _).trans (max_le hP hQ),
    fun s => by simp [hP', hQ']⟩

lemma LDat.add {g h : (Fin 3 → Fin n) → F} {i : Fin 3} {y : Fin 3 → Fin n} {d : ℕ}
    (hg : LDat x g i y d) (hh : LDat x h i y d) : LDat x (g + h) i y d := by
  obtain ⟨P, hP, hP'⟩ := hg
  obtain ⟨Q, hQ, hQ'⟩ := hh
  exact ⟨P + Q, (Polynomial.natDegree_add_le _ _).trans (max_le hP hQ),
    fun s => by simp [hP', hQ']⟩

lemma LDat.mono {g : (Fin 3 → Fin n) → F} {i : Fin 3} {y : Fin 3 → Fin n} {d d' : ℕ}
    (hg : LDat x g i y d) (h : d ≤ d') : LDat x g i y d' := by
  obtain ⟨P, hP, hP'⟩ := hg
  exact ⟨P, hP.trans h, hP'⟩

lemma LD_of_LDat {g : (Fin 3 → Fin n) → F} {d : Fin 3 → ℕ} (h : ∀ i y, LDat x g i y (d i)) :
    LD x g d := fun i y => h i y

end LDsec

section Dense

variable {F : Type} [Field F] {n : ℕ} (x : Fin 3 → Fin n → F)

/-- the dense indices `I_j` as a finset. -/
noncomputable def Idx (M : Set (Fin 3 → Fin n)) (j : Fin 3) : Finset (Fin n) :=
  univ.filter (fun a => a ∈ denseIdx j M)

/-- the Lagrange projection in direction `j` onto the dense hyperplanes. -/
noncomputable def Pij (M : Set (Fin 3 → Fin n)) (j : Fin 3) (g : (Fin 3 → Fin n) → F) :
    (Fin 3 → Fin n) → F := fun y =>
  ∑ a ∈ Idx M j, (Lagrange.basis (Idx M j) (x j) a).eval (x j (y j)) * g (Function.update y j a)

lemma lagrange_sum' (v : Fin n → F) (hv : Function.Injective v) (I : Finset (Fin n))
    (g : Fin n → F) (a' : Fin n) (ha' : a' ∈ I) :
    ∑ a ∈ I, (Lagrange.basis I v a).eval (v a') * g a = g a' := by
  rw [Finset.sum_eq_single a']
  · rw [Lagrange.eval_basis_self (hv.injOn) ha', one_mul]
  · intro a _ ha
    rw [Lagrange.eval_basis_of_ne ha ha', zero_mul]
  · intro h; exact absurd ha' h

lemma Pij_self (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 3 → Fin n)) (j : Fin 3)
    (g : (Fin 3 → Fin n) → F) (y : Fin 3 → Fin n) (hy : y j ∈ Idx M j) :
    Pij x M j g y = g y := by
  unfold Pij
  have := lagrange_sum' (x j) (hx j) (Idx M j) (fun a => g (Function.update y j a)) (y j) hy
  simpa using this

lemma Pij_vanish (M : Set (Fin 3 → Fin n)) (j k : Fin 3) (hjk : j ≠ k) (g : (Fin 3 → Fin n) → F)
    (hg : ∀ y, y k ∈ Idx M k → g y = 0) (y : Fin 3 → Fin n) (hy : y k ∈ Idx M k) :
    Pij x M j g y = 0 := by
  unfold Pij
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [hg _ (by rw [Function.update_of_ne (Ne.symm hjk)]; exact hy), mul_zero]

/-- along its own direction, `Pij j g` is a combination of the Lagrange basis. -/
lemma LDat_Pij_self (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 3 → Fin n)) (j : Fin 3)
    (g : (Fin 3 → Fin n) → F) (y : Fin 3 → Fin n) :
    LDat x (Pij x M j g) j y ((Idx M j).card - 1) := by
  refine ⟨∑ a ∈ Idx M j, Polynomial.C (g (Function.update y j a)) *
    Lagrange.basis (Idx M j) (x j) a, ?_, fun s => ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro a ha
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Lagrange.natDegree_basis (hx j).injOn ha]
  · simp only [Pij, Function.update_self, Function.update_idem, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

/-- along another direction, `Pij j g` inherits line degrees from the dense hyperplanes. -/
lemma LDat_Pij_other (M : Set (Fin 3 → Fin n)) (j i : Fin 3) (hij : i ≠ j)
    (g : (Fin 3 → Fin n) → F) (y : Fin 3 → Fin n) (d : ℕ)
    (hg : ∀ a ∈ Idx M j, LDat x g i (Function.update y j a) d) :
    LDat x (Pij x M j g) i y d := by
  choose! P hP hP' using hg
  refine ⟨∑ a ∈ Idx M j, Polynomial.C ((Lagrange.basis (Idx M j) (x j) a).eval (x j (y j))) *
    P a, ?_, fun s => ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro a ha
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hP a ha)
  · simp only [Pij, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (Ne.symm hij), ← hP' a ha s,
      Function.update_comm (Ne.symm hij)]


lemma axisLine_sub_of_dense (M : Set (Fin 3 → Fin n)) (k i : Fin 3) (hki : i ≠ k)
    (y : Fin 3 → Fin n) (hy : y k ∈ Idx M k) : axisLine i y ⊆ lineUnion M := by
  intro w hw
  have hk : w k = y k := hw k (Ne.symm hki)
  have := (Finset.mem_filter.1 hy).2
  exact this w hk

lemma LDat_f {m : ℕ} (hm : 0 < m) (M : Set (Fin 3 → Fin n)) (f : (Fin 3 → Fin n) → F)
    (hf : f ∈ localWords (lineUnion M) (fun j => rsCode (x j) m)) (i : Fin 3) (y : Fin 3 → Fin n)
    (h : axisLine i y ⊆ lineUnion M) : LDat x f i y (m - 1) := by
  obtain ⟨P, hP, hP'⟩ := rs_poly hm (x i) _ (hf.2 i y h)
  exact ⟨P, by omega, fun s => hP' s⟩

/-- the dense interpolation `F_dense` (4.84), written as `Π₀h₁ + Π₁h₂ + Π₂f`. -/
noncomputable def Fdense (M : Set (Fin 3 → Fin n)) (f : (Fin 3 → Fin n) → F) :
    (Fin 3 → Fin n) → F :=
  let h2 := f - Pij x M 2 f
  let h1 := h2 - Pij x M 1 h2
  Pij x M 0 h1 + Pij x M 1 h2 + Pij x M 2 f

lemma Fdense_eq (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 3 → Fin n))
    (f : (Fin 3 → Fin n) → F) (y : Fin 3 → Fin n) (hy : ∃ k, y k ∈ Idx M k) :
    Fdense x M f y = f y := by
  set h2 := f - Pij x M 2 f with hh2
  set h1 := h2 - Pij x M 1 h2 with hh1
  have e : f - Fdense x M f = h1 - Pij x M 0 h1 := by
    funext z; simp only [Fdense, hh1, hh2, Pi.sub_apply, Pi.add_apply]; ring
  have v2 : ∀ z, z 2 ∈ Idx M 2 → h2 z = 0 := by
    intro z hz; simp [hh2, Pij_self x hx M 2 f z hz]
  have v21 : ∀ z, z 2 ∈ Idx M 2 → Pij x M 1 h2 z = 0 :=
    Pij_vanish x M 1 2 (by decide) h2 v2
  have u1 : ∀ z, z 2 ∈ Idx M 2 → h1 z = 0 := by
    intro z hz; simp [hh1, v2 z hz, v21 z hz]
  have u2 : ∀ z, z 1 ∈ Idx M 1 → h1 z = 0 := by
    intro z hz; simp [hh1, Pij_self x hx M 1 h2 z hz]
  have hD : (h1 - Pij x M 0 h1) y = 0 := by
    obtain ⟨k, hk⟩ := hy
    have f3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    simp only [Pi.sub_apply]
    rcases f3 with rfl | rfl | rfl
    · rw [Pij_self x hx M 0 h1 y hk, sub_self]
    · rw [u2 y hk, Pij_vanish x M 0 1 (by decide) h1 u2 y hk, sub_self]
    · rw [u1 y hk, Pij_vanish x M 0 2 (by decide) h1 u1 y hk, sub_self]
  have := congrFun e y
  rw [Pi.sub_apply, hD] at this
  exact (sub_eq_zero.1 this).symm

lemma Fdense_LD {m : ℕ} (hm : 0 < m) (hx : ∀ j, Function.Injective (x j))
    (M : Set (Fin 3 → Fin n)) (f : (Fin 3 → Fin n) → F)
    (hf : f ∈ localWords (lineUnion M) (fun j => rsCode (x j) m))
    (hI : ∀ j, (Idx M j).card ≤ m) : LD x (Fdense x M f) (fun _ => m - 1) := by
  set h2 := f - Pij x M 2 f with hh2
  set h1 := h2 - Pij x M 1 h2 with hh1
  have hdense : ∀ (k i : Fin 3), i ≠ k → ∀ y, y k ∈ Idx M k → LDat x f i y (m - 1) :=
    fun k i hki y hy => LDat_f x hm M f hf i y (axisLine_sub_of_dense M k i hki y hy)
  have hself : ∀ (j : Fin 3) (g : (Fin 3 → Fin n) → F) y, LDat x (Pij x M j g) j y (m - 1) :=
    fun j g y => (LDat_Pij_self x hx M j g y).mono x (by have := hI j; omega)
  have hP2 : ∀ i y, LDat x (Pij x M 2 f) i y (m - 1) := by
    intro i y
    by_cases hi : i = 2
    · subst hi; exact hself 2 f y
    · exact LDat_Pij_other x M 2 i hi f y (m - 1) fun a ha =>
        hdense 2 i hi _ (by simpa using ha)
  have hh2d : ∀ (k i : Fin 3), i ≠ k → ∀ y, y k ∈ Idx M k → LDat x h2 i y (m - 1) :=
    fun k i hki y hy => (hdense k i hki y hy).sub x (hP2 i y)
  have hP1 : ∀ i y, LDat x (Pij x M 1 h2) i y (m - 1) := by
    intro i y
    by_cases hi : i = 1
    · subst hi; exact hself 1 h2 y
    · exact LDat_Pij_other x M 1 i hi h2 y (m - 1) fun a ha =>
        hh2d 1 i hi _ (by simpa using ha)
  have hh1d : ∀ (k i : Fin 3), i ≠ k → ∀ y, y k ∈ Idx M k → LDat x h1 i y (m - 1) :=
    fun k i hki y hy => (hh2d k i hki y hy).sub x (hP1 i y)
  have hP0 : ∀ i y, LDat x (Pij x M 0 h1) i y (m - 1) := by
    intro i y
    by_cases hi : i = 0
    · subst hi; exact hself 0 h1 y
    · exact LDat_Pij_other x M 0 i hi h1 y (m - 1) fun a ha =>
        hh1d 0 i hi _ (by simpa using ha)
  intro i y
  exact ((hP0 i y).add x (hP1 i y)).add x (hP2 i y)

end Dense

section PolyAux

variable {F : Type} [Field F] {n : ℕ}

/-- the dense factor `∏_{a ∈ I} (X - v a)`. -/
noncomputable def DF (v : Fin n → F) (I : Finset (Fin n)) : Polynomial F :=
  ∏ a ∈ I, (Polynomial.X - Polynomial.C (v a))

lemma DF_monic (v : Fin n → F) (I : Finset (Fin n)) : (DF v I).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _

lemma DF_natDegree (v : Fin n → F) (I : Finset (Fin n)) : (DF v I).natDegree = I.card := by
  unfold DF
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
  simp

lemma DF_eval_ne (v : Fin n → F) (hv : Function.Injective v) (I : Finset (Fin n)) (s : Fin n)
    (hs : s ∉ I) : (DF v I).eval (v s) ≠ 0 := by
  unfold DF
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun a ha => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => hs (hv h ▸ ha)

lemma DF_eval_mem (v : Fin n → F) (I : Finset (Fin n)) (s : Fin n) (hs : s ∈ I) :
    (DF v I).eval (v s) = 0 := by
  unfold DF
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hs (by simp)

lemma DF_dvd (v : Fin n → F) (hv : Function.Injective v) (I : Finset (Fin n)) (P : Polynomial F)
    (hP : ∀ a ∈ I, P.eval (v a) = 0) : DF v I ∣ P :=
  Finset.prod_dvd_of_coprime (fun a _ b _ h => Polynomial.pairwise_coprime_X_sub_C hv h)
    (fun a ha => Polynomial.dvd_iff_isRoot.2 (hP a ha))

/-- factor a line polynomial vanishing on the dense positions. -/
lemma exists_factor (v : Fin n → F) (hv : Function.Injective v) (I : Finset (Fin n))
    (P : Polynomial F) (d : ℕ) (hPd : P.natDegree ≤ d) (hP : ∀ a ∈ I, P.eval (v a) = 0) :
    ∃ Q : Polynomial F, P = DF v I * Q ∧ Q.natDegree ≤ d - I.card := by
  obtain ⟨Q, hQ⟩ := DF_dvd v hv I P hP
  refine ⟨Q, hQ, ?_⟩
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have h1 : P.natDegree = I.card + Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul (DF_monic v I).ne_zero hQ0, DF_natDegree]
  omega

/-- the high part of `Q`: coefficients with index in `[lo, hi]`. -/
noncomputable def hiPart (Q : Polynomial F) (lo hi : ℕ) : Polynomial F :=
  ∑ i ∈ Finset.Icc lo hi, Polynomial.C (Q.coeff i) * Polynomial.X ^ i

lemma natDegree_sub_hiPart (Q : Polynomial F) (lo hi : ℕ) (hQ : Q.natDegree ≤ hi) :
    (Q - hiPart Q lo hi).natDegree ≤ lo - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi'
  rw [Polynomial.coeff_sub]
  simp only [hiPart, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hih : i ≤ hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exfalso; exact h (Finset.mem_Icc.2 ⟨by omega, hih⟩)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
    · simp
    · intro b hb
      have := (Finset.mem_Icc.1 hb).2
      simp [show i ≠ b by omega]

lemma eval_hiPart (Q : Polynomial F) (lo hi : ℕ) (t : F) :
    (hiPart Q lo hi).eval t = ∑ i ∈ Finset.Icc lo hi, Q.coeff i * t ^ i := by
  simp [hiPart, Polynomial.eval_finset_sum]

end PolyAux

section Struct

variable {n : ℕ}

lemma emb_insertNth (j : Fin 3) (a : Fin n) (q : Fin 2 → Fin n) :
    emb j (Fin.insertNth j a q) = q := by
  funext r; simp [emb, Fin.insertNth_apply_succAbove]

lemma insertNth_emb (j : Fin 3) (y : Fin 3 → Fin n) : Fin.insertNth j (y j) (emb j y) = y :=
  Fin.insertNth_self_removeNth j y

lemma mem_axisLine_iff_emb (j : Fin 3) (y w : Fin 3 → Fin n) :
    w ∈ axisLine j y ↔ emb j w = emb j y := by
  constructor
  · intro hw; funext r; exact hw _ (Fin.succAbove_ne j r)
  · intro h k hk
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
    exact congrFun h r

lemma axisLine_sub_iff (M : Set (Fin 3 → Fin n)) (j : Fin 3) (y : Fin 3 → Fin n) :
    axisLine j y ⊆ M ↔ emb j y ∈ sectionalGraph j M := by
  constructor
  · intro h a
    exact h ((mem_axisLine_iff_emb j y _).2 (emb_insertNth j a _))
  · intro h w hw
    rw [← insertNth_emb j w, (mem_axisLine_iff_emb j y w).1 hw]
    exact h (w j)

lemma lineUnion_sub (M : Set (Fin 3 → Fin n)) : lineUnion M ⊆ M := by
  intro y hy
  simp only [lineUnion, Set.mem_iUnion] at hy
  obtain ⟨j, z, hjz, hyz⟩ := hy
  exact hjz hyz

lemma mem_lineUnion_of (M : Set (Fin 3 → Fin n)) (j : Fin 3) (y : Fin 3 → Fin n)
    (h : axisLine j y ⊆ M) : y ∈ lineUnion M := by
  simp only [lineUnion, Set.mem_iUnion]
  exact ⟨j, y, h, fun k _ => rfl⟩

/-- the sparse `j`-lines, as points of the sectional graph. -/
noncomputable def Sp (M : Set (Fin 3 → Fin n)) (j : Fin 3) : Finset (Fin 2 → Fin n) :=
  univ.filter (fun q => q ∈ sectionalGraph j M ∧ ∀ r, q r ∉ Idx M (j.succAbove r))

lemma Sp_sparse (M : Set (Fin 3 → Fin n)) (j : Fin 3) (q : Fin 2 → Fin n) (hq : q ∈ Sp M j) :
    q ∈ sparsePart (sectionalGraph j M) := by
  obtain ⟨hqG, hqI⟩ := (Finset.mem_filter.1 hq).2
  refine ⟨hqG, fun hL => ?_⟩
  simp only [lineUnion, Set.mem_iUnion] at hL
  obtain ⟨r, w, hrw, hqw⟩ := hL
  have hr' : ∃ r', r' ≠ r := ⟨r + 1, by omega⟩
  obtain ⟨r', hr'⟩ := hr'
  apply hqI r'
  simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y hy
  apply mem_lineUnion_of M j y
  rw [axisLine_sub_iff]
  apply hrw
  intro k hk
  have hk' : k = r' := by omega
  subst hk'
  rw [← hqw k hk]
  exact hy

lemma emb_mem_of_dense (M : Set (Fin 3 → Fin n)) (j k : Fin 3) (hkj : k ≠ j) (y : Fin 3 → Fin n)
    (hy : y k ∈ Idx M k) : emb j y ∈ sectionalGraph j M := by
  rw [← axisLine_sub_iff]
  exact (axisLine_sub_of_dense M k j (Ne.symm hkj) y hy).trans (lineUnion_sub M)

lemma emb_not_Sp_of_dense (M : Set (Fin 3 → Fin n)) (j k : Fin 3) (hkj : k ≠ j)
    (y : Fin 3 → Fin n) (hy : y k ∈ Idx M k) : emb j y ∉ Sp M j := by
  intro h
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
  exact (Finset.mem_filter.1 h).2.2 r hy

lemma dense_iff_of_Sp (M : Set (Fin 3 → Fin n)) (j : Fin 3) (y : Fin 3 → Fin n)
    (hy : emb j y ∈ Sp M j) : (∃ k, y k ∈ Idx M k) ↔ y j ∈ Idx M j := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hkj : k = j
    · subst hkj; exact hk
    · exact absurd hy (emb_not_Sp_of_dense M j k hkj y hk)
  · intro h; exact ⟨j, h⟩

end Struct

section Peel

variable {F : Type} [Field F] {n : ℕ} (x : Fin 3 → Fin n → F)

lemma l42_xs {m : ℕ} (hs : Lemma45Sets x m) (m' : ℕ) (hm' : m' ≤ m) (j : Fin 3) :
    Lemma42Prop (xs x j) m' := by
  have h := (hs m' hm').2 (j.succAbove 0) (j.succAbove 1)
    (Fin.strictMono_succAbove j (by decide))
  have e : xs x j = ![x (j.succAbove 0), x (j.succAbove 1)] := by
    funext r; fin_cases r <;> rfl
  rw [e]; exact h

/-- the peeling polynomial for direction `j` (4.92). -/
lemma exists_peel (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 3 → Fin n)) (j : Fin 3)
    (m₂ : ℕ) (hψ : ∀ q ∈ Sp M j, PointInterp (xs x j) m₂ (sectionalGraph j M) q)
    (Qp : (Fin 2 → Fin n) → Polynomial F) (lo hi : ℕ) :
    ∃ Fp : (Fin 3 → Fin n) → F,
      LD x Fp (fun k => if k = j then (Idx M j).card + hi else m₂ - 1) ∧
      (∀ y, emb j y ∈ Sp M j →
        Fp y = (DF (x j) (Idx M j) * hiPart (Qp (emb j y)) lo hi).eval (x j (y j))) ∧
      (∀ y, (∃ k, y k ∈ Idx M k) → Fp y = 0) := by
  choose! c hc0 hc1 using hψ
  set ψ : (Fin 2 → Fin n) → (Fin 2 → Fin n) → F :=
    fun q w => TransvCZAlmostGood.tensorEval (xs x j) (c q) w with hψdef
  set Li : ℕ → (Fin 2 → Fin n) → F := fun i w =>
    ∑ q ∈ Sp M j, ((Qp q).coeff i / ψ q q) * ψ q w with hLi
  set D := DF (x j) (Idx M j) with hD
  refine ⟨fun y => ∑ i ∈ Finset.Icc lo hi, (D * Polynomial.X ^ i).eval (x j (y j)) *
    Li i (emb j y), ?_, ?_, ?_⟩
  · -- line degrees
    have hsum : (fun y => ∑ i ∈ Finset.Icc lo hi, (D * Polynomial.X ^ i).eval (x j (y j)) *
        Li i (emb j y)) = ∑ i ∈ Finset.Icc lo hi, ((fun y => (D * Polynomial.X ^ i).eval
          (x j (y j))) * (fun y => Li i (emb j y))) := by
      funext y; simp [Finset.sum_apply]
    rw [hsum]
    apply LD.sum
    intro i hi'
    have h1 := LD.uni x j (D * Polynomial.X ^ i)
    have h2 : LD x (fun y => Li i (emb j y)) (fun k => if k = j then 0 else m₂ - 1) := by
      have : (fun y => Li i (emb j y)) = ∑ q ∈ Sp M j, ((Qp q).coeff i / ψ q q) •
          (fun y => TransvCZAlmostGood.tensorEval (xs x j) (c q) (emb j y)) := by
        funext y; simp [hLi, hψdef, Finset.sum_apply]
      rw [this]
      exact LD.sum x _ fun q _ => LD.smul x _ (LD.tE2 x j (c q))
    refine (h1.mul x h2).mono x fun k => ?_
    have hdeg : (D * Polynomial.X ^ i).natDegree ≤ (Idx M j).card + hi := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [hD, DF_natDegree, Polynomial.natDegree_X_pow]
      have := (Finset.mem_Icc.1 hi').2; omega
    by_cases hk : k = j
    · simp only [Pi.add_apply, hk, if_true]; omega
    · simp [hk]
  · -- on sparse j-lines
    intro y hy
    have hG : emb j y ∈ sectionalGraph j M := (Finset.mem_filter.1 hy).2.1
    have hL : ∀ i, Li i (emb j y) = (Qp (emb j y)).coeff i := by
      intro i
      simp only [hLi]
      rw [Finset.sum_eq_single (emb j y)]
      · rw [div_mul_cancel₀ _ (hc0 _ hy)]
      · intro q hq hne
        rw [show ψ q (emb j y) = 0 from hc1 q hq _ hG (Ne.symm hne), mul_zero]
      · intro h; exact absurd hy h
    simp only [hL]
    rw [Polynomial.eval_mul, eval_hiPart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  · -- on the dense part
    intro y hy
    obtain ⟨k, hk⟩ := hy
    by_cases hkj : k = j
    · subst hkj
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.eval_mul, hD, DF_eval_mem _ _ _ hk, zero_mul, zero_mul]
    · have hG := emb_mem_of_dense M j k hkj y hk
      have hnS := emb_not_Sp_of_dense M j k hkj y hk
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Li i (emb j y) = 0 := by
        simp only [hLi]
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [show ψ q (emb j y) = 0 from hc1 q hq _ hG (fun h => hnS (h ▸ hq)), mul_zero]
      rw [this, mul_zero]

end Peel

section Cross

variable {n : ℕ}

lemma axisLine_eq_of_mem (j : Fin 3) (y p : Fin 3 → Fin n) (hp : p ∈ axisLine j y) :
    axisLine j y = axisLine j p := by
  ext w
  rw [mem_axisLine_iff_emb, mem_axisLine_iff_emb, (mem_axisLine_iff_emb j y p).1 hp]

lemma mem_densePart_iff (M : Set (Fin 3 → Fin n)) (y : Fin 3 → Fin n) :
    y ∈ densePart M ↔ ∃ k, y k ∈ Idx M k := by
  simp [densePart, Idx]

/-- cross points are not in dense position. -/
lemma cross_not_dense (M : Set (Fin 3 → Fin n)) (p : Fin 3 → Fin n) (hp : p ∈ crossPart M)
    (k : Fin 3) : p k ∉ Idx M k := by
  intro hk
  obtain ⟨j₁, j₂, x₁, x₂, h₁, h₂, hne, hp₁, hp₂⟩ := hp
  have key : ∀ j y, IsSparseLine M j y → p ∈ axisLine j y → j = k := by
    intro j y hs hpy
    by_contra hjk
    apply hs.2
    intro w hw
    rw [mem_densePart_iff]
    refine ⟨k, ?_⟩
    rw [hw k (Ne.symm hjk), ← hpy k (Ne.symm hjk)]
    exact hk
  have e1 := key j₁ x₁ h₁ hp₁
  have e2 := key j₂ x₂ h₂ hp₂
  subst e1; subst e2
  exact hne ((axisLine_eq_of_mem _ _ _ hp₁).trans (axisLine_eq_of_mem _ _ _ hp₂).symm)

/-- in a non-dense plane, few lines of a direction are full. -/
lemma few_full (ε : ℝ) (M : Set (Fin 3 → Fin n)) (hM : EpsClosed ε M) (j k l : Fin 3)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (p : Fin 3 → Fin n) (hpl : p l ∉ Idx M l) :
    ((univ.filter (fun s => axisLine k (Function.update p j s) ⊆ M)).card : ℝ) < ε * n := by
  have : ∃ w : Fin 3 → Fin n, w l = p l ∧ w ∉ lineUnion M := by
    by_contra h
    push Not at h
    apply hpl
    simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and, denseIdx, Set.mem_setOf_eq]
    exact fun w hw => h w hw
  obtain ⟨w, hwl, hwL⟩ := this
  have hnot : ¬ axisLine j w ⊆ M := fun h => hwL (mem_lineUnion_of M j w h)
  have hlt := (hM j w).resolve_left hnot
  set A := univ.filter (fun s => axisLine k (Function.update p j s) ⊆ M)
  have hinj : Set.InjOn (fun s => Function.update w j s) (↑A : Set (Fin n)) := by
    intro s _ s' _ h
    have := congrFun h j
    simpa using this
  have hmaps : Set.MapsTo (fun s => Function.update w j s) (↑A : Set (Fin n))
      (M ∩ axisLine j w) := by
    intro s hs
    have hs' := (Finset.mem_filter.1 hs).2
    show Function.update w j s ∈ M ∩ axisLine j w
    refine ⟨hs' ?_, ?_⟩
    · intro i hik
      by_cases hij : i = j
      · subst hij; simp
      · have hil : i = l := by omega
        subst hil
        rw [Function.update_of_ne hij, Function.update_of_ne hij, hwl]
    · intro i hij
      rw [Function.update_of_ne hij]
  have h1 := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h1
  calc (A.card : ℝ) ≤ ((M ∩ axisLine j w).ncard : ℝ) := by exact_mod_cast h1
    _ < ε * n := hlt

/-- cross points are sparse points of the cross part. -/
lemma cross_sparse (ε : ℝ) (hε2 : ε ≤ 1 / 2) (M : Set (Fin 3 → Fin n)) (hM : EpsClosed ε M)
    (p : Fin 3 → Fin n) (hp : p ∈ crossPart M) : p ∈ sparsePart (crossPart M) := by
  refine ⟨hp, fun hL => ?_⟩
  simp only [lineUnion, Set.mem_iUnion] at hL
  obtain ⟨j, w, hjw, hpw⟩ := hL
  have hall : ∀ s, Function.update p j s ∈ crossPart M := by
    intro s
    apply hjw
    intro i hij
    rw [Function.update_of_ne hij]
    exact hpw i hij
  -- the two other directions
  obtain ⟨k, l, hjk, hjl, hkl, hcov⟩ : ∃ k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      ∀ i, i ≠ j → i = k ∨ i = l := by
    fin_cases j
    · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
  have hdir : ∀ s, axisLine k (Function.update p j s) ⊆ M ∨
      axisLine l (Function.update p j s) ⊆ M := by
    intro s
    obtain ⟨j₁, j₂, x₁, x₂, h₁, h₂, hne, hp₁, hp₂⟩ := hall s
    have hdj : j₁ ≠ j ∨ j₂ ≠ j := by
      by_contra h
      push Not at h
      obtain ⟨e1, e2⟩ := h
      subst e1; subst e2
      exact hne ((axisLine_eq_of_mem _ _ _ hp₁).trans (axisLine_eq_of_mem _ _ _ hp₂).symm)
    rcases hdj with hd | hd
    · have hfull : axisLine j₁ (Function.update p j s) ⊆ M := by
        rw [← axisLine_eq_of_mem _ _ _ hp₁]; exact h₁.1
      rcases hcov j₁ hd with rfl | rfl
      · exact Or.inl hfull
      · exact Or.inr hfull
    · have hfull : axisLine j₂ (Function.update p j s) ⊆ M := by
        rw [← axisLine_eq_of_mem _ _ _ hp₂]; exact h₂.1
      rcases hcov j₂ hd with rfl | rfl
      · exact Or.inl hfull
      · exact Or.inr hfull
  have hk := few_full ε M hM j k l hjk hjl hkl p (cross_not_dense M p hp l)
  have hl := few_full ε M hM j l k hjl hjk (Ne.symm hkl) p (cross_not_dense M p hp k)
  have hunion : (univ : Finset (Fin n)) ⊆
      univ.filter (fun s => axisLine k (Function.update p j s) ⊆ M) ∪
        univ.filter (fun s => axisLine l (Function.update p j s) ⊆ M) := by
    intro s _
    rcases hdir s with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hc := (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have hc' : (n : ℝ) ≤ ((univ.filter (fun s => axisLine k (Function.update p j s) ⊆ M)).card : ℝ) +
      ((univ.filter (fun s => axisLine l (Function.update p j s) ⊆ M)).card : ℝ) := by
    exact_mod_cast hc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

end Cross

section CrossInterp

variable {F : Type} [Field F] {n : ℕ} (x : Fin 3 → Fin n → F)

/-- the product of the three dense factors. -/
noncomputable def D3 (M : Set (Fin 3 → Fin n)) (y : Fin 3 → Fin n) : F :=
  (DF (x 0) (Idx M 0)).eval (x 0 (y 0)) * (DF (x 1) (Idx M 1)).eval (x 1 (y 1)) *
    (DF (x 2) (Idx M 2)).eval (x 2 (y 2))

lemma D3_LD (M : Set (Fin 3 → Fin n)) : LD x (D3 x M) (fun k => (Idx M k).card) := by
  have h := ((LD.uni x 0 (DF (x 0) (Idx M 0))).mul x (LD.uni x 1 (DF (x 1) (Idx M 1)))).mul x
    (LD.uni x 2 (DF (x 2) (Idx M 2)))
  refine (show D3 x M = _ from rfl) ▸ h.mono x fun k => ?_
  simp only [Pi.add_apply, DF_natDegree]
  fin_cases k <;> simp

lemma D3_zero (M : Set (Fin 3 → Fin n)) (y : Fin 3 → Fin n) (hy : ∃ k, y k ∈ Idx M k) :
    D3 x M y = 0 := by
  obtain ⟨k, hk⟩ := hy
  unfold D3
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
  · rw [DF_eval_mem _ _ _ hk]; ring
  · rw [DF_eval_mem _ _ _ hk]; ring
  · rw [DF_eval_mem _ _ _ hk]; ring

lemma D3_ne (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 3 → Fin n)) (y : Fin 3 → Fin n)
    (hy : ∀ k, y k ∉ Idx M k) : D3 x M y ≠ 0 := by
  unfold D3
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact DF_eval_ne _ (hx 0) _ _ (hy 0)
  · exact DF_eval_ne _ (hx 1) _ _ (hy 1)
  · exact DF_eval_ne _ (hx 2) _ _ (hy 2)

/-- the cross-point correction `F_cross` (4.98), multiplied by the dense factors. -/
lemma exists_cross (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 3 → Fin n)) (m₃ : ℕ)
    (hΞ : ∀ p ∈ crossPart M, PointInterp x m₃ (crossPart M) p) (r2 : (Fin 3 → Fin n) → F) :
    ∃ Fc : (Fin 3 → Fin n) → F,
      LD x Fc (fun k => (m₃ - 1) + (Idx M k).card) ∧
      (∀ p ∈ crossPart M, Fc p = r2 p) ∧
      (∀ y, (∃ k, y k ∈ Idx M k) → Fc y = 0) := by
  choose! c hc0 hc1 using hΞ
  set K := (Set.toFinite (crossPart M)).toFinset with hK
  set Ξ : (Fin 3 → Fin n) → (Fin 3 → Fin n) → F :=
    fun p y => TransvCZAlmostGood.tensorEval x (c p) y with hΞdef
  refine ⟨fun y => ∑ p ∈ K, (r2 p / (Ξ p p * D3 x M p)) * (Ξ p y * D3 x M y), ?_, ?_, ?_⟩
  · have : (fun y => ∑ p ∈ K, (r2 p / (Ξ p p * D3 x M p)) * (Ξ p y * D3 x M y)) =
        ∑ p ∈ K, (r2 p / (Ξ p p * D3 x M p)) •
          ((fun y => TransvCZAlmostGood.tensorEval x (c p) y) * D3 x M) := by
      funext y; simp [hΞdef, Finset.sum_apply]
    rw [this]
    refine LD.sum x _ fun p _ => LD.smul x _ ?_
    exact (LD.mul x (LD.tE3 x (c p)) (D3_LD x M)).mono x fun k => le_refl _
  · intro p' hp'
    have hp'K : p' ∈ K := by simpa [hK] using hp'
    simp only
    rw [Finset.sum_eq_single p']
    · have h1 : Ξ p' p' ≠ 0 := hc0 p' hp'
      have h2 : D3 x M p' ≠ 0 := D3_ne x hx M p' (cross_not_dense M p' hp')
      field_simp
    · intro p hp hne
      have hpK : p ∈ crossPart M := by simpa [hK] using hp
      rw [show Ξ p p' = 0 from hc1 p hpK p' hp' (Ne.symm hne), zero_mul, mul_zero]
    · intro h; exact absurd hp'K h
  · intro y hy
    simp only
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [D3_zero x M y hy, mul_zero, mul_zero]

end CrossInterp

section Theta

variable {F : Type} [Field F] {n : ℕ}

lemma axisLine_eq_of_mem' {t : ℕ} (j : Fin t) (y p : Fin t → Fin n) (hp : p ∈ axisLine j y) :
    axisLine j y = axisLine j p := by
  ext w
  constructor
  · intro hw k hk; rw [hw k hk, hp k hk]
  · intro hw k hk; rw [hw k hk, ← hp k hk]

lemma axisLine_eq_range {t : ℕ} (j : Fin t) (p : Fin t → Fin n) :
    axisLine j p = Set.range (fun s => Function.update p j s) := by
  ext v
  constructor
  · intro hv
    refine ⟨v j, ?_⟩
    funext i
    show Function.update p j (v j) i = v i
    by_cases hij : i = j
    · subst hij; simp
    · rw [Function.update_of_ne hij]; exact (hv i hij).symm
  · rintro ⟨s, rfl⟩ i hij
    show Function.update p j s i = p i
    rw [Function.update_of_ne hij]

lemma ncard_axisLine {t : ℕ} (j : Fin t) (p : Fin t → Fin n) : (axisLine j p).ncard = n := by
  rw [axisLine_eq_range, Set.ncard_range_of_injective (Function.update_injective p j)]
  simp

/-- the multiplier `f̃` of (4.106): `1` on the row `w a = c0`, `0` on the points of `S` off it. -/
lemma exists_theta (u : Fin 2 → Fin n → F) (m₄ : ℕ) (hL : Lemma42Prop u m₄) (ε : ℝ) (hε : 0 < ε)
    (hn : ε * n + 1 ≤ n) (ε₄ : ℝ) (hε₄ : ε * n + 1 ≤ ε₄ * n) (hcond : Cond421 ε₄ n m₄)
    (S : Finset (Fin 2 → Fin n))
    (hS : ∀ r w, (((↑S : Set (Fin 2 → Fin n)) ∩ axisLine r w).ncard : ℝ) < ε * n)
    (a : Fin 2) (c0 : Fin n) :
    ∃ (ι : Finset (Fin 2 → Fin n)) (κ : (Fin 2 → Fin n) → F)
      (c : (Fin 2 → Fin n) → (Fin 2 → Fin m₄) → F),
      (∀ w, w a = c0 → 1 - ∑ p ∈ ι, κ p * TransvCZAlmostGood.tensorEval u (c p) w = 1) ∧
      (∀ w ∈ S, w a ≠ c0 → 1 - ∑ p ∈ ι, κ p * TransvCZAlmostGood.tensorEval u (c p) w = 0) := by
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num at hn
    · exact_mod_cast h
  set T : Set (Fin 2 → Fin n) := ↑S ∪ {w | w a = c0} with hT
  have hbound : ∀ r w, ¬ (r ≠ a ∧ w a = c0) → ((T ∩ axisLine r w).ncard : ℝ) < ε * n + 1 := by
    intro r w hrw
    by_cases hra : r = a
    · subst hra
      have hsub : T ∩ axisLine r w ⊆ ((↑S : Set (Fin 2 → Fin n)) ∩ axisLine r w) ∪
          {Function.update w r c0} := by
        rintro v ⟨hvT, hvl⟩
        rcases hvT with hvS | hvR
        · exact Or.inl ⟨hvS, hvl⟩
        · right
          simp only [Set.mem_singleton_iff]
          funext i
          by_cases hi : i = r
          · subst hi; simpa using hvR
          · rw [Function.update_of_ne hi]; exact hvl i hi
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := Set.ncard_union_le ((↑S : Set (Fin 2 → Fin n)) ∩ axisLine r w)
        {Function.update w r c0}
      rw [Set.ncard_singleton] at h2
      have h3 : ((T ∩ axisLine r w).ncard : ℝ) ≤
          (((↑S : Set (Fin 2 → Fin n)) ∩ axisLine r w).ncard : ℝ) + 1 := by
        exact_mod_cast h1.trans h2
      linarith [hS r w]
    · have hwa : w a ≠ c0 := fun h => hrw ⟨hra, h⟩
      have heq : T ∩ axisLine r w = (↑S : Set (Fin 2 → Fin n)) ∩ axisLine r w := by
        ext v
        constructor
        · rintro ⟨hvT, hvl⟩
          rcases hvT with hvS | hvR
          · exact ⟨hvS, hvl⟩
          · exfalso; apply hwa
            have := hvl a (Ne.symm hra)
            simp only [Set.mem_setOf_eq] at hvR
            rw [← this, hvR]
        · rintro ⟨hvS, hvl⟩; exact ⟨Or.inl hvS, hvl⟩
      rw [heq]; linarith [hS r w]
  have hclosed : EpsClosed ε₄ T := by
    intro r w
    by_cases hrw : r ≠ a ∧ w a = c0
    · left
      intro v hv
      right
      simp only [Set.mem_setOf_eq]
      rw [hv a (Ne.symm hrw.1), hrw.2]
    · right
      have := hbound r w hrw
      linarith
  have hsparse : ∀ p ∈ S, p a ≠ c0 → p ∈ sparsePart T := by
    intro p hp hpa
    refine ⟨Or.inl hp, fun hL => ?_⟩
    simp only [lineUnion, Set.mem_iUnion] at hL
    obtain ⟨r, w, hrw, hpw⟩ := hL
    rw [axisLine_eq_of_mem' r w p hpw] at hrw
    have hfull : T ∩ axisLine r p = axisLine r p := Set.inter_eq_right.2 hrw
    have hnot : ¬ (r ≠ a ∧ p a = c0) := fun h => hpa h.2
    have := hbound r p hnot
    rw [hfull, ncard_axisLine] at this
    linarith
  have hPI : ∀ p ∈ S.filter (fun p => p a ≠ c0), PointInterp u m₄ T p := by
    intro p hp
    obtain ⟨hpS, hpa⟩ := Finset.mem_filter.1 hp
    exact hL ε₄ hcond T hclosed p (hsparse p hpS hpa)
  choose! c hc0 hc1 using hPI
  refine ⟨S.filter (fun p => p a ≠ c0),
    fun p => 1 / TransvCZAlmostGood.tensorEval u (c p) p, c, ?_, ?_⟩
  · intro w hw
    rw [Finset.sum_eq_zero, sub_zero]
    intro p hp
    have hwT : w ∈ T := Or.inr hw
    have hne : w ≠ p := fun h => (Finset.mem_filter.1 hp).2 (h ▸ hw)
    rw [hc1 p hp w hwT hne, mul_zero]
  · intro w hwS hwa
    have hwF : w ∈ S.filter (fun p => p a ≠ c0) := Finset.mem_filter.2 ⟨hwS, hwa⟩
    rw [Finset.sum_eq_single w]
    · show 1 - 1 / TransvCZAlmostGood.tensorEval u (c w) w *
        TransvCZAlmostGood.tensorEval u (c w) w = 0
      rw [one_div_mul_cancel (hc0 w hwF), sub_self]
    · intro p hp hne
      rw [hc1 p hp w (Or.inl hwS) (Ne.symm hne), mul_zero]
    · intro h; exact absurd hwF h

end Theta

section Theta3

variable {F : Type} [Field F] {n : ℕ} (x : Fin 3 → Fin n → F)

lemma Sp_line_count (ε : ℝ) (hε : 0 < ε) (M : Set (Fin 3 → Fin n)) (k : Fin 3)
    (hG : EpsClosed ε (sectionalGraph k M)) (r : Fin 2) (w : Fin 2 → Fin n) :
    (((↑(Sp M k) : Set (Fin 2 → Fin n)) ∩ axisLine r w).ncard : ℝ) < ε * n := by
  have hn : 0 < n := Fin.pos (w 0)
  by_cases h : ∃ q ∈ Sp M k, q ∈ axisLine r w
  · obtain ⟨q, hq, hqw⟩ := h
    have hnot : ¬ axisLine r w ⊆ sectionalGraph k M := by
      intro hsub
      apply (Sp_sparse M k q hq).2
      simp only [lineUnion, Set.mem_iUnion]
      exact ⟨r, w, hsub, hqw⟩
    have hlt := (hG r w).resolve_left hnot
    have hsub : (↑(Sp M k) : Set (Fin 2 → Fin n)) ∩ axisLine r w ⊆
        sectionalGraph k M ∩ axisLine r w := by
      rintro v ⟨hv, hvl⟩
      exact ⟨(Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2.1, hvl⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    calc _ ≤ ((sectionalGraph k M ∩ axisLine r w).ncard : ℝ) := by exact_mod_cast this
      _ < ε * n := hlt
  · push Not at h
    have : (↑(Sp M k) : Set (Fin 2 → Fin n)) ∩ axisLine r w = ∅ := by
      ext v; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨hv, hvl⟩ => h v hv hvl
    rw [this, Set.ncard_empty]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Nat.cast_zero]; positivity

/-- the 3D multiplier: `1` on the plane `y l = c0`, `0` on sparse `k`-lines off it. -/
lemma exists_theta3 (M : Set (Fin 3 → Fin n)) (k : Fin 3) (m₄ : ℕ) (hL : Lemma42Prop (xs x k) m₄)
    (ε : ℝ) (hε : 0 < ε) (hn : ε * n + 1 ≤ n) (ε₄ : ℝ) (hε₄ : ε * n + 1 ≤ ε₄ * n)
    (hcond : Cond421 ε₄ n m₄)
    (hG : EpsClosed ε (sectionalGraph k M)) (l : Fin 3) (hkl : l ≠ k) (c0 : Fin n) :
    ∃ Θ : (Fin 3 → Fin n) → F,
      LD x Θ (fun i => if i = k then 0 else m₄ - 1) ∧
      (∀ y, y l = c0 → Θ y = 1) ∧
      (∀ y, emb k y ∈ Sp M k → y l ≠ c0 → Θ y = 0) := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hkl
  obtain ⟨ι, κ, c, h1, h2⟩ := exists_theta (xs x k) m₄ hL ε hε hn ε₄ hε₄ hcond (Sp M k)
    (fun r w => Sp_line_count ε hε M k hG r w) a c0
  refine ⟨fun y => 1 - ∑ p ∈ ι, κ p * TransvCZAlmostGood.tensorEval (xs x k) (c p) (emb k y),
    ?_, ?_, ?_⟩
  · have : (fun y => 1 - ∑ p ∈ ι, κ p * TransvCZAlmostGood.tensorEval (xs x k) (c p) (emb k y)) =
        (fun _ => (1 : F)) - ∑ p ∈ ι, κ p •
          (fun y => TransvCZAlmostGood.tensorEval (xs x k) (c p) (emb k y)) := by
      funext y; simp [Finset.sum_apply]
    rw [this]
    exact (LD.const x 1).sub x (LD.sum x _ fun p _ => LD.smul x _ (LD.tE2 x k (c p)))
  · intro y hy
    exact h1 (emb k y) (by simp only [emb]; rw [ha]; exact hy)
  · intro y hyS hy
    exact h2 (emb k y) hyS (by simp only [emb]; rw [ha]; exact hy)

end Theta3

section SparseAux

variable {n : ℕ}

lemma dir_cases (j : Fin 3) (r r' : Fin 2) :
    (j.succAbove r).succAbove r' = j ∨ (j.succAbove r).succAbove r' = j.succAbove (r + 1) := by
  revert j r r'; decide

lemma succAbove_add_one_ne (j : Fin 3) (r : Fin 2) : j.succAbove (r + 1) ≠ j.succAbove r := by
  revert j r; decide

lemma exists_nondense (M : Set (Fin 3 → Fin n)) (j : Fin 3) (q : Fin 2 → Fin n)
    (hq : q ∈ Sp M j) : ∃ b, b ∉ Idx M j := by
  by_contra h
  push Not at h
  apply (Finset.mem_filter.1 hq).2.2 0
  simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and, denseIdx, Set.mem_setOf_eq]
  intro y _
  have := (Finset.mem_filter.1 (h (y j))).2
  exact this y rfl

lemma line_not_dense (M : Set (Fin 3 → Fin n)) (j : Fin 3) (q : Fin 2 → Fin n)
    (hq : q ∈ Sp M j) (z : Fin 3 → Fin n) (hz : emb j z = q) :
    ¬ axisLine j z ⊆ densePart M := by
  obtain ⟨b, hb⟩ := exists_nondense M j q hq
  intro hsub
  have hmem : Fin.insertNth j b q ∈ axisLine j z := by
    rw [mem_axisLine_iff_emb, emb_insertNth, hz]
  have hd := (mem_densePart_iff M _).1 (hsub hmem)
  obtain ⟨k, hk⟩ := hd
  by_cases hkj : k = j
  · subst hkj; simp at hk; exact hb hk
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
    rw [Fin.insertNth_apply_succAbove] at hk
    exact (Finset.mem_filter.1 hq).2.2 r hk

lemma lines_ne (hn : 2 ≤ n) (i j : Fin 3) (hij : i ≠ j) (z y : Fin 3 → Fin n) :
    axisLine j z ≠ axisLine i y := by
  intro h
  obtain ⟨s, hs⟩ : ∃ s : Fin n, s ≠ z j := by
    by_cases h0 : z j = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 e.symm⟩
  have h1 : Function.update z j s ∈ axisLine j z := by
    intro k hk; rw [Function.update_of_ne hk]
  have h2 : z ∈ axisLine j z := fun k _ => rfl
  rw [h] at h1 h2
  have e1 := h1 j (Ne.symm hij)
  have e2 := h2 j (Ne.symm hij)
  simp at e1
  exact hs (e1.trans e2.symm)

lemma Sp_full (M : Set (Fin 3 → Fin n)) (j : Fin 3) (y : Fin 3 → Fin n) (hy : emb j y ∈ Sp M j) :
    axisLine j y ⊆ M :=
  (axisLine_sub_iff M j y).2 (Finset.mem_filter.1 hy).2.1

lemma cross_of_two (hn : 2 ≤ n) (M : Set (Fin 3 → Fin n)) (j i : Fin 3) (hij : i ≠ j)
    (z y : Fin 3 → Fin n) (hz : emb j z ∈ Sp M j) (hzy : z ∈ axisLine i y)
    (hyM : axisLine i y ⊆ M) (hyd : ¬ axisLine i y ⊆ densePart M) : z ∈ crossPart M :=
  ⟨j, i, z, y, ⟨Sp_full M j z hz, line_not_dense M j _ hz z rfl⟩, ⟨hyM, hyd⟩,
    lines_ne hn i j hij z y, fun k _ => rfl, hzy⟩

end SparseAux

lemma dir_cases2 (j : Fin 3) (r : Fin 2) (k : Fin 3) (hk : k ≠ j.succAbove r) :
    k = j ∨ k = j.succAbove (r + 1) := by
  revert j r k; decide

section SparseMain

variable {F : Type} [Field F] {n : ℕ} (x : Fin 3 → Fin n → F)

/-- the sparse part `F_sparse` (4.107): interpolate the remaining line data on the sparse lines. -/
lemma exists_sparse (M : Set (Fin 3 → Fin n)) (ε : ℝ) (hε : 0 < ε) (hn : ε * n + 1 ≤ n)
    (m₂ m₄ dg : ℕ)
    (hG : ∀ j, ∀ q ∈ Sp M j, PointInterp (xs x j) m₂ (sectionalGraph j M) q)
    (hL4 : ∀ k, Lemma42Prop (xs x k) m₄) (ε₄ : ℝ) (hε₄ : ε * n + 1 ≤ ε₄ * n)
    (hc4 : Cond421 ε₄ n m₄)
    (hGc : ∀ k, EpsClosed ε (sectionalGraph k M))
    (r3 : (Fin 3 → Fin n) → F)
    (hr3d : ∀ y, (∃ k, y k ∈ Idx M k) → r3 y = 0)
    (hr3c : ∀ y ∈ crossPart M, r3 y = 0)
    (hr3l : ∀ j y, emb j y ∈ Sp M j → LDat x r3 j y dg) :
    ∃ Fs : (Fin 3 → Fin n) → F,
      LD x Fs (fun _ => max (dg + 2 * (m₄ - 1)) ((m₂ - 1) + 2 * (m₄ - 1))) ∧
      ∀ y ∈ lineUnion M, Fs y = r3 y := by
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with h | h
    · exfalso
      interval_cases n
      · norm_num at hn
      · norm_num at hn; linarith
    · exact h
  have hg : ∀ j, ∀ q ∈ Sp M j, ∃ g : Polynomial F, g.natDegree ≤ dg ∧
      ∀ y, emb j y = q → r3 y = g.eval (x j (y j)) := by
    intro j q hq
    obtain ⟨P, hP, hP'⟩ := hr3l j (Fin.insertNth j (q 0) q) (by rw [emb_insertNth]; exact hq)
    refine ⟨P, hP, fun y hy => ?_⟩
    have hyl : y = Function.update (Fin.insertNth j (q 0) q) j (y j) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij]
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
        rw [Fin.insertNth_apply_succAbove, ← hy]; rfl
    rw [hyl, hP']; simp
  choose! g hgdeg hgeq using hg
  choose! c2 hc20 hc21 using hG
  have hΘ : ∀ (j : Fin 3) (q : Fin 2 → Fin n) (r : Fin 2), ∃ Θ : (Fin 3 → Fin n) → F,
      LD x Θ (fun i => if i = j.succAbove r then 0 else m₄ - 1) ∧
      (∀ y, y (j.succAbove (r + 1)) = q (r + 1) → Θ y = 1) ∧
      (∀ y, emb (j.succAbove r) y ∈ Sp M (j.succAbove r) →
        y (j.succAbove (r + 1)) ≠ q (r + 1) → Θ y = 0) :=
    fun j q r => exists_theta3 x M (j.succAbove r) m₄ (hL4 _) ε hε hn ε₄ hε₄ hc4 (hGc _)
      (j.succAbove (r + 1)) (succAbove_add_one_ne j r) (q (r + 1))
  choose Θ hΘLD hΘ1 hΘ0 using hΘ
  set ψ : Fin 3 → (Fin 2 → Fin n) → (Fin 2 → Fin n) → F :=
    fun j q w => TransvCZAlmostGood.tensorEval (xs x j) (c2 j q) w with hψ
  set Q : Fin 3 → (Fin 2 → Fin n) → (Fin 3 → Fin n) → F := fun j q y =>
    (g j q).eval (x j (y j)) * (ψ j q (emb j y) / ψ j q q) * Θ j q 0 y * Θ j q 1 y with hQ
  have hE : ∀ j, ∀ q ∈ Sp M j, ∀ y, emb j y = q → Q j q y = r3 y := by
    intro j q hq y hy
    have h0 : Θ j q 0 y = 1 := hΘ1 j q 0 y (congrFun hy _)
    have h1 : Θ j q 1 y = 1 := hΘ1 j q 1 y (congrFun hy _)
    simp only [hQ, h0, h1, hy, mul_one]
    rw [div_self (hc20 j q hq), mul_one, hgeq j q hq y hy]
  have hV : ∀ j, ∀ q ∈ Sp M j, ∀ y ∈ lineUnion M, emb j y ≠ q → Q j q y = 0 := by
    intro j q hq y hyL hne
    simp only [lineUnion, Set.mem_iUnion] at hyL
    obtain ⟨i, w, hiw, hyw⟩ := hyL
    have hfull : axisLine i y ⊆ M := by rw [← axisLine_eq_of_mem i w y hyw]; exact hiw
    have hz : r3 (Fin.insertNth j (y j) q) = 0 → Q j q y = 0 := by
      intro h
      have : (g j q).eval (x j (y j)) = 0 := by
        rw [← h, hgeq j q hq _ (emb_insertNth j (y j) q), Fin.insertNth_apply_same]
      simp [hQ, this]
    have hψ0 : emb j y ∈ sectionalGraph j M → Q j q y = 0 := by
      intro hG'
      have : ψ j q (emb j y) = 0 := hc21 j q hq (emb j y) hG' hne
      simp [hQ, this]
    by_cases hij : i = j
    · subst hij; exact hψ0 ((axisLine_sub_iff M i y).1 hfull)
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hij
      subst hr
      by_cases hl : y (j.succAbove (r + 1)) = q (r + 1)
      · have hzi : Fin.insertNth j (y j) q ∈ axisLine (j.succAbove r) y := by
          intro k hk
          rcases dir_cases2 j r k hk with rfl | rfl
          · rw [Fin.insertNth_apply_same]
          · rw [Fin.insertNth_apply_succAbove, hl]
        apply hz
        by_cases hd : axisLine (j.succAbove r) y ⊆ densePart M
        · exact hr3d _ ((mem_densePart_iff M _).1 (hd hzi))
        · exact hr3c _ (cross_of_two hn2 M j (j.succAbove r) (Fin.succAbove_ne j r) _ y
            (by rw [emb_insertNth]; exact hq) hzi hfull hd)
      · by_cases hS : emb (j.succAbove r) y ∈ Sp M (j.succAbove r)
        · have h0 : Θ j q r y = 0 := hΘ0 j q r y hS hl
          rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
          · simp [hQ, h0]
          · simp [hQ, h0]
        · have hG' : emb (j.succAbove r) y ∈ sectionalGraph (j.succAbove r) M :=
            (axisLine_sub_iff M _ y).1 hfull
          have : ∃ r', (emb (j.succAbove r) y) r' ∈ Idx M ((j.succAbove r).succAbove r') := by
            by_contra h
            push Not at h
            exact hS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hG', h⟩)
          obtain ⟨r', hr'⟩ := this
          simp only [emb] at hr'
          rcases dir_cases j r r' with h1 | h1
          · rw [h1] at hr'
            apply hz
            apply hr3d
            exact ⟨j, by rw [Fin.insertNth_apply_same]; exact hr'⟩
          · rw [h1] at hr'
            exact hψ0 (emb_mem_of_dense M j _ (Fin.succAbove_ne j (r + 1)) y hr')
  refine ⟨fun y => ∑ j, ∑ q ∈ Sp M j, Q j q y, ?_, ?_⟩
  · have hfun : (fun y => ∑ j, ∑ q ∈ Sp M j, Q j q y) = ∑ j, ∑ q ∈ Sp M j, Q j q := by
      funext y; simp [Finset.sum_apply]
    rw [hfun]
    refine LD.sum x _ fun j _ => LD.sum x _ fun q hq => ?_
    have hQf : Q j q = (fun y => (g j q).eval (x j (y j))) *
        ((1 / ψ j q q) • fun y => TransvCZAlmostGood.tensorEval (xs x j) (c2 j q) (emb j y)) *
        Θ j q 0 * Θ j q 1 := by
      funext y; simp only [hQ, hψ, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hQf]
    refine ((((LD.uni x j (g j q)).mul x (LD.smul x _ (LD.tE2 x j (c2 j q)))).mul x
      (hΘLD j q 0)).mul x (hΘLD j q 1)).mono x fun i => ?_
    simp only [Pi.add_apply]
    have hgd := hgdeg j q hq
    have t1 : (if i = j.succAbove 0 then 0 else m₄ - 1) ≤ m₄ - 1 := by split_ifs <;> omega
    have t2 : (if i = j.succAbove 1 then 0 else m₄ - 1) ≤ m₄ - 1 := by split_ifs <;> omega
    by_cases hij : i = j
    · simp only [hij, if_true, if_false] at t1 t2 ⊢
      omega
    · simp only [hij, if_false] at t1 t2 ⊢
      omega
  · intro y hyL
    have hcol : ∀ j, ∑ q ∈ Sp M j, Q j q y = if emb j y ∈ Sp M j then r3 y else 0 := by
      intro j
      split_ifs with hS
      · rw [Finset.sum_eq_single (emb j y)]
        · exact hE j _ hS y rfl
        · intro q hq hne; exact hV j q hq y hyL (Ne.symm hne)
        · intro h; exact absurd hS h
      · refine Finset.sum_eq_zero fun q hq => hV j q hq y hyL fun h => hS (h ▸ hq)
    simp only [hcol]
    by_cases h0 : r3 y = 0
    · simp [h0]
    · -- exactly one sparse line through `y`
      have hex : ∃ j, emb j y ∈ Sp M j := by
        by_contra h
        push Not at h
        apply h0
        simp only [lineUnion, Set.mem_iUnion] at hyL
        obtain ⟨i, w, hiw, hyw⟩ := hyL
        have hfull : axisLine i y ⊆ M := by rw [← axisLine_eq_of_mem i w y hyw]; exact hiw
        have hG' := (axisLine_sub_iff M i y).1 hfull
        have : ∃ r', (emb i y) r' ∈ Idx M (i.succAbove r') := by
          by_contra h'
          push Not at h'
          exact h i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hG', h'⟩)
        obtain ⟨r', hr'⟩ := this
        exact hr3d y ⟨_, hr'⟩
      obtain ⟨j, hj⟩ := hex
      rw [Finset.sum_eq_single j]
      · rw [if_pos hj]
      · intro j' _ hj'
        rw [if_neg]
        intro hS'
        apply h0
        exact hr3c y (cross_of_two hn2 M j j' hj' y y hj (fun k _ => rfl) (Sp_full M j' y hS')
          (line_not_dense M j' _ hS' y rfl))
      · intro h; exact absurd (Finset.mem_univ j) h

end SparseMain

section Main

variable {F : Type} [Field F] {n : ℕ} (x : Fin 3 → Fin n → F)

lemma LDat.sum {ι : Type} (s : Finset ι) {g : ι → (Fin 3 → Fin n) → F} {j : Fin 3}
    {y : Fin 3 → Fin n} {d : ℕ} (hg : ∀ i ∈ s, LDat x (g i) j y d) :
    LDat x (∑ i ∈ s, g i) j y d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun s => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add x
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma card_Idx_lt (ε : ℝ) (M : Set (Fin 3 → Fin n)) (hM : EpsClosed ε M)
    (hL : lineUnion M ≠ Set.univ) (j : Fin 3) : ((Idx M j).card : ℝ) < ε * n := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ lineUnion M := by
    by_contra h; push Not at h; exact hL (Set.eq_univ_of_forall h)
  have hnot : ¬ axisLine j z ⊆ M := fun h => hz (mem_lineUnion_of M j z h)
  have hlt := (hM j z).resolve_left hnot
  have hinj : Set.InjOn (fun a => Function.update z j a) (↑(Idx M j) : Set (Fin n)) := by
    intro a _ a' _ h
    have := congrFun h j
    simpa using this
  have hmaps : Set.MapsTo (fun a => Function.update z j a) (↑(Idx M j) : Set (Fin n))
      (M ∩ axisLine j z) := by
    intro a ha
    show Function.update z j a ∈ M ∩ axisLine j z
    refine ⟨lineUnion_sub M ((Finset.mem_filter.1 ha).2 _ (by simp)), fun k hk => ?_⟩
    rw [Function.update_of_ne hk]
  have h1 := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h1
  calc ((Idx M j).card : ℝ) ≤ ((M ∩ axisLine j z).ncard : ℝ) := by exact_mod_cast h1
    _ < ε * n := hlt

lemma tensor_of_univ {m : ℕ} (M : Set (Fin 3 → Fin n)) (f : (Fin 3 → Fin n) → F)
    (hf : f ∈ localWords (lineUnion M) (fun j => rsCode (x j) m)) (hL : lineUnion M = Set.univ) :
    f ∈ tensorCode (fun j => rsCode (x j) m) := by
  unfold tensorCode
  rw [Submodule.mem_iInf]
  intro j y
  exact hf.2 j y (by rw [hL]; exact Set.subset_univ _)


/-- Lemma 4.7 with abstract degree parameters. -/
lemma main_ext (hx : ∀ j, Function.Injective (x j)) (M : Set (Fin 3 → Fin n)) (ε : ℝ)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hM : EpsClosed ε M) (hn : ε * n + 1 ≤ n)
    (m m₂ m₃ m₄ Imax : ℕ) (hm : 0 < m) (hs : Lemma45Sets x m)
    (hm₂ : m₂ ≤ m) (hc2 : Cond421 ε n m₂) (hm₃ : m₃ ≤ m) (hc3 : Cond449 (2 * ε) n m₃)
    (hm₄ : m₄ ≤ m) (ε₄ : ℝ) (hε₄ : ε * n + 1 ≤ ε₄ * n) (hc4 : Cond421 ε₄ n m₄)
    (hImax : ε * n ≤ Imax) (hIm : Imax ≤ m - 1)
    (hB1 : (m₃ - 1) + Imax + 2 * (m₄ - 1) ≤ m - 1) (hB2 : (m₂ - 1) + 2 * (m₄ - 1) ≤ m - 1)
    (f : (Fin 3 → Fin n) → F) (hf : f ∈ localWords (lineUnion M) (fun j => rsCode (x j) m)) :
    ∃ c ∈ tensorCode (fun j => rsCode (x j) m), ∀ y ∈ lineUnion M, c y = f y := by
  by_cases hLu : lineUnion M = Set.univ
  · exact ⟨f, tensor_of_univ x M f hf hLu, fun y _ => rfl⟩
  have hI : ∀ j, (Idx M j).card ≤ Imax := by
    intro j
    have h1 := card_Idx_lt ε M hM hLu j
    have : ((Idx M j).card : ℝ) < Imax := lt_of_lt_of_le h1 hImax
    exact_mod_cast this.le
  have h46 := lemma_4_6 n ε hε M hM
  have hGc : ∀ j, EpsClosed ε (sectionalGraph j M) := h46.2.2.1
  have hKc : EpsClosed (2 * ε) (crossPart M) := h46.2.2.2.1
  set r := f - Fdense x M f with hr
  have hFdLD := Fdense_LD x hm hx M f hf (fun j => (hI j).trans (by omega))
  have hrd : ∀ y, (∃ k, y k ∈ Idx M k) → r y = 0 := by
    intro y hy
    simp only [hr, Pi.sub_apply, Fdense_eq x hx M f y hy, sub_self]
  have hPq : ∀ j, ∀ q ∈ Sp M j, ∃ Q : Polynomial F, Q.natDegree ≤ (m - 1) - (Idx M j).card ∧
      ∀ y, emb j y = q → r y = (DF (x j) (Idx M j) * Q).eval (x j (y j)) := by
    intro j q hq
    set y0 : Fin 3 → Fin n := Fin.insertNth j (q 0) q with hy0d
    have hy0 : emb j y0 = q := emb_insertNth j (q 0) q
    have hfullM : axisLine j y0 ⊆ M := Sp_full M j y0 (by rw [hy0]; exact hq)
    have hfull : axisLine j y0 ⊆ lineUnion M := by
      intro w hw
      apply mem_lineUnion_of M j w
      rw [← axisLine_eq_of_mem j y0 w hw]; exact hfullM
    obtain ⟨P, hP, hP'⟩ := (LDat_f x hm M f hf j y0 hfull).sub x (hFdLD j y0)
    have hvan : ∀ a ∈ Idx M j, P.eval (x j a) = 0 := by
      intro a ha
      rw [← hP' a]
      exact hrd _ ⟨j, by simp only [Function.update_self]; exact ha⟩
    obtain ⟨Q, hPQ, hQ⟩ := exists_factor (x j) (hx j) (Idx M j) P (m - 1) hP hvan
    refine ⟨Q, hQ, fun y hy => ?_⟩
    have hyl : y = Function.update y0 j (y j) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij]
        obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hij
        rw [hy0d, Fin.insertNth_apply_succAbove, ← hy]; rfl
    rw [← hPQ, hyl]
    have := hP' (y j)
    simp only [Pi.sub_apply] at this
    simp only [hr, Pi.sub_apply]
    rw [this]
    simp
  choose! Qp hQpdeg hQpeq using hPq
  have hψ : ∀ j, ∀ q ∈ Sp M j, PointInterp (xs x j) m₂ (sectionalGraph j M) q :=
    fun j q hq => l42_xs x hs m₂ hm₂ j ε hc2 _ (hGc j) q (Sp_sparse M j q hq)
  have hpeel := fun j => exists_peel x hx M j m₂ (hψ j) (Qp j) 0 (m - 1 - (Idx M j).card)
  choose Fp hFpLD hFpSp hFpd using hpeel
  set r2 := r - ∑ j, Fp j with hr2
  have hΞ : ∀ p ∈ crossPart M, PointInterp x m₃ (crossPart M) p :=
    fun p hp => (hs m₃ hm₃).1 (2 * ε) hc3 _ hKc p (cross_sparse ε hε2 M hM p hp)
  obtain ⟨Fc, hFcLD, hFcK, hFcd⟩ := exists_cross x hx M m₃ hΞ r2
  set r3 := r2 - Fc with hr3
  set dg := max (max Imax (m₂ - 1)) ((m₃ - 1) + Imax) with hdg
  have hr3l : ∀ j y, emb j y ∈ Sp M j → LDat x r3 j y dg := by
    intro j y hy
    have h1 : LDat x (r - Fp j) j y Imax := by
      refine ⟨DF (x j) (Idx M j) * (Qp j (emb j y) -
        hiPart (Qp j (emb j y)) 0 (m - 1 - (Idx M j).card)), ?_, fun s => ?_⟩
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [DF_natDegree]
        have := natDegree_sub_hiPart (Qp j (emb j y)) 0 (m - 1 - (Idx M j).card)
          (hQpdeg j _ hy)
        have := hI j
        omega
      · have he : emb j (Function.update y j s) = emb j y := emb_update_self j y s
        simp only [Pi.sub_apply]
        rw [hQpeq j _ hy _ he, hFpSp j _ (by rw [he]; exact hy), he]
        simp only [Function.update_self, Polynomial.eval_mul, Polynomial.eval_sub]
        ring
    have h2 : LDat x (∑ j' ∈ univ.erase j, Fp j') j y (m₂ - 1) := by
      refine LDat.sum x _ fun j' hj' => ?_
      have hne : j ≠ j' := Ne.symm (Finset.ne_of_mem_erase hj')
      obtain ⟨P, hP, hP'⟩ := hFpLD j' j y
      exact ⟨P, by simpa [hne] using hP, hP'⟩
    have h3 : LDat x Fc j y ((m₃ - 1) + Imax) := by
      obtain ⟨P, hP, hP'⟩ := hFcLD j y
      have hP2 : P.natDegree ≤ (m₃ - 1) + (Idx M j).card := hP
      exact ⟨P, hP2.trans (by have := hI j; omega), hP'⟩
    have hsplit : r3 = (r - Fp j) - ∑ j' ∈ univ.erase j, Fp j' - Fc := by
      rw [hr3, hr2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      abel
    rw [hsplit]
    exact ((h1.mono x (by omega)).sub x (h2.mono x (by omega))).sub x (h3.mono x (by omega))
  have hr3d : ∀ y, (∃ k, y k ∈ Idx M k) → r3 y = 0 := by
    intro y hy
    simp only [hr3, hr2, Pi.sub_apply, Finset.sum_apply, hrd y hy, hFcd y hy, hFpd _ y hy,
      Finset.sum_const_zero, sub_zero]
  have hr3c : ∀ y ∈ crossPart M, r3 y = 0 := by
    intro y hy
    simp only [hr3, Pi.sub_apply, hFcK y hy, sub_self]
  obtain ⟨Fs, hFsLD, hFsL⟩ := exists_sparse x M ε hε hn m₂ m₄ dg hψ
    (fun k => l42_xs x hs m₄ hm₄ k) ε₄ hε₄ hc4 hGc r3 hr3d hr3c hr3l
  refine ⟨Fdense x M f + ∑ j, Fp j + Fc + Fs, ?_, ?_⟩
  · apply LD.mem_tensorCode x hm
    refine ((hFdLD.add x ?_).add x ?_).add x ?_
    · refine LD.sum x _ fun j _ => (hFpLD j).mono x fun k => ?_
      have := hI j
      split_ifs <;> omega
    · refine hFcLD.mono x fun k => ?_
      have := hI k
      omega
    · refine hFsLD.mono x fun k => ?_
      simp only [hdg]
      omega
  · intro y hyL
    have := hFsL y hyL
    simp only [Pi.add_apply, this, hr3, hr2, hr, Pi.sub_apply, Finset.sum_apply]
    ring

end Main

section Arith

/-- left side of (4.21). -/
noncomputable def A421 (ε : ℝ) (n : ℕ) : ℤ :=
  (⌈ε * n⌉ - 1) + ⌈Real.sqrt (2 * ε) * n⌉ + ⌈ε * n⌉

/-- left side of (4.49). -/
noncomputable def A449 (ε : ℝ) (n : ℕ) : ℤ :=
  2 * (⌈ε * n⌉ + ⌈Real.sqrt (2 * ε) * n⌉) + ⌈(6 * ε) ^ ((1 : ℝ) / 3) * n⌉ +
    2 * ((⌈ε * n⌉ - 1) + ⌈Real.sqrt (2 * ε) * n⌉ + ⌈ε * n⌉)

lemma A421_nonneg (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 0 < n) : 0 ≤ A421 ε n := by
  unfold A421
  have h1 : 0 < ⌈ε * n⌉ := Int.ceil_pos.2 (by positivity)
  have h2 : 0 ≤ ⌈Real.sqrt (2 * ε) * n⌉ := Int.ceil_nonneg (by positivity)
  omega

lemma A449_nonneg (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 0 < n) : 0 ≤ A449 ε n := by
  unfold A449
  have h1 : 0 < ⌈ε * n⌉ := Int.ceil_pos.2 (by positivity)
  have h2 : 0 ≤ ⌈Real.sqrt (2 * ε) * n⌉ := Int.ceil_nonneg (by positivity)
  have h3 : 0 ≤ ⌈(6 * ε) ^ ((1 : ℝ) / 3) * n⌉ := Int.ceil_nonneg (by positivity)
  omega

lemma sqrt_bounds : (2.449 : ℝ) < Real.sqrt 6 ∧ (1.414 : ℝ) < Real.sqrt 2 ∧
    Real.sqrt 2.02 < (1.4213 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma arith (ν ε : ℝ) (hε : 0 < ε) (hcond : Cond475 ε ν) (n : ℕ) (hnε : 100 / ε ≤ n) :
    A449 (2 * ε) n + ⌈ε * n⌉ + 2 * A421 (101 / 100 * ε) n < ⌊ν * n⌋₊ ∧
    A421 ε n + 2 * A421 (101 / 100 * ε) n < ⌊ν * n⌋₊ := by
  unfold Cond475 at hcond
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hεn : 100 ≤ ε * n := by
    rw [div_le_iff₀ hε] at hnε; linarith
  obtain ⟨b6, b2, b202⟩ := sqrt_bounds
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have e6 : Real.sqrt (6 * ε) = Real.sqrt 6 * Real.sqrt ε := Real.sqrt_mul (by norm_num) ε
  have e2 : Real.sqrt (2 * ε) = Real.sqrt 2 * Real.sqrt ε := Real.sqrt_mul (by norm_num) ε
  have e4 : Real.sqrt (2 * (2 * ε)) = 2 * Real.sqrt ε := by
    rw [show 2 * (2 * ε) = 2 ^ 2 * ε by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have e202 : Real.sqrt (2 * (101 / 100 * ε)) = Real.sqrt 2.02 * Real.sqrt ε := by
    rw [show 2 * (101 / 100 * ε) = 2.02 * ε by norm_num; ring]
    exact Real.sqrt_mul (by norm_num) ε
  have hcube : (6 * (2 * ε)) ^ ((1 : ℝ) / 3) ≤ (18 * ε) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hcube0 : 0 ≤ (6 * (2 * ε)) ^ ((1 : ℝ) / 3) := by positivity
  have hm : ν * n - 1 < (⌊ν * n⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  -- products with n
  have hsn : 0 ≤ Real.sqrt ε * n := by positivity
  have k1 : (23 * ε + 4 * Real.sqrt (6 * ε) + (18 * ε) ^ ((1 : ℝ) / 3) + Real.sqrt (2 * ε)) * n
      ≤ ν * n := mul_le_mul_of_nonneg_right hcond hn0
  have k2 : (6 * (2 * ε)) ^ ((1 : ℝ) / 3) * n ≤ (18 * ε) ^ ((1 : ℝ) / 3) * n :=
    mul_le_mul_of_nonneg_right hcube hn0
  have k3 : 2.449 * (Real.sqrt ε * n) ≤ Real.sqrt 6 * (Real.sqrt ε * n) :=
    mul_le_mul_of_nonneg_right b6.le hsn
  have k4 : 1.414 * (Real.sqrt ε * n) ≤ Real.sqrt 2 * (Real.sqrt ε * n) :=
    mul_le_mul_of_nonneg_right b2.le hsn
  have k5 : Real.sqrt 2.02 * (Real.sqrt ε * n) ≤ 1.4213 * (Real.sqrt ε * n) :=
    mul_le_mul_of_nonneg_right b202.le hsn
  have hs2 : Real.sqrt 2 * (Real.sqrt ε * n) ≤ 1.4213 * (Real.sqrt ε * n) := by
    have : Real.sqrt 2 < 1.4213 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this.le hsn
  have c1 := Int.ceil_lt_add_one (2 * ε * n)
  have c2 := Int.ceil_lt_add_one (Real.sqrt (2 * (2 * ε)) * n)
  have c3 := Int.ceil_lt_add_one ((6 * (2 * ε)) ^ ((1 : ℝ) / 3) * n)
  have c4 := Int.ceil_lt_add_one (ε * n)
  have c5 := Int.ceil_lt_add_one (101 / 100 * ε * n)
  have c6 := Int.ceil_lt_add_one (Real.sqrt (2 * (101 / 100 * ε)) * n)
  have c7 := Int.ceil_lt_add_one (Real.sqrt (2 * ε) * n)
  rw [e4] at c2
  rw [e202] at c6
  rw [e2] at c7 k1
  rw [e6] at k1
  constructor
  · have key : ((A449 (2 * ε) n + ⌈ε * n⌉ + 2 * A421 (101 / 100 * ε) n : ℤ) : ℝ) <
        ((⌊ν * n⌋₊ : ℤ) : ℝ) := by
      unfold A449 A421
      rw [e4, e202]
      push_cast
      nlinarith
    exact_mod_cast key
  · have key : ((A421 ε n + 2 * A421 (101 / 100 * ε) n : ℤ) : ℝ) < ((⌊ν * n⌋₊ : ℤ) : ℝ) := by
      unfold A421
      rw [e2, e202]
      push_cast
      nlinarith
    exact_mod_cast key

end Arith

end W3A17E

open TransvCZAlmostGood RandProdExp.TwoSided in
/-- Lemma 4.7: extension of local line data from `L(M)` in 3D under (4.75). -/
theorem solution (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν < 1) (ε : ℝ) (hε : 0 < ε) (hcond : Cond475 ε ν) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (x : Fin 3 → Fin n → F),
      (∀ j, Function.Injective (x j)) → Lemma45Sets x ⌊ν * n⌋₊ →
      ∀ M : Set (Fin 3 → Fin n), EpsClosed ε M →
        Extendable (lineUnion M) (fun j => rsCode (x j) ⌊ν * n⌋₊) := by
  refine ⟨max 2 ⌈100 / ε⌉₊, fun n hn F _ _ _ x hx hs M hM => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnε : 100 / ε ≤ (n : ℝ) := by
    have : ⌈100 / ε⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hn0 : 0 < n := by omega
  have hε1 : ε ≤ 1 / 2 := by
    unfold Cond475 at hcond
    have h1 : 0 ≤ Real.sqrt (6 * ε) := Real.sqrt_nonneg _
    have h2 : 0 ≤ (18 * ε) ^ ((1 : ℝ) / 3) := by positivity
    have h3 : 0 ≤ Real.sqrt (2 * ε) := Real.sqrt_nonneg _
    linarith
  have hεn : 100 ≤ ε * n := by
    rw [div_le_iff₀ hε] at hnε; linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1 : ε * n + 1 ≤ n := by nlinarith
  have hε₄ : ε * n + 1 ≤ (101 / 100 * ε) * n := by nlinarith
  obtain ⟨hB1, hB2⟩ := W3A17E.arith ν ε hε hcond n hnε
  have a2 := W3A17E.A421_nonneg ε hε n hn0
  have a3 := W3A17E.A449_nonneg (2 * ε) (by linarith) n hn0
  have a4 := W3A17E.A421_nonneg (101 / 100 * ε) (by positivity) n hn0
  have hceil : (⌈ε * n⌉₊ : ℤ) = ⌈ε * n⌉ := Int.natCast_ceil_eq_ceil (by positivity)
  set m := ⌊ν * n⌋₊ with hm
  set m₂ := (W3A17E.A421 ε n + 1).toNat with hm₂
  set m₃ := (W3A17E.A449 (2 * ε) n + 1).toNat with hm₃
  set m₄ := (W3A17E.A421 (101 / 100 * ε) n + 1).toNat with hm₄
  have e2 : (m₂ : ℤ) = W3A17E.A421 ε n + 1 := Int.toNat_of_nonneg (by omega)
  have e3 : (m₃ : ℤ) = W3A17E.A449 (2 * ε) n + 1 := Int.toNat_of_nonneg (by omega)
  have e4 : (m₄ : ℤ) = W3A17E.A421 (101 / 100 * ε) n + 1 := Int.toNat_of_nonneg (by omega)
  have hc2 : Cond421 ε n m₂ := by
    show W3A17E.A421 ε n ≤ (m₂ : ℤ) - 1
    omega
  have hc3 : Cond449 (2 * ε) n m₃ := by
    show W3A17E.A449 (2 * ε) n ≤ (m₃ : ℤ) - 1
    omega
  have hc4 : Cond421 (101 / 100 * ε) n m₄ := by
    show W3A17E.A421 (101 / 100 * ε) n ≤ (m₄ : ℤ) - 1
    omega
  have hmpos : 0 < m := by omega
  intro f hf
  exact W3A17E.main_ext x hx M ε hε hε1 hM hn1 m m₂ m₃ m₄ ⌈ε * n⌉₊ hmpos hs
    (by omega) hc2 (by omega) hc3 (by omega) (101 / 100 * ε) hε₄ hc4 (Nat.le_ceil _) (by omega)
    (by omega) (by omega) f hf
