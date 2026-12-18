-- Prove2me | solution 1 for FullyConnectedAreaLaw.corollary_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:25:14.380227+00:00
-- url     : https://prove2.me/submissions/8a76307c-7e82-47be-9d77-8d6b2d0eaafa

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation
import Definitions.hex_13.hex_f3.Def_FullyConnectedAreaLaw_Symmetric

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

open FullyConnectedAreaLaw
open Classical

namespace C5Aux

variable {d : ℕ}

/-- The tensor product `⊗_{i ∈ ι} f_i` over an arbitrary finite index set. -/
def PO {ι : Type} [Fintype ι] (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (ι → Fin d) (ι → Fin d) ℂ :=
  fun x y => ∏ i, f i (x i) (y i)

lemma PO_mul {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → Matrix (Fin d) (Fin d) ℂ) :
    PO f * PO g = PO (fun i => f i * g i) := by
  ext x z
  simp only [Matrix.mul_apply, PO]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i s => f i (x i) s * g i s (z i))]

lemma PO_one {ι : Type} [Fintype ι] [DecidableEq ι] :
    PO (fun _ : ι => (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext x y
  simp only [PO, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma PO_conjTranspose {ι : Type} [Fintype ι] (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    (PO f)ᴴ = PO (fun i => (f i)ᴴ) := by
  ext x y
  simp [PO, Matrix.conjTranspose_apply, star_prod]

lemma PO_isUnit_det {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) : IsUnit (PO (fun _ : ι => U)).det := by
  have h : (PO (fun _ : ι => U))ᴴ * PO (fun _ : ι => U) = 1 := by
    rw [PO_conjTranspose, PO_mul]
    simp only [hU]
    exact PO_one
  exact Matrix.isUnit_det_of_left_inverse h

/-- The configuration splitting along `A | Aᶜ`. -/
def glueEquiv {n : ℕ} (A : Finset (Fin n)) :
    (↥A → Fin d) × (↥(Aᶜ) → Fin d) ≃ Cfg n d where
  toFun p := glue A p.1 p.2
  invFun x := (fun i => x i.1, fun i => x i.1)
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp only [glue, Prod.mk.injEq]
    constructor
    · funext i; simp [i.2]
    · funext i
      have : i.1 ∉ A := Finset.mem_compl.mp i.2
      simp [this]
  right_inv x := by
    funext i
    by_cases h : i ∈ A <;> simp [glue, h]

lemma prod_glue {n : ℕ} (A : Finset (Fin n)) (F : Fin n → Fin d → Fin d → ℂ)
    (a a' : ↥A → Fin d) (b b' : ↥(Aᶜ) → Fin d) :
    ∏ i, F i (glue A a b i) (glue A a' b' i) =
      (∏ i : ↥A, F i (a i) (a' i)) * ∏ i : ↥(Aᶜ), F i (b i) (b' i) := by
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  · rw [← Finset.prod_coe_sort A]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [glue, i.2]
  · rw [← Finset.prod_coe_sort Aᶜ]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have : i.1 ∉ A := Finset.mem_compl.mp i.2
    simp [glue, this]

/-- The coefficient matrix of `U^{⊗n} φ` is `U^{⊗A} C(φ) (U^{⊗Aᶜ})ᵀ`. -/
lemma coeffMatrix_PO {n : ℕ} (A : Finset (Fin n)) (U : Matrix (Fin d) (Fin d) ℂ) (φ : Vec n d) :
    coeffMatrix (PO (fun _ : Fin n => U) *ᵥ φ) A =
      PO (fun _ : ↥A => U) * coeffMatrix φ A * (PO (fun _ : ↥(Aᶜ) => U))ᵀ := by
  ext a b
  simp only [coeffMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [← (glueEquiv A).sum_comp, Fintype.sum_prod_type]
  simp only [glueEquiv, Equiv.coe_fn_mk, PO]
  simp_rw [prod_glue A (fun _ => U)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b' _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  ring


lemma U_Ploc (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) (e : Fin d → ℂ) :
    U * Ploc e = Ploc (U *ᵥ e) * U := by
  have hU' : ∀ c t, ∑ a, star (U a c) * U a t = if c = t then 1 else 0 := by
    intro c t
    have := congrFun (congrFun hU c) t
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.conjTranspose_apply] using this
  ext s t
  simp only [Matrix.mul_apply, Ploc, ketbra, Matrix.mulVec, dotProduct]
  calc ∑ a, U s a * (e a * star (e t)) = (∑ a, U s a * e a) * star (e t) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
    _ = (∑ a, U s a * e a) * ∑ c, star (e c) * ∑ a, star (U a c) * U a t := by
        congr 1
        simp_rw [hU', mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
    _ = ∑ a, (∑ b, U s b * e b) * star (∑ c, U a c * e c) * U a t := by
        simp only [star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ => ?_))
        refine Finset.sum_congr rfl (fun x _ => ?_)
        ring

lemma U_Qloc (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) (e : Fin d → ℂ) :
    U * Qloc e = Qloc (U *ᵥ e) * U := by
  unfold Qloc
  rw [Matrix.mul_sub, Matrix.sub_mul, U_Ploc U hU e, Matrix.mul_one, Matrix.one_mul]

lemma PO_sector {n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) (e : Fin d → ℂ)
    (S : Finset (Fin n)) :
    PO (fun _ : Fin n => U) * sectorProj (fun _ => e) S =
      sectorProj (fun _ => U *ᵥ e) S * PO (fun _ : Fin n => U) := by
  show PO (fun _ : Fin n => U) * PO (fun i => if i ∈ S then Qloc e else Ploc e) =
    PO (fun i => if i ∈ S then Qloc (U *ᵥ e) else Ploc (U *ᵥ e)) * PO (fun _ : Fin n => U)
  rw [PO_mul, PO_mul]
  congr 1
  funext i
  split_ifs
  · exact U_Qloc U hU e
  · exact U_Ploc U hU e

lemma PO_piLe {n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) (e : Fin d → ℂ) (z : ℝ) :
    PO (fun _ : Fin n => U) * piLe (fun _ => e) z =
      piLe (fun _ => U *ᵥ e) z * PO (fun _ : Fin n => U) := by
  unfold piLe
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun S _ => PO_sector U hU e S)

lemma permOp_PO {n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (π : Equiv.Perm (Fin n)) :
    permOp π * PO (fun _ : Fin n => U) = PO (fun _ : Fin n => U) * permOp π := by
  ext y x
  simp only [Matrix.mul_apply, permOp]
  rw [Finset.sum_eq_single (y ∘ π), Finset.sum_eq_single (x ∘ π.symm)]
  · rw [if_pos (by funext i; simp), if_pos rfl, one_mul, mul_one]
    simp only [PO, Function.comp_apply]
    rw [← Equiv.prod_comp π (fun i => U (y i) (x (π.symm i)))]
    simp only [Equiv.symm_apply_apply]
  · intro w _ hw
    rw [if_neg hw, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    rw [if_neg, zero_mul]
    intro h
    apply hw
    rw [h]
    funext i; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permOp_mulVec' {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Vec n d) (y : Cfg n d) :
    (permOp π *ᵥ v) y = v (y ∘ π) := by
  simp only [Matrix.mulVec, dotProduct, permOp]
  rw [Finset.sum_eq_single (y ∘ π)]
  · rw [if_pos, one_mul]
    funext i; simp
  · intro x _ hx
    rw [if_neg, zero_mul]
    intro h
    apply hx
    rw [h]
    funext i; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A unitary sending the unit vector `e` to the first basis vector. -/
lemma exists_U (hd : 0 < d) (e : Fin d → ℂ) (he : vnorm e = 1) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ, Uᴴ * U = 1 ∧
      U *ᵥ e = fun s => if s = ⟨0, hd⟩ then 1 else 0 := by
  set k0 : Fin d := ⟨0, hd⟩
  have hnorm : ‖(WithLp.toLp 2 e : EuclideanSpace ℂ (Fin d))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    unfold vnorm at he
    rw [← he]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.normSq_eq_norm_sq]
  have horth : Orthonormal ℂ (({k0} : Set (Fin d)).domRestrict
      (fun _ : Fin d => (WithLp.toLp 2 e : EuclideanSpace ℂ (Fin d)))) := by
    constructor
    · intro i; exact hnorm
    · intro i j hij
      exfalso
      apply hij
      apply Subtype.ext
      rw [i.2, j.2]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  have hbk : b k0 = WithLp.toLp 2 e := hb k0 rfl
  refine ⟨Matrix.of fun i j => star (b i j), ?_, ?_⟩
  · rw [mul_eq_one_comm]
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
    have := (orthonormal_iff_ite.mp b.orthonormal) i k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [← this]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  · funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have := (orthonormal_iff_ite.mp b.orthonormal) i k0
    rw [EuclideanSpace.inner_eq_star_dotProduct, hbk] at this
    have h2 : (∑ j, star (b i j) * e j) = if i = k0 then 1 else 0 := by
      rw [← this]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [mul_comm]
    exact h2


lemma PO_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → Fin d → ℂ) :
    PO (fun i => Matrix.diagonal (g i)) =
      Matrix.diagonal (fun x : ι → Fin d => ∏ i, g i (x i)) := by
  ext x y
  simp only [PO, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- In the computational basis, `Π_{≤z}` keeps the configurations with at most `z` nonzero
entries. -/
lemma piLe_e0 {n : ℕ} (hd : 0 < d) (z : ℕ) (ψ : Vec n d) (x : Cfg n d) :
    (piLe (fun _ => (fun s : Fin d => if s = (⟨0, hd⟩ : Fin d) then (1 : ℂ) else 0)) (z : ℝ) *ᵥ ψ) x =
      if (Finset.univ.filter fun i => x i ≠ ⟨0, hd⟩).card ≤ z then ψ x else 0 := by
  set k0 : Fin d := ⟨0, hd⟩ with hk0
  set e0 : Fin d → ℂ := fun s => if s = k0 then 1 else 0 with he0
  have hP : Ploc e0 = Matrix.diagonal (fun s => if s = k0 then 1 else 0) := by
    ext s t
    simp only [Ploc, ketbra, he0, Matrix.diagonal_apply]
    by_cases hs : s = k0 <;> by_cases ht : t = k0
    · rw [hs, ht]; simp
    · rw [if_pos hs, if_neg ht, if_neg (show s ≠ t from fun h => ht (by rw [← h]; exact hs))]
      simp
    · rw [if_neg hs, if_neg (show s ≠ t from fun h => hs (by rw [h]; exact ht))]; simp
    · rw [if_neg hs]; simp
  have hQ : Qloc e0 = Matrix.diagonal (fun s => if s = k0 then 0 else 1) := by
    unfold Qloc
    rw [hP]
    ext s t
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hst : s = t
    · subst hst; by_cases hs : s = k0 <;> simp [hs]
    · simp [hst]
  have hsec : ∀ S : Finset (Fin n), sectorProj (fun _ => e0) S =
      Matrix.diagonal (fun y : Cfg n d =>
        if S = Finset.univ.filter (fun i => y i ≠ k0) then (1 : ℂ) else 0) := by
    intro S
    show PO (fun i => if i ∈ S then Qloc e0 else Ploc e0) = _
    have hfun : (fun i => if i ∈ S then Qloc e0 else Ploc e0) = fun i => Matrix.diagonal
        (fun s => if i ∈ S then (if s = k0 then (0 : ℂ) else 1) else (if s = k0 then 1 else 0)) := by
      funext i
      by_cases hi : i ∈ S
      · rw [if_pos hi, hQ]; congr 1; funext s; rw [if_pos hi]
      · rw [if_neg hi, hP]; congr 1; funext s; rw [if_neg hi]
    rw [hfun, PO_diagonal]
    congr 1
    funext y
    by_cases hS : S = Finset.univ.filter (fun i => y i ≠ k0)
    · rw [if_pos hS]
      apply Finset.prod_eq_one
      intro i _
      have hmem : i ∈ S ↔ y i ≠ k0 := by rw [hS]; simp
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_neg (hmem.mp hi)]
      · rw [if_neg hi, if_pos (by by_contra h; exact hi (hmem.mpr h))]
    · rw [if_neg hS]
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ y i ≠ k0) := by
        by_contra hc
        push Not at hc
        apply hS
        ext i
        simp [hc i]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      by_cases hiS : i ∈ S
      · rw [if_pos hiS, if_pos (by by_contra h; exact hi ⟨fun _ => h, fun _ => hiS⟩)]
      · rw [if_neg hiS, if_neg (by intro h; exact hi ⟨fun h' => absurd h' hiS, fun h' => absurd h h'⟩)]
  unfold piLe
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [hsec, Matrix.diagonal_apply]
  have hinner : ∀ S : Finset (Fin n), ∑ y, (if x = y then
      (if S = Finset.univ.filter (fun i => x i ≠ k0) then (1 : ℂ) else 0) else 0) * ψ y =
      if S = Finset.univ.filter (fun i => x i ≠ k0) then ψ x else 0 := by
    intro S
    rw [Finset.sum_eq_single x]
    · simp only [if_true]
      split_ifs <;> simp
    · intro y _ hy
      rw [if_neg (Ne.symm hy), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hc : (Finset.univ.filter fun i => x i ≠ k0).card ≤ z
  · rw [if_pos (by exact_mod_cast hc), if_pos hc]
  · rw [if_neg (by exact_mod_cast hc), if_neg hc]


section RankBound

variable {n : ℕ} {A : Finset (Fin n)}

/-- The number of non-reference entries of an `A`-configuration. -/
def nzA (k0 : Fin d) (a : ↥A → Fin d) : ℕ :=
  (Finset.univ.filter fun i : ↥A => a i ≠ k0).card

/-- The multiset of values of an `A`-configuration. -/
def msetA (a : ↥A → Fin d) : Multiset (Fin d) := Multiset.map a Finset.univ.val

lemma card_filter_msetA (k0 : Fin d) (a : ↥A → Fin d) :
    Multiset.card ((msetA a).filter (· ≠ k0)) = nzA k0 a := by
  unfold msetA nzA
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

lemma card_msetA (a : ↥A → Fin d) : Multiset.card (msetA a) = Fintype.card ↥A := by
  unfold msetA
  rw [Multiset.card_map]
  rfl

/-- The underlying multiset of the invariant `κ(a)`. -/
def kappaM (k0 : Fin d) (z : ℕ) (a : ↥A → Fin d) : Multiset (Fin d) :=
  if nzA k0 a ≤ z then (msetA a).filter (· ≠ k0) + Multiset.replicate (z - nzA k0 a) k0
  else Multiset.replicate z k0

lemma card_kappaM (k0 : Fin d) (z : ℕ) (a : ↥A → Fin d) : Multiset.card (kappaM k0 z a) = z := by
  unfold kappaM
  split_ifs with h
  · rw [Multiset.card_add, card_filter_msetA, Multiset.card_replicate]; omega
  · simp

/-- The invariant `κ(a) ∈ Sym(Fin d, z)`: the non-reference values of `a`, padded with the
reference value. -/
def kappa (k0 : Fin d) (z : ℕ) (a : ↥A → Fin d) : Sym (Fin d) z :=
  ⟨kappaM k0 z a, card_kappaM k0 z a⟩

lemma msetA_eq_of_kappa (k0 : Fin d) (z : ℕ) (a a' : ↥A → Fin d) (ha : nzA k0 a ≤ z)
    (ha' : nzA k0 a' ≤ z) (h : kappa k0 z a = kappa k0 z a') : msetA a = msetA a' := by
  have h1 : kappaM k0 z a = kappaM k0 z a' := congrArg Subtype.val h
  unfold kappaM at h1
  rw [if_pos ha, if_pos ha'] at h1
  have hrep : ∀ m : ℕ, (Multiset.replicate m k0).filter (· ≠ k0) = 0 := by
    intro m
    rw [Multiset.filter_eq_nil]
    intro x hx
    rw [Multiset.eq_of_mem_replicate hx]
    simp
  have hf : (msetA a).filter (· ≠ k0) = (msetA a').filter (· ≠ k0) := by
    have := congrArg (Multiset.filter (· ≠ k0)) h1
    simp only [Multiset.filter_add, hrep, add_zero, Multiset.filter_filter, and_self] at this
    exact this
  ext x
  by_cases hx : x = k0
  · subst hx
    have hc : ∀ s : Multiset (Fin d), Multiset.count x s =
        Multiset.card s - Multiset.card (s.filter (· ≠ x)) := by
      intro s
      have h2 := Multiset.filter_add_not (fun y => y ≠ x) s
      have h3 : Multiset.card (s.filter (fun y => ¬ (y ≠ x))) = Multiset.count x s := by
        rw [Multiset.count_eq_card_filter_eq]
        congr 1
        apply Multiset.filter_congr
        intro y _
        constructor
        · intro hy; push Not at hy; exact hy.symm
        · intro hy; push Not; exact hy.symm
      have h4 := congrArg Multiset.card h2
      rw [Multiset.card_add, h3] at h4
      omega
    rw [hc, hc, hf, card_msetA, card_msetA]
  · rw [← Multiset.count_filter_of_pos (p := (· ≠ k0)) hx, hf,
      Multiset.count_filter_of_pos (p := (· ≠ k0)) hx]

lemma exists_perm_of_msetA (a a' : ↥A → Fin d) (h : msetA a = msetA a') :
    ∃ σ : Equiv.Perm ↥A, a' = a ∘ σ := by
  set eA := Fintype.equivFin ↥A with heA
  set g : Fin (Fintype.card ↥A) → Fin d := a ∘ eA.symm with hg
  set g' : Fin (Fintype.card ↥A) → Fin d := a' ∘ eA.symm with hg'
  have hm : ∀ b : ↥A → Fin d, ((List.ofFn (b ∘ eA.symm) : List (Fin d)) : Multiset (Fin d)) =
      msetA b := by
    intro b
    rw [← Fin.univ_val_map, msetA, ← Multiset.map_map]
    congr 1
    conv_rhs => rw [← Finset.map_univ_equiv eA.symm]
    rw [Finset.map_val]
    rfl
  have hp : List.Perm (List.ofFn g) (List.ofFn g') := by
    rw [← Multiset.coe_eq_coe, hg, hg', hm, hm, h]
  have h1 : List.Perm (List.ofFn (g ∘ Tuple.sort g)) (List.ofFn (g' ∘ Tuple.sort g')) :=
    ((Equiv.Perm.ofFn_comp_perm _ g).trans hp).trans (Equiv.Perm.ofFn_comp_perm _ g').symm
  have h2 : List.ofFn (g ∘ Tuple.sort g) = List.ofFn (g' ∘ Tuple.sort g') :=
    h1.eq_of_pairwise' (r := (· ≤ ·)) (Tuple.monotone_sort g).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort g').sortedLE_ofFn.pairwise
  have h3 : g ∘ Tuple.sort g = g' ∘ Tuple.sort g' := List.ofFn_injective h2
  set τ : Equiv.Perm (Fin (Fintype.card ↥A)) := Tuple.sort g * (Tuple.sort g')⁻¹ with hτ
  have h4 : g' = g ∘ τ := by
    funext i
    have := congrFun h3 ((Tuple.sort g')⁻¹ i)
    have hyi : (Tuple.sort g') ((Tuple.sort g')⁻¹ i) = i := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    simp only [Function.comp_apply] at this
    rw [hyi] at this
    simp only [Function.comp_apply, hτ, Equiv.Perm.mul_apply]
    exact this.symm
  refine ⟨(eA.trans τ).trans eA.symm, ?_⟩
  funext x
  have := congrFun h4 (eA x)
  simp only [hg', hg, Function.comp_apply, Equiv.symm_apply_apply] at this
  simp only [Function.comp_apply, Equiv.trans_apply]
  exact this

/-- The space of permutation-invariant functions of `A`-configurations supported on at most `z`
non-reference entries. -/
def Vsp (k0 : Fin d) (z : ℕ) (A : Finset (Fin n)) : Submodule ℂ ((↥A → Fin d) → ℂ) where
  carrier := {f | (∀ (σ : Equiv.Perm ↥A) (a : ↥A → Fin d), f (a ∘ σ) = f a) ∧
    (∀ a, z < nzA k0 a → f a = 0)}
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun σ a => ?_, fun a ha => ?_⟩
    · simp [hf1 σ a, hg1 σ a]
    · simp [hf2 a ha, hg2 a ha]
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨fun σ a => ?_, fun a ha => ?_⟩
    · simp [hf1 σ a]
    · simp [hf2 a ha]

lemma finrank_Vsp_le (k0 : Fin d) (z : ℕ) (A : Finset (Fin n)) :
    Module.finrank ℂ (Vsp k0 z A) ≤ Fintype.card (Sym (Fin d) z) := by
  let Φ : Vsp k0 z A →ₗ[ℂ] (Sym (Fin d) z → ℂ) :=
    { toFun := fun f m =>
        if h : ∃ a : ↥A → Fin d, nzA k0 a ≤ z ∧ kappa k0 z a = m then f.1 (Classical.choose h)
        else 0
      map_add' := by
        intro f g
        funext m
        simp only [Submodule.coe_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := by
        intro c f
        funext m
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    funext a
    simp only [Submodule.coe_zero, Pi.zero_apply]
    by_cases ha : nzA k0 a ≤ z
    · have hex : ∃ a' : ↥A → Fin d, nzA k0 a' ≤ z ∧ kappa k0 z a' = kappa k0 z a := ⟨a, ha, rfl⟩
      have hval := congrFun hf (kappa k0 z a)
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hex, Pi.zero_apply] at hval
      have hspec := Classical.choose_spec hex
      have hms := msetA_eq_of_kappa k0 z _ _ hspec.1 ha hspec.2
      obtain ⟨σ, hσ⟩ := exists_perm_of_msetA _ _ hms
      rw [hσ, f.2.1 σ]
      exact hval
    · exact f.2.2 a (by omega)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card] at this

lemma glue_comp_perm (σ : Equiv.Perm ↥A) (a : ↥A → Fin d) (b : ↥(Aᶜ) → Fin d) :
    glue A (a ∘ σ) b = (glue A a b) ∘ ⇑(Equiv.Perm.ofSubtype σ) := by
  funext i
  by_cases h : i ∈ A
  · simp only [Function.comp_apply, Equiv.Perm.ofSubtype_apply_of_mem σ h]
    simp [glue, h, (σ ⟨i, h⟩).2]
  · simp only [Function.comp_apply, Equiv.Perm.ofSubtype_apply_of_not_mem σ h]
    simp [glue, h]

lemma card_supp_comp (k0 : Fin d) (y : Cfg n d) (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i => (y ∘ π) i ≠ k0).card =
      (Finset.univ.filter fun i => y i ≠ k0).card := by
  apply Finset.card_bij (fun i _ => π i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i _ j _ h
    exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

lemma nzA_le_card (k0 : Fin d) (a : ↥A → Fin d) (b : ↥(Aᶜ) → Fin d) :
    nzA k0 a ≤ (Finset.univ.filter fun i => glue A a b i ≠ k0).card := by
  unfold nzA
  apply Finset.card_le_card_of_injOn (fun i => i.1)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
    simpa [glue, i.2] using hi
  · intro i _ j _ h
    exact Subtype.ext h

/-- The computational-basis case of the Schmidt-rank bound. -/
lemma rank_e0 (hd : 0 < d) (z : ℕ) (A : Finset (Fin n)) (ψ : Vec n d)
    (hsym : ∀ π : Equiv.Perm (Fin n), permOp π *ᵥ ψ = ψ) :
    (coeffMatrix (piLe (fun _ => (fun s : Fin d => if s = (⟨0, hd⟩ : Fin d) then (1 : ℂ) else 0))
      (z : ℝ) *ᵥ ψ) A).rank ≤ Fintype.card (Sym (Fin d) z) := by
  set k0 : Fin d := ⟨0, hd⟩ with hk0
  set M := coeffMatrix (piLe (fun _ => (fun s : Fin d => if s = k0 then (1 : ℂ) else 0))
      (z : ℝ) *ᵥ ψ) A with hM
  have hcol : ∀ b, (fun a => M a b) ∈ Vsp k0 z A := by
    intro b
    have hval : ∀ a, M a b = if (Finset.univ.filter fun i => glue A a b i ≠ k0).card ≤ z
        then ψ (glue A a b) else 0 := by
      intro a
      rw [hM]
      simp only [coeffMatrix, Matrix.of_apply]
      exact piLe_e0 hd z ψ (glue A a b)
    refine ⟨fun σ a => ?_, fun a ha => ?_⟩
    · simp only
      rw [hval, hval, glue_comp_perm, card_supp_comp]
      have hψ := congrFun (hsym (Equiv.Perm.ofSubtype σ)) (glue A a b)
      rw [permOp_mulVec'] at hψ
      rw [hψ]
    · simp only
      rw [hval, if_neg]
      have := nzA_le_card k0 a b
      omega
  rw [Matrix.rank_eq_finrank_span_cols]
  calc Module.finrank ℂ (Submodule.span ℂ (Set.range Mᵀ))
      ≤ Module.finrank ℂ (Vsp k0 z A) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        exact hcol b
    _ ≤ Fintype.card (Sym (Fin d) z) := finrank_Vsp_le k0 z A

end RankBound

end C5Aux

open C5Aux in
/-- **Corollary 5** (Schmidt rank of the low-deviation part). arXiv:2411.02140v3, Corollary 5,
SI p. 21 (PDF 32).

Let `ψ` be totally symmetric (`P_π ψ = ψ` for all `π`; by Lemma 4 the unique ground state of a
uniform `H` is), `e ∈ ℂ^d` a unit vector used as the reference `|0⟩` at every site, `M = Σ_i Q_i`
and `Π_{≤z}` its projector onto at most `z` deviations. For every `z ∈ ℕ` and every bipartition
`Λ = A ⊔ B`: `SR_{A|B}(Π_{≤z}ψ) ≤ C(z + d − 1, d − 1)`. -/
theorem solution {n d : ℕ} (ψ : Vec n d) (hsym : ∀ π : Equiv.Perm (Fin n), permOp π *ᵥ ψ = ψ)
    (e : Fin d → ℂ) (he : vnorm e = 1) (z : ℕ) (A : Finset (Fin n)) :
    schmidtRank (piLe (fun _ => e) z *ᵥ ψ) A ≤ Nat.choose (z + d - 1) (d - 1) := by
  have hd : 0 < d := by
    by_contra h0
    have h00 : d = 0 := by omega
    subst h00
    simp [vnorm] at he
  obtain ⟨U, hU, hUe⟩ := exists_U hd e he
  have hrank : schmidtRank (piLe (fun _ => e) z *ᵥ ψ) A =
      schmidtRank (PO (fun _ : Fin n => U) *ᵥ (piLe (fun _ => e) z *ᵥ ψ)) A := by
    unfold schmidtRank
    rw [coeffMatrix_PO]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det (PO (fun _ : ↥(Aᶜ) => U))ᵀ _
        (by rw [Matrix.det_transpose]; exact PO_isUnit_det U hU),
      Matrix.rank_mul_eq_right_of_isUnit_det (PO (fun _ : ↥A => U)) _ (PO_isUnit_det U hU)]
  have hconj : PO (fun _ : Fin n => U) *ᵥ (piLe (fun _ => e) z *ᵥ ψ) =
      piLe (fun _ => (fun s : Fin d => if s = (⟨0, hd⟩ : Fin d) then (1 : ℂ) else 0)) (z : ℝ) *ᵥ
        (PO (fun _ : Fin n => U) *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, PO_piLe U hU e, hUe, ← Matrix.mulVec_mulVec]
  have hsym' : ∀ π : Equiv.Perm (Fin n),
      permOp π *ᵥ (PO (fun _ : Fin n => U) *ᵥ ψ) = PO (fun _ : Fin n => U) *ᵥ ψ := by
    intro π
    rw [Matrix.mulVec_mulVec, permOp_PO, ← Matrix.mulVec_mulVec, hsym]
  rw [hrank, hconj]
  have hb := rank_e0 hd z A (PO (fun _ : Fin n => U) *ᵥ ψ) hsym'
  unfold schmidtRank
  calc _ ≤ Fintype.card (Sym (Fin d) z) := hb
    _ = Nat.choose (z + d - 1) (d - 1) := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin]
      rw [show d + z - 1 = z + d - 1 by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
