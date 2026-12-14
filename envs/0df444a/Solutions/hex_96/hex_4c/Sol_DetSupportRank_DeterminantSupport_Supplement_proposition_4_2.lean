-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.Supplement.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:41:25.64643+00:00
-- url     : https://prove2.me/submissions/b108fa93-1d6f-4788-84f9-ae169ea2ee48

import Definitions.hex_a2.hex_76.Def_DetSupportRank_DeterminantSupport_PartitionRank
import Definitions.hex_78.hex_b6.Def_DetSupportRank_DeterminantSupport_Supplement_PolynomialMatrices

noncomputable section
open scoped BigOperators

open DetSupportRank.DeterminantSupport DetSupportRank.DeterminantSupport.Supplement

namespace P2M_964cd7f2

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- the Clifford-type operator `v ↦ (ι v ∧ ·) + (ω v ⌋ ·)` -/
def cLin (ω : M →ₗ[R] Module.Dual R M) : M →ₗ[R] Module.End R (ExteriorAlgebra R M) :=
  (Algebra.lmul R (ExteriorAlgebra R M)).toLinearMap ∘ₗ ExteriorAlgebra.ι R +
    CliffordAlgebra.contractLeft ∘ₗ ω

lemma cLin_apply (ω : M →ₗ[R] Module.Dual R M) (v : M) (x : ExteriorAlgebra R M) :
    cLin ω v x = ExteriorAlgebra.ι R v * x + CliffordAlgebra.contractLeft (ω v) x := rfl

lemma cLin_sq (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : M) :
    cLin ω v * cLin ω v = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, cLin_apply, cLin_apply, LinearMap.zero_apply, map_add,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_contractLeft, hω, zero_smul,
    mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero]
  simp

def bigC (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) :
    ExteriorAlgebra R M →ₐ[R] Module.End R (ExteriorAlgebra R M) :=
  ExteriorAlgebra.lift R ⟨cLin ω, cLin_sq ω hω⟩

def T (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (v : Fin m → M) :
    ExteriorAlgebra R M :=
  bigC ω hω (ExteriorAlgebra.ιMulti R m v) 1

lemma T_zero (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : Fin 0 → M) :
    T ω hω v = 1 := by
  simp [T]

lemma T_succ (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (v : Fin (m+1) → M) :
    T ω hω v = cLin ω (v 0) (T ω hω (Matrix.vecTail v)) := by
  rw [T, ExteriorAlgebra.ιMulti_succ_apply, map_mul, Module.End.mul_apply]
  rw [bigC, ExteriorAlgebra.lift_ι_apply]
  rfl

lemma T_cons (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (a : M) (v : Fin m → M) :
    T ω hω (Fin.cons a v : Fin (m+1) → M) = cLin ω a (T ω hω v) := by
  rw [T_succ]
  rfl

lemma contract_T (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (d : Module.Dual R M) :
    ∀ {m : ℕ} (v : Fin (m+1) → M), CliffordAlgebra.contractLeft d (T ω hω v) =
      ∑ r : Fin (m+1), ((-1 : R) ^ (r : ℕ) * d (v r)) • T ω hω (v ∘ r.succAbove) := by
  intro m
  induction m with
  | zero =>
    intro v
    rw [T_succ, T_zero, cLin_apply, CliffordAlgebra.contractLeft_one, add_zero, mul_one,
      CliffordAlgebra.contractLeft_ι]
    simp [T_zero, Algebra.algebraMap_eq_smul_one]
  | succ m ih =>
    intro v
    rw [T_succ, cLin_apply, map_add, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_comm, ih, Fin.sum_univ_succ (n := m + 1)]
    have h1 : ∀ r : Fin (m+1), v ∘ (r.succ).succAbove =
        Fin.cons (v 0) (Matrix.vecTail v ∘ r.succAbove) := by
      intro r
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.succ_succAbove_succ, Matrix.vecTail]
    simp only [h1, T_cons, cLin_apply, Finset.mul_sum, map_sum, map_smul, mul_smul_comm,
      Fin.succAbove_zero]
    have h2 : v ∘ Fin.succ = Matrix.vecTail v := rfl
    rw [h2]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
    rw [sub_eq_add_neg, add_assoc, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.vecTail, Function.comp_apply, smul_add, mul_neg_one, neg_mul, neg_smul]
    rw [neg_add]

def pfAlt (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (m : ℕ) :
    M [⋀^Fin m]→ₗ[R] R :=
  (ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    LinearMap.applyₗ (1 : ExteriorAlgebra R M) ∘ₗ (bigC ω hω).toLinearMap).compAlternatingMap
    (ExteriorAlgebra.ιMulti R m)

lemma pfAlt_apply (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ} (v : Fin m → M) :
    pfAlt ω hω m v = ExteriorAlgebra.algebraMapInv (T ω hω v) := rfl


lemma pfAlt_zero (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : Fin 0 → M) :
    pfAlt ω hω 0 v = 1 := by
  rw [pfAlt_apply, T_zero, map_one]

lemma algebraMapInv_ι_mul (a : M) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι R a * x) = 0 := by
  rw [map_mul]
  simp [ExteriorAlgebra.algebraMapInv]

lemma pfAlt_one (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) (v : Fin 1 → M) :
    pfAlt ω hω 1 v = 0 := by
  rw [pfAlt_apply, T_succ, cLin_apply, map_add, algebraMapInv_ι_mul, T_zero,
    CliffordAlgebra.contractLeft_one, map_zero, add_zero]

lemma pfAlt_succ_succ (ω : M →ₗ[R] Module.Dual R M) (hω : ∀ v, ω v v = 0) {m : ℕ}
    (v : Fin (m+2) → M) :
    pfAlt ω hω (m+2) v = ∑ r : Fin (m+1),
      ((-1 : R) ^ (r : ℕ) * ω (v 0) (v r.succ)) * pfAlt ω hω m (fun i => v (r.succAbove i).succ) := by
  rw [pfAlt_apply, T_succ, cLin_apply, map_add, algebraMapInv_ι_mul, zero_add, contract_T,
    map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul, pfAlt_apply]
  rfl

/-! ### The dense alternating form on `Fin n → R` -/

def denseFun {n : ℕ} (v w : Fin n → R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then v i * w j - v j * w i else 0

def omegaD (n : ℕ) : (Fin n → R) →ₗ[R] Module.Dual R (Fin n → R) :=
  LinearMap.mk₂ R denseFun
    (fun v v' w => by
      simp only [denseFun, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring)
    (fun c v w => by
      simp only [denseFun, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring)
    (fun v w w' => by
      simp only [denseFun, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring)
    (fun c v w => by
      simp only [denseFun, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring)

lemma omegaD_apply {n : ℕ} (v w : Fin n → R) : omegaD n v w = denseFun v w := by
  simp [omegaD]

lemma omegaD_self {n : ℕ} (v : Fin n → R) : omegaD n v v = 0 := by
  rw [omegaD_apply, denseFun]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs <;> ring

lemma omegaD_single {n : ℕ} (a b : Fin n) (hab : a < b) :
    omegaD n (Pi.single a (1 : R)) (Pi.single b 1) = 1 := by
  rw [omegaD_apply, denseFun]
  have key : ∀ i j : Fin n, (if i < j then (Pi.single a (1:R) : Fin n → R) i *
      (Pi.single b (1:R) : Fin n → R) j -
      (Pi.single a (1:R) : Fin n → R) j * (Pi.single b (1:R) : Fin n → R) i else 0) =
      if i = a then (if j = b then (1:R) else 0) else 0 := by
    intro i j
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = b
      · subst hj; simp [hab, hab.ne']
      · simp [hj, hab.ne']
    · by_cases hj : j = a
      · subst hj
        by_cases hib : i = b
        · subst hib; simp [hi, not_lt.mpr hab.le]
        · simp [hi, hib]
      · simp [hi, hj]
  simp only [key]
  simp

lemma sum_neg_one_pow_odd (k : ℕ) : ∑ r ∈ Finset.range (2 * k + 1), (-1 : R) ^ r = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : (-1:R)^(2*k+1) = -1 := by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have h2 : (-1:R)^(2*k+1+1) = 1 := by rw [pow_succ, h1, neg_one_mul, neg_neg]
    rw [h1, h2]; ring

lemma sum_fin_neg_one_pow (m : ℕ) (hm : Even m) : ∑ r : Fin (m + 1), (-1 : R) ^ (r : ℕ) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => (-1 : R) ^ r)]
  obtain ⟨k, rfl⟩ := hm
  rw [← two_mul]
  exact sum_neg_one_pow_odd k

lemma pfAlt_dense_basis (n : ℕ) :
    ∀ (m : ℕ), Even m → ∀ (j : Fin m → Fin n), StrictMono j →
      pfAlt (omegaD (R := R) n) omegaD_self m
        (fun i => (Pi.single (j i) (1 : R) : Fin n → R)) = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm j hj
    match m, ih, hm, j, hj with
    | 0, _, _, j, _ => exact pfAlt_zero _ _ _
    | 1, _, hm, _, _ => exact absurd hm (by decide)
    | m + 2, ih, hm, j, hj =>
      have hm' : Even m := by
        rcases hm with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      refine (pfAlt_succ_succ (omegaD (R := R) n) omegaD_self (m := m)
        (fun i => (Pi.single (j i) (1 : R) : Fin n → R))).trans ?_
      have h1 : ∀ r : Fin (m + 1), pfAlt (omegaD (R := R) n) omegaD_self m
          (fun i => (Pi.single (j (r.succAbove i).succ) (1 : R) : Fin n → R)) = 1 := by
        intro r
        exact ih m (by omega) hm' (fun i => j (r.succAbove i).succ)
          (hj.comp (Fin.strictMono_succ.comp (Fin.strictMono_succAbove r)))
      have h2 : ∀ r : Fin (m + 1),
          omegaD n (Pi.single (j 0) (1 : R)) (Pi.single (j r.succ) (1 : R)) = 1 := by
        intro r
        exact omegaD_single _ _ (hj (Fin.succ_pos r))
      simp only [h1, h2, mul_one]
      exact sum_fin_neg_one_pow m hm'

lemma pfAlt_eq_det {n : ℕ} (ω : (Fin n → R) →ₗ[R] Module.Dual R (Fin n → R)) (hω : ∀ v, ω v v = 0)
    (X : Matrix (Fin n) (Fin n) R) :
    pfAlt ω hω n (fun i => X i) =
      pfAlt ω hω n (fun i => Pi.single i (1 : R)) * X.det := by
  have h := (pfAlt ω hω n).eq_smul_basis_det (Pi.basisFun R (Fin n))
  have h2 := congrArg (fun f => f (fun i => X i)) h
  simp only [AlternatingMap.smul_apply, Pi.basisFun_det_apply, smul_eq_mul] at h2
  rw [h2]
  congr 1
  · congr 1
    funext i
    simp [Pi.basisFun_apply]


/-! ### Set-multilinearity -/

section SML
open SetMultCost

variable {σ ι K : Type*} [CommRing K] [DecidableEq ι] {part : σ → ι}

lemma sml_zero (T : Finset ι) : IsSetMultilinearOn part T (0 : MvPolynomial σ K) := by
  intro m hm; simp at hm

lemma sml_add {T : Finset ι} {P Q : MvPolynomial σ K} (hP : IsSetMultilinearOn part T P)
    (hQ : IsSetMultilinearOn part T Q) : IsSetMultilinearOn part T (P + Q) := by
  classical
  intro m hm i
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h i
  · exact hQ m h i

lemma sml_neg {T : Finset ι} {P : MvPolynomial σ K} (hP : IsSetMultilinearOn part T P) :
    IsSetMultilinearOn part T (-P) := by
  intro m hm i
  rw [MvPolynomial.support_neg] at hm
  exact hP m hm i

lemma sml_sub {T : Finset ι} {P Q : MvPolynomial σ K} (hP : IsSetMultilinearOn part T P)
    (hQ : IsSetMultilinearOn part T Q) : IsSetMultilinearOn part T (P - Q) := by
  rw [sub_eq_add_neg]; exact sml_add hP (sml_neg hQ)

lemma sml_sum {α : Type*} (s : Finset α) {T : Finset ι} (f : α → MvPolynomial σ K)
    (h : ∀ a ∈ s, IsSetMultilinearOn part T (f a)) :
    IsSetMultilinearOn part T (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact sml_zero T
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact sml_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma sml_neg_one_pow_mul {T : Finset ι} {P : MvPolynomial σ K} (k : ℕ)
    (hP : IsSetMultilinearOn part T P) :
    IsSetMultilinearOn part T ((-1 : MvPolynomial σ K) ^ k * P) := by
  rcases neg_one_pow_eq_or (MvPolynomial σ K) k with h | h
  · rw [h, one_mul]; exact hP
  · rw [h, neg_one_mul]; exact sml_neg hP

lemma sml_mul {T1 T2 : Finset ι} {P Q : MvPolynomial σ K} (hP : IsSetMultilinearOn part T1 P)
    (hQ : IsSetMultilinearOn part T2 Q) (hd : Disjoint T1 T2) :
    IsSetMultilinearOn part (T1 ∪ T2) (P * Q) := by
  classical
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  rw [Finsupp.sum_add_index' (by intro x; simp) (by intro x e1 e2; split_ifs <;> simp)]
  rw [hP a ha i, hQ b hb i]
  by_cases h1 : i ∈ T1 <;> by_cases h2 : i ∈ T2
  · exact absurd h2 (Finset.disjoint_left.mp hd h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

lemma sml_X (v : σ) : IsSetMultilinearOn part {part v} (MvPolynomial.X v : MvPolynomial σ K) := by
  intro m hm i
  have hm' := MvPolynomial.support_monomial_subset hm
  rw [Finset.mem_singleton] at hm'
  subst hm'
  rw [Finsupp.sum_single_index (by simp)]
  by_cases h : part v = i
  · simp [h]
  · simp [h, Finset.mem_singleton, Ne.symm h]

lemma sml_one : IsSetMultilinearOn part ∅ (1 : MvPolynomial σ K) := by
  intro m hm i
  have hm' : m ∈ ({0} : Finset (σ →₀ ℕ)) := by
    rw [← MvPolynomial.C_1] at hm
    exact (MvPolynomial.support_monomial_subset hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  simp

lemma sml_congr {T T' : Finset ι} {P : MvPolynomial σ K} (hT : T = T')
    (hP : IsSetMultilinearOn part T P) : IsSetMultilinearOn part T' P := hT ▸ hP

end SML

section Main
open SetMultCost DetSupportRank.DeterminantSupport DetSupportRank.DeterminantSupport.Supplement

variable {F : Type*} [Field F]

lemma sml_omega (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    IsSetMultilinearOn Prod.fst {a, b}
      (omegaD n (variableMatrix F n n a) (variableMatrix F n n b)) := by
  rw [omegaD_apply, denseFun]
  refine sml_sum _ _ fun i _ => sml_sum _ _ fun j _ => ?_
  split_ifs
  · have hd : Disjoint ({a} : Finset (Fin n)) {b} := Finset.disjoint_singleton.mpr hab
    have e : ({a} : Finset (Fin n)) ∪ {b} = {a, b} := by
      rw [Finset.insert_eq]
    refine sml_sub ?_ ?_
    · exact sml_congr e (sml_mul (sml_X (part := Prod.fst) (a, i)) (sml_X (b, j)) hd)
    · exact sml_congr e (sml_mul (sml_X (part := Prod.fst) (a, j)) (sml_X (b, i)) hd)
  · exact sml_zero _

lemma image_split {m n : ℕ} (ρ : Fin (m+2) → Fin n) (r : Fin (m+1)) :
    ({ρ 0, ρ r.succ} : Finset (Fin n)) ∪ Finset.univ.image (fun i => ρ (r.succAbove i).succ) =
      Finset.univ.image ρ := by
  ext y
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((rfl | rfl) | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨r.succ, rfl⟩
    · exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun t => ?_) i
    · exact Or.inl (Or.inl rfl)
    · by_cases ht : t = r
      · subst ht; exact Or.inl (Or.inr rfl)
      · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq ht
        exact Or.inr ⟨z, by rw [hz]⟩

lemma disjoint_split {m n : ℕ} (ρ : Fin (m+2) → Fin n) (hρ : Function.Injective ρ)
    (r : Fin (m+1)) :
    Disjoint ({ρ 0, ρ r.succ} : Finset (Fin n))
      (Finset.univ.image (fun i => ρ (r.succAbove i).succ)) := by
  rw [Finset.disjoint_left]
  intro y hy hy2
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
    true_and] at hy hy2
  obtain ⟨i, rfl⟩ := hy2
  rcases hy with h | h
  · exact Fin.succ_ne_zero _ (hρ h)
  · exact Fin.succAbove_ne r i (Fin.succ_injective _ (hρ h))

lemma sml_pfAlt (n : ℕ) : ∀ (m : ℕ),
    (∀ ρ : Fin m → Fin n, Function.Injective ρ →
      IsSetMultilinearOn Prod.fst (Finset.univ.image ρ)
        (pfAlt (omegaD n) omegaD_self m (fun i => variableMatrix F n n (ρ i)))) ∧
    (∀ ρ : Fin (m+1) → Fin n, Function.Injective ρ →
      IsSetMultilinearOn Prod.fst (Finset.univ.image ρ)
        (pfAlt (omegaD n) omegaD_self (m+1) (fun i => variableMatrix F n n (ρ i)))) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun ρ _ => ?_, fun ρ _ => ?_⟩
    · rw [pfAlt_zero]
      have : Finset.univ.image ρ = ∅ := by simp
      rw [this]; exact sml_one
    · rw [pfAlt_one]; exact sml_zero _
  | succ m ih =>
    refine ⟨ih.2, fun ρ hρ => ?_⟩
    rw [pfAlt_succ_succ]
    refine sml_sum _ _ fun r _ => ?_
    refine sml_congr (image_split ρ r) (sml_mul ?_ ?_ (disjoint_split ρ hρ r))
    · exact sml_neg_one_pow_mul _ (sml_omega n _ _ (fun h => Fin.succ_ne_zero r (hρ h).symm))
    · exact ih.1 (fun i => ρ (r.succAbove i).succ)
        (hρ.comp ((Fin.succ_injective _).comp (Fin.succAbove_right_injective)))

lemma compl_pair (m : ℕ) (r : Fin (m+1)) :
    Finset.univ.image (fun i : Fin m => (r.succAbove i).succ) =
      Finset.univ \ ({0, r.succ} : Finset (Fin (m+2))) := by
  have h1 := image_split (id : Fin (m+2) → Fin (m+2)) r
  have h2 := disjoint_split (id : Fin (m+2) → Fin (m+2)) Function.injective_id r
  simp only [id] at h1 h2
  rw [Finset.image_id] at h1
  rw [← h1, Finset.union_sdiff_cancel_left h2]

theorem main_decomp (j : ℕ) (hj : 1 ≤ j) :
    HasPartitionDecomposition (determinantPolynomial F (2 * j + 2)) (2 * j + 1) := by
  refine ⟨fun r => {0, r.succ},
    fun r => (-1 : MvPolynomial (Fin (2 * j + 2) × Fin (2 * j + 2)) F) ^ (r : ℕ) *
      omegaD (2 * j + 2) (variableMatrix F (2 * j + 2) (2 * j + 2) 0)
        (variableMatrix F (2 * j + 2) (2 * j + 2) r.succ),
    fun r => pfAlt (omegaD (2 * j + 2)) omegaD_self (2 * j)
      (fun i => variableMatrix F (2 * j + 2) (2 * j + 2) (r.succAbove i).succ),
    fun r => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Finset.insert_nonempty _ _
  · intro h
    simp only at h
    have h1 : ({0, r.succ} : Finset (Fin (2 * j + 2))).card ≤ 2 := Finset.card_le_two
    rw [h, Finset.card_univ, Fintype.card_fin] at h1
    omega
  · exact sml_neg_one_pow_mul _ (sml_omega (2 * j + 2) _ _ (Fin.succ_ne_zero r).symm)
  · rw [← compl_pair]
    have := (sml_pfAlt (F := F) (2 * j + 2) (2 * j)).1 (fun i => (r.succAbove i).succ)
      ((Fin.succ_injective _).comp Fin.succAbove_right_injective)
    exact this
  · have hdet := pfAlt_eq_det (omegaD (R := MvPolynomial (Fin (2 * j + 2) × Fin (2 * j + 2)) F)
      (2 * j + 2)) omegaD_self (variableMatrix F (2 * j + 2) (2 * j + 2))
    have hbasis : pfAlt (omegaD (R := MvPolynomial (Fin (2 * j + 2) × Fin (2 * j + 2)) F)
        (2 * j + 2)) omegaD_self (2 * j + 2)
        (fun i => (Pi.single i (1 : MvPolynomial (Fin (2 * j + 2) × Fin (2 * j + 2)) F) :
          Fin (2 * j + 2) → _)) = 1 :=
      pfAlt_dense_basis (2 * j + 2) (2 * j + 2) ⟨j + 1, by omega⟩ id strictMono_id
    rw [hbasis, one_mul] at hdet
    rw [determinantPolynomial, ← hdet, pfAlt_succ_succ]

end Main

end P2M_964cd7f2

theorem solution {F : Type*} [Field F] (n : ℕ) (hn : 3 ≤ n) (he : Even n) :
    partitionRank (determinantPolynomial F n) ≤ ((n - 1 : ℕ) : ℕ∞) := by
  obtain ⟨r, hr⟩ := he
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨r - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  have h := P2M_964cd7f2.main_decomp (F := F) j hj
  have e : (2 * j + 2 - 1 : ℕ) = 2 * j + 1 := by omega
  rw [e]
  unfold partitionRank
  exact iInf_le (fun r : {r : ℕ // HasPartitionDecomposition
    (determinantPolynomial F (2 * j + 2)) r} => ((r.val : ℕ) : ℕ∞)) ⟨2 * j + 1, h⟩
