-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.fact_5_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:30:29.858772+00:00
-- url     : https://prove2.me/submissions/3d412036-82a3-4605-97bf-6d81f0056af0

import Definitions.hex_3d.hex_30.Def_DetSupportRank_DeterminantSupport_KPolynomials

noncomputable section
open scoped BigOperators

open DetSupportRank.DeterminantSupport

namespace P2M_7392a7c6

open Matrix

section LinAlg
variable {K : Type*} [Field K]

lemma card_eq_rank_add_rank {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n p K) (G : Matrix n m K) (H : Matrix p n K)
    (hAB : A * B = 0) (hid : B * H + G * A = 1) : Fintype.card n = A.rank + B.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have hker : LinearMap.ker A.mulVecLin = LinearMap.range B.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      refine ⟨H *ᵥ v, ?_⟩
      have : (B * H + G * A) *ᵥ v = v := by rw [hid, Matrix.one_mulVec]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero, add_zero] at this
      exact this
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec]
  rw [hker] at h1
  unfold Matrix.rank
  omega

lemma card_eq_rank_of_mul_eq_one {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix m n K) (H : Matrix n m K) (h : A * H = 1) : Fintype.card m = A.rank := by
  apply le_antisymm
  · calc Fintype.card m = (1 : Matrix m m K).rank := (Matrix.rank_one).symm
      _ = (A * H).rank := by rw [h]
      _ ≤ A.rank := Matrix.rank_mul_le_left A H
  · exact Matrix.rank_le_card_height A

lemma sum_subtype_of {β : Type*} [Fintype β] (P : β → Prop) [DecidablePred P] (F : β → K)
    (h : ∀ j, F j ≠ 0 → P j) : ∑ j : {j // P j}, F j = ∑ j, F j := by
  rw [← Finset.sum_filter_of_ne (p := P) (fun j _ hj => h j hj)]
  exact (Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) _).symm

end LinAlg

section Count

variable {K : Type*} [Field K] {Dg : Type*} [DecidableEq Dg] (r : ℕ → ℕ)
  (sh : (i : ℕ) → Fin (r i) → Dg)
  (A : (i : ℕ) → Matrix (Fin (r i)) (Fin (r (i + 1))) K)
  (H : (i : ℕ) → Matrix (Fin (r (i + 1))) (Fin (r i)) K)

/-- The alternating count identity for a graded split-exact complex of finite-dimensional
vector spaces. -/
theorem alt_count (h0 : A 0 * H 0 = 1) (hstep : ∀ i, A (i + 1) * H (i + 1) + H i * A i = 1)
    (hcx : ∀ i, A i * A (i + 1) = 0)
    (hgr : ∀ i k j, A i k j ≠ 0 → sh i k = sh (i + 1) j)
    (L : ℕ) (hvan : r (L + 2) = 0) (u : Dg) :
    ∑ i ∈ Finset.range (L + 1), (-1 : ℤ) ^ i * (Fintype.card {j // sh (i + 1) j = u} : ℤ) =
      (Fintype.card {j // sh 0 j = u} : ℤ) := by
  -- blocks
  set B : (i : ℕ) → Matrix {k // sh i k = u} {j // sh (i + 1) j = u} K :=
    fun i => (A i).submatrix Subtype.val Subtype.val with hB
  set G : (i : ℕ) → Matrix {j // sh (i + 1) j = u} {k // sh i k = u} K :=
    fun i => (H i).submatrix Subtype.val Subtype.val with hG
  have hBG : ∀ i, B i * G i = (A i * H i).submatrix Subtype.val Subtype.val := by
    intro i
    ext a c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, hB, hG]
    apply sum_subtype_of (fun j => sh (i + 1) j = u) (fun j => A i a.1 j * H i j c.1)
    intro j hj
    rw [← a.2]
    exact (hgr i a j (left_ne_zero_of_mul hj)).symm
  have hGB : ∀ i, G i * B i = (H i * A i).submatrix Subtype.val Subtype.val := by
    intro i
    ext a c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, hB, hG]
    apply sum_subtype_of (fun j => sh i j = u) (fun j => H i a.1 j * A i j c.1)
    intro j hj
    rw [← c.2]
    exact hgr i j c (right_ne_zero_of_mul hj)
  have hBB : ∀ i, B i * B (i + 1) = (A i * A (i + 1)).submatrix Subtype.val Subtype.val := by
    intro i
    ext a c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, hB]
    apply sum_subtype_of (fun j => sh (i + 1) j = u) (fun j => A i a.1 j * A (i + 1) j c.1)
    intro j hj
    rw [← a.2]
    exact (hgr i a j (left_ne_zero_of_mul hj)).symm
  have hone : ∀ i, (1 : Matrix (Fin (r i)) (Fin (r i)) K).submatrix
      (Subtype.val : {k // sh i k = u} → Fin (r i)) (Subtype.val : {k // sh i k = u} → Fin (r i))
      = 1 := by
    intro i
    ext a b
    simp [Matrix.one_apply, Subtype.ext_iff]
  -- ranks
  set ρ : ℕ → ℤ := fun i => ((B i).rank : ℤ) with hρ
  have hc0 : (Fintype.card {j // sh 0 j = u} : ℤ) = ρ 0 := by
    have := card_eq_rank_of_mul_eq_one (B 0) (G 0) (by rw [hBG, h0, hone])
    simp only [hρ]
    exact_mod_cast this
  have hc : ∀ i, (Fintype.card {j // sh (i + 1) j = u} : ℤ) = ρ i + ρ (i + 1) := by
    intro i
    have := card_eq_rank_add_rank (B i) (B (i + 1)) (G i) (G (i + 1))
      (by rw [hBB, hcx]; ext a b; simp)
      (by
        rw [hBG, hGB]
        ext a b
        have key : (A (i + 1) * H (i + 1)) a.1 b.1 + (H i * A i) a.1 b.1 =
            (1 : Matrix (Fin (r (i + 1))) (Fin (r (i + 1))) K) a.1 b.1 := by
          rw [← Matrix.add_apply, hstep i]
        simp only [Matrix.add_apply, Matrix.submatrix_apply]
        rw [key]
        simp [Matrix.one_apply, Subtype.ext_iff])
    simp only [hρ]
    exact_mod_cast this
  have htop : ρ (L + 1) = 0 := by
    simp only [hρ]
    have := Matrix.rank_le_card_width (B (L + 1))
    have hcard : Fintype.card {j // sh (L + 1 + 1) j = u} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      constructor
      intro j
      have hv : r (L + 1 + 1) = 0 := hvan
      have h := j.1.isLt
      omega
    omega
  have htel : ∀ N, ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i *
      (Fintype.card {j // sh (i + 1) j = u} : ℤ) = ρ 0 + (-1) ^ N * ρ (N + 1) := by
    intro N
    induction N with
    | zero => simp [hc 0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hc (N + 1), pow_succ]
      ring
  rw [htel L, htop, mul_zero, add_zero, hc0]

end Count

section Homotopy
variable {S : Type*} [CommRing S]

open Classical in
/-- Choose preimages of the columns of `Φ` under `T` (or `0` if none exists). -/
def liftCols {a b c : ℕ} (T : Matrix (Fin c) (Fin b) S) (Φ : Matrix (Fin c) (Fin a) S) :
    Matrix (Fin b) (Fin a) S :=
  Matrix.of fun i j => (if h : ∃ y : Fin b → S, T *ᵥ y = fun l => Φ l j then h.choose else 0) i

lemma mul_liftCols {a b c : ℕ} (T : Matrix (Fin c) (Fin b) S) (Φ : Matrix (Fin c) (Fin a) S)
    (h : ∀ j, ∃ y : Fin b → S, T *ᵥ y = fun l => Φ l j) : T * liftCols T Φ = Φ := by
  ext l j
  rw [Matrix.mul_apply]
  have hj := h j
  have e : (fun i => liftCols T Φ i j) = hj.choose := by
    funext i
    simp only [liftCols, Matrix.of_apply]
    rw [dif_pos hj]
  have := congrFun hj.choose_spec l
  rw [← e] at this
  simpa [Matrix.mulVec, dotProduct] using this

variable (r : ℕ → ℕ) (D : (i : ℕ) → Matrix (Fin (r i)) (Fin (r (i + 1))) S)

/-- A contracting homotopy, built column by column. -/
def homot : (i : ℕ) → Matrix (Fin (r (i + 1))) (Fin (r i)) S
  | 0 => liftCols (D 0) 1
  | i + 1 => liftCols (D (i + 1)) (1 - homot i * D i)

def theta : (i : ℕ) → Matrix (Fin (r i)) (Fin (r i)) S
  | 0 => 0
  | i + 1 => homot r D i * D i

lemma col_mulVec {a b c : ℕ} (M : Matrix (Fin c) (Fin b) S) (N : Matrix (Fin b) (Fin a) S)
    (j : Fin a) : (M *ᵥ fun l => N l j) = fun l => (M * N) l j := by
  funext l
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem homot_spec (hsurj : ∀ x, ∃ y, D 0 *ᵥ y = x)
    (hexact : ∀ i x, D i *ᵥ x = 0 → ∃ y, D (i + 1) *ᵥ y = x)
    (hcx : ∀ i, D i * D (i + 1) = 0) : ∀ i, D i * homot r D i + theta r D i = 1 := by
  intro i
  induction i with
  | zero =>
    simp only [homot, theta, add_zero]
    exact mul_liftCols _ _ (fun j => hsurj _)
  | succ i ih =>
    have hΘ : theta r D i * D i = 0 := by
      cases i with
      | zero => simp [theta]
      | succ i => simp only [theta]; rw [Matrix.mul_assoc, hcx, Matrix.mul_zero]
    have hDH : D i * homot r D i = 1 - theta r D i := eq_sub_of_add_eq ih
    have hex : ∀ j, ∃ y, D (i + 1) *ᵥ y =
        fun l => ((1 : Matrix (Fin (r (i + 1))) (Fin (r (i + 1))) S) - homot r D i * D i) l j := by
      intro j
      apply hexact
      rw [col_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hDH, Matrix.sub_mul,
        Matrix.one_mul, sub_sub_cancel, hΘ]
      funext l
      simp
    simp only [homot, theta]
    rw [mul_liftCols _ _ hex, sub_add_cancel]

end Homotopy

section Resolution

variable {K : Type*} [Field K] {m d k : ℕ} {p : Fin m → Fin d → ℤ} {s : Fin k → Fin d → ℤ}

lemma freePiece_cc {a : ℕ} (s : Fin a → Fin d → ℤ) (u : Fin d → ℤ)
    (v : Fin a → MvPolynomial (Fin m) K) (hv : v ∈ freePiece p s u) (l : Fin a) (hl : s l ≠ u) :
    MvPolynomial.constantCoeff (v l) = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, e, he, rfl⟩ := hx
    by_cases hli : l = i
    · subst hli
      simp only [Pi.single_eq_same]
      rw [MvPolynomial.constantCoeff_monomial]
      split_ifs with he0
      · subst he0
        exfalso
        apply hl
        rw [← he]
        simp [monomialDegree]
      · rfl
    · simp [Pi.single_eq_of_ne hli]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

lemma graded_cc {a b : ℕ} (s' : Fin a → Fin d → ℤ) (s : Fin b → Fin d → ℤ)
    (φ : (Fin a → MvPolynomial (Fin m) K) →ₗ[MvPolynomial (Fin m) K] (Fin b → MvPolynomial (Fin m) K))
    (hφ : PreservesDegrees (freeModuleData p s') (freeModuleData p s) φ) (l : Fin b) (j : Fin a)
    (h : MvPolynomial.constantCoeff (LinearMap.toMatrix' φ l j) ≠ 0) : s l = s' j := by
  by_contra hne
  apply h
  rw [LinearMap.toMatrix'_apply]
  have hsrc : (Pi.single j 1 : Fin a → MvPolynomial (Fin m) K) ∈ freePiece p s' (s' j) :=
    Submodule.subset_span ⟨j, 0, by simp [monomialDegree], by simp⟩
  have hmem : φ (Pi.single j 1) ∈ freePiece p s (s' j) := hφ (s' j) _ hsrc
  exact freePiece_cc s (s' j) _ hmem l hne

variable (R : FiniteGradedResolution p (freeModuleData (K := K) p s))

def rr : ℕ → ℕ
  | 0 => k
  | i + 1 => R.rank i

def shf : (i : ℕ) → Fin (rr R i) → Fin d → ℤ
  | 0 => s
  | i + 1 => R.shift i

def augL : (Fin (R.rank 0) → MvPolynomial (Fin m) K) →ₗ[MvPolynomial (Fin m) K]
    (Fin k → MvPolynomial (Fin m) K) := R.augmentation

def DD : (i : ℕ) → Matrix (Fin (rr R i)) (Fin (rr R (i + 1))) (MvPolynomial (Fin m) K)
  | 0 => LinearMap.toMatrix' (augL R)
  | i + 1 => LinearMap.toMatrix' (R.differential i)

lemma DD_surj : ∀ x, ∃ y, DD R 0 *ᵥ y = x := by
  intro (x : Fin k → MvPolynomial (Fin m) K)
  obtain ⟨y, hy⟩ := R.aug_surjective x
  refine ⟨y, ?_⟩
  show LinearMap.toMatrix' (augL R) *ᵥ y = x
  rw [LinearMap.toMatrix'_mulVec]
  exact hy

lemma DD_exact : ∀ i x, DD R i *ᵥ x = 0 → ∃ y, DD R (i + 1) *ᵥ y = x := by
  intro i
  cases i with
  | zero =>
    intro (x : Fin (R.rank 0) → MvPolynomial (Fin m) K) hx
    have hx' : augL R x = 0 := by
      have : LinearMap.toMatrix' (augL R) *ᵥ x = 0 := hx
      rwa [LinearMap.toMatrix'_mulVec] at this
    have : x ∈ LinearMap.range (R.differential 0) := by
      rw [R.exact_aug]
      exact LinearMap.mem_ker.mpr hx'
    obtain ⟨y, hy⟩ := this
    refine ⟨y, ?_⟩
    show LinearMap.toMatrix' (R.differential 0) *ᵥ y = x
    rw [LinearMap.toMatrix'_mulVec]
    exact hy
  | succ i =>
    intro (x : Fin (R.rank (i + 1)) → MvPolynomial (Fin m) K) hx
    have hx' : R.differential i x = 0 := by
      have : LinearMap.toMatrix' (R.differential i) *ᵥ x = 0 := hx
      rwa [LinearMap.toMatrix'_mulVec] at this
    have : x ∈ LinearMap.range (R.differential (i + 1)) := by
      rw [R.exact_differential i]
      exact LinearMap.mem_ker.mpr hx'
    obtain ⟨y, hy⟩ := this
    refine ⟨y, ?_⟩
    show LinearMap.toMatrix' (R.differential (i + 1)) *ᵥ y = x
    rw [LinearMap.toMatrix'_mulVec]
    exact hy

lemma DD_cx : ∀ i, DD R i * DD R (i + 1) = 0 := by
  intro i
  cases i with
  | zero =>
    show LinearMap.toMatrix' (augL R) * LinearMap.toMatrix' (R.differential 0) = 0
    rw [← LinearMap.toMatrix'_comp]
    have : (augL R).comp (R.differential 0) = 0 := by
      refine LinearMap.ext fun y => ?_
      have : R.differential 0 y ∈ LinearMap.ker R.augmentation := by
        rw [← R.exact_aug]
        exact ⟨y, rfl⟩
      exact LinearMap.mem_ker.mp this
    rw [this, map_zero]
  | succ i =>
    show LinearMap.toMatrix' (R.differential i) * LinearMap.toMatrix' (R.differential (i + 1)) = 0
    rw [← LinearMap.toMatrix'_comp]
    have : (R.differential i).comp (R.differential (i + 1)) = 0 := by
      refine LinearMap.ext fun y => ?_
      have : R.differential (i + 1) y ∈ LinearMap.ker (R.differential i) := by
        rw [← R.exact_differential i]
        exact ⟨y, rfl⟩
      exact LinearMap.mem_ker.mp this
    rw [this, map_zero]

lemma DD_gr : ∀ i k j, MvPolynomial.constantCoeff (DD R i k j) ≠ 0 →
    shf R i k = shf R (i + 1) j := by
  intro i l j h
  cases i with
  | zero => exact graded_cc (R.shift 0) s _ R.augmentation_graded l j h
  | succ i => exact graded_cc (R.shift (i + 1)) (R.shift i) _ (R.differential_graded i) l j h

end Resolution

section Main

variable {K : Type*} [Field K] {m d k : ℕ} {p : Fin m → Fin d → ℤ} {s : Fin k → Fin d → ℤ}

theorem euler_eq (R : FiniteGradedResolution p (freeModuleData (K := K) p s)) :
    resolutionEuler R = ∑ i, AddMonoidAlgebra.single (s i) (1 : ℤ) := by
  classical
  set A : (i : ℕ) → Matrix (Fin (rr R i)) (Fin (rr R (i + 1))) K :=
    fun i => (DD R i).map MvPolynomial.constantCoeff with hA
  set H : (i : ℕ) → Matrix (Fin (rr R (i + 1))) (Fin (rr R i)) K :=
    fun i => (homot (rr R) (DD R) i).map MvPolynomial.constantCoeff with hH
  have hspec := homot_spec (rr R) (DD R) (DD_surj R) (DD_exact R) (DD_cx R)
  have h0 : A 0 * H 0 = 1 := by
    have := hspec 0
    simp only [theta, add_zero] at this
    simp only [hA, hH]
    rw [← Matrix.map_mul, this, Matrix.map_one _ (map_zero _) (map_one _)]
  have hstep : ∀ i, A (i + 1) * H (i + 1) + H i * A i = 1 := by
    intro i
    have := congrArg (fun M => M.map MvPolynomial.constantCoeff) (hspec (i + 1))
    simp only [theta] at this
    simp only [hA, hH]
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    rw [Matrix.map_add _ (map_add _)] at this
    rw [this, Matrix.map_one _ (map_zero _) (map_one _)]
  have hcx : ∀ i, A i * A (i + 1) = 0 := by
    intro i
    simp only [hA]
    rw [← Matrix.map_mul, DD_cx R i, Matrix.map_zero _ (map_zero _)]
  have hgr : ∀ i k j, A i k j ≠ 0 → shf R i k = shf R (i + 1) j :=
    fun i k j h => DD_gr R i k j h
  have hvan : rr R (R.length + 2) = 0 := R.vanishes (R.length + 1) (by omega)
  have key := alt_count (rr R) (shf R) A H h0 hstep hcx hgr R.length hvan
  apply AddMonoidAlgebra.ext
  ext u
  specialize key u
  simp only [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero] at key
  simp only [resolutionEuler, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  exact key

def trivRank (k : ℕ) : ℕ → ℕ
  | 0 => k
  | _ + 1 => 0

def trivShift {k d : ℕ} (s : Fin k → Fin d → ℤ) : (i : ℕ) → Fin (trivRank k i) → Fin d → ℤ
  | 0 => s
  | _ + 1 => fun j => Fin.elim0 j

def trivRes (p : Fin m → Fin d → ℤ) (s : Fin k → Fin d → ℤ) :
    FiniteGradedResolution p (freeModuleData (K := K) p s) where
  length := 0
  rank := trivRank k
  vanishes := by
    intro i hi
    cases i with
    | zero => omega
    | succ i => rfl
  shift := trivShift s
  differential := fun _ => 0
  augmentation := LinearMap.id
  aug_surjective := fun x => ⟨x, rfl⟩
  exact_aug := by
    show LinearMap.range (0 : _ →ₗ[_] _) = LinearMap.ker LinearMap.id
    rw [LinearMap.range_zero, LinearMap.ker_id]
  exact_differential := by
    intro i
    ext x
    simp only [LinearMap.range_zero, LinearMap.ker_zero, Submodule.mem_bot, Submodule.mem_top,
      iff_true]
    funext j
    exact Fin.elim0 j
  differential_graded := by
    intro i u x _
    exact Submodule.zero_mem _
  augmentation_graded := fun u x hx => hx

end Main

end P2M_7392a7c6

open P2M_7392a7c6

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution {K : Type*} [Field K] {m d k : ℕ}
    (p : Fin m → Fin d → ℤ) (s : Fin k → Fin d → ℤ) :
    kPolynomial p (freeModuleData (K := K) p s) =
      ∑ i, AddMonoidAlgebra.single (s i) (1 : ℤ) := by
  unfold kPolynomial
  rw [dif_pos ⟨trivRes p s⟩]
  exact euler_eq _
