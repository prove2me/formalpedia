-- Prove2me | solution 1 for OracleDistill.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:33:48.020475+00:00
-- url     : https://prove2.me/submissions/eeab3856-b69a-4292-a2d3-22a2e63c5e67

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L3K

variable {a b c d ι κ : Type}

theorem krausMap_apply [Fintype a] [Fintype ι] (K : ι → Matrix b a ℂ) (X : Matrix a a ℂ) :
    krausMap K X = ∑ i, K i * X * (K i)ᴴ := rfl

theorem conjChan_apply [Fintype a] (V : Matrix b a ℂ) (X : Matrix a a ℂ) :
    conjChan V X = V * X * Vᴴ := rfl

theorem conjChan_eq_krausMap [Fintype a] (V : Matrix b a ℂ) :
    conjChan V = krausMap (fun _ : Unit => V) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]

theorem krausMap_comp [Fintype a] [Fintype b] [Fintype ι] [Fintype κ]
    (A : ι → Matrix c b ℂ) (B : κ → Matrix b a ℂ) :
    krausMap A ∘ₗ krausMap B = krausMap (fun p : ι × κ => A p.1 * B p.2) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem krausMap_comp_conjChan [Fintype a] [Fintype b] [Fintype ι]
    (A : ι → Matrix c b ℂ) (V : Matrix b a ℂ) :
    krausMap A ∘ₗ conjChan V = krausMap (fun i => A i * V) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem conjChan_comp_krausMap [Fintype a] [Fintype b] [Fintype ι]
    (V : Matrix c b ℂ) (A : ι → Matrix b a ℂ) :
    conjChan V ∘ₗ krausMap A = krausMap (fun i => V * A i) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]

theorem krausMap_equiv [Fintype a] [Fintype ι] [Fintype κ] (e : ι ≃ κ) (K : κ → Matrix b a ℂ) :
    krausMap (fun i => K (e i)) = krausMap K := by
  apply LinearMap.ext; intro X
  simp only [krausMap_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- permutation matrix of an equivalence -/
noncomputable def permMat (e : a ≃ b) : Matrix b a ℂ := Matrix.of fun y x => if y = e x then 1 else 0

theorem sum_ite_equiv [Fintype a] (e : a ≃ b) (y : b) (f : a → ℂ) :
    (∑ x, if y = e x then f x else 0) = f (e.symm y) := by
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx; rw [if_neg]; rintro rfl; simp at hx
  · simp

theorem permMat_mul_apply [Fintype a] (e : a ≃ b) (X : Matrix a c ℂ) (y : b) (z : c) :
    (permMat e * X) y z = X (e.symm y) z := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  exact sum_ite_equiv e y (fun x => X x z)

theorem mul_permMat_conjTranspose_apply [Fintype a] (e : a ≃ b) (X : Matrix c a ℂ) (z : c) (y : b) :
    (X * (permMat e)ᴴ) z y = X z (e.symm y) := by
  simp only [Matrix.mul_apply, permMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : ∀ x, X z x * star (if y = e x then (1 : ℂ) else 0) = if y = e x then X z x else 0 := by
    intro x; split_ifs <;> simp
  simp only [this]
  exact sum_ite_equiv e y (fun x => X z x)

theorem mul_permMat_apply [Fintype a] [Fintype b] (e : a ≃ b) (X : Matrix c b ℂ) (z : c) (x : a) :
    (X * permMat e) z x = X z (e x) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  simp

theorem reindexChan_eq [Fintype a] [Fintype b] (e : a ≃ b) : reindexChan e = conjChan (permMat e) := by
  apply LinearMap.ext; intro X
  ext y y'
  rw [conjChan_apply, mul_permMat_conjTranspose_apply, permMat_mul_apply]
  rfl

theorem krausMap_single_apply [Fintype a] [DecidableEq a] [Fintype ι] (K : ι → Matrix b a ℂ) (x y : a) (i j : b) :
    krausMap K (Matrix.single x y 1) i j = ∑ p, K p i x * star (K p j y) := by
  simp only [krausMap_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  · intro u _ hu
    rw [Finset.sum_eq_zero]; · simp
    intro v _; simp [Ne.symm hu]
  · simp

theorem superop_ext [Fintype a] [DecidableEq a] {Φ Ψ : Superop a b}
    (h : ∀ u v : a, Φ (Matrix.single u v 1) = Ψ (Matrix.single u v 1)) : Φ = Ψ := by
  apply LinearMap.ext; intro X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [map_add, map_add, hp, hq]
  | h_std_basis i j x =>
    have : Matrix.single i j x = x • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h]

theorem tensorMap_single_apply [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (Φ : Superop a b) (Ψ : Superop c d) (u v : a × c) (i j : b × d) :
    tensorMap Φ Ψ (Matrix.single u v 1) i j =
      Φ (Matrix.single u.1 v.1 1) i.1 j.1 * Ψ (Matrix.single u.2 v.2 1) i.2 j.2 := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u.1, Finset.sum_eq_single v.1, Finset.sum_eq_single u.2,
    Finset.sum_eq_single v.2]
  · simp
  all_goals first
    | (intro x _ hx; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        apply Finset.sum_eq_zero; intro w _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | simp

theorem piMap_single_apply {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Φ : ι → Superop α β) (u v : ι → α) (y₁ y₂ : ι → β) :
    piMap Φ (Matrix.single u v 1) y₁ y₂ = ∏ i, Φ i (Matrix.single (u i) (v i) 1) (y₁ i) (y₂ i) := by
  simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro x _ hx; simp [Matrix.single_apply, Ne.symm hx]
  · simp
  · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Ne.symm hx]
  · simp

theorem tensorMap_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    [Fintype κ] (A : ι → Matrix b a ℂ) (B : κ → Matrix d c ℂ) :
    tensorMap (krausMap A) (krausMap B) = krausMap (fun p : ι × κ => A p.1 ⊗ₖ B p.2) := by
  apply superop_ext; intro u v
  ext i j
  rw [tensorMap_single_apply, krausMap_single_apply, krausMap_single_apply, krausMap_single_apply,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [kroneckerMap_apply, star_mul']
  ring

theorem piMap_krausMap {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype κ] (K : ι → κ → Matrix β α ℂ) :
    piMap (fun i => krausMap (K i)) =
      krausMap (fun s : ι → κ => Matrix.of fun (y : ι → β) (x : ι → α) => ∏ i, K i (s i) (y i) (x i)) := by
  apply superop_ext; intro u v
  ext y₁ y₂
  rw [piMap_single_apply, krausMap_single_apply]
  simp only [krausMap_single_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

theorem idS_eq_krausMap [Fintype a] [DecidableEq a] :
    idS a = krausMap (fun _ : Unit => (1 : Matrix a a ℂ)) := by
  apply LinearMap.ext; intro X; simp [krausMap_apply]

theorem tensorMap_id_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (B : ι → Matrix d c ℂ) :
    tensorMap (idS a) (krausMap B) = krausMap (fun i => (1 : Matrix a a ℂ) ⊗ₖ B i) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.punitProd ι).symm (fun p : Unit × ι => (1 : Matrix a a ℂ) ⊗ₖ B p.2)).symm

theorem tensorMap_krausMap_id [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (A : ι → Matrix b a ℂ) :
    tensorMap (krausMap A) (idS c) = krausMap (fun i => A i ⊗ₖ (1 : Matrix c c ℂ)) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.prodPUnit ι).symm (fun p : ι × Unit => A p.1 ⊗ₖ (1 : Matrix c c ℂ))).symm

theorem krausMap_unique [Fintype a] [Fintype ι] [Unique ι] (K : ι → Matrix b a ℂ) :
    krausMap K = conjChan (K default) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]


end L3K

namespace TN

variable {α : Type} [Fintype α]

/-- The squared norm `‖x‖²`. -/
noncomputable def nsq (x : α → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma nsq_nonneg (x : α → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma vnorm_sq (x : α → ℂ) : vnorm x ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)

lemma nsq_zero : nsq (0 : α → ℂ) = 0 := by simp [nsq]

lemma ip_self (x : α → ℂ) : ip x x = ((nsq x : ℝ) : ℂ) := by
  unfold ip nsq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']

lemma ip_conj (x y : α → ℂ) : ip y x = star (ip x y) := by
  unfold ip
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, star_star, mul_comm]

lemma ip_smul_left (c : ℂ) (x y : α → ℂ) : ip (c • x) y = star c * ip x y := by
  unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  simp [star_mul]; ring

lemma ip_smul_right (c : ℂ) (x y : α → ℂ) : ip x (c • y) = c * ip x y := by
  unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  simp; ring

lemma ip_sub_right (x y z : α → ℂ) : ip x (y - z) = ip x y - ip x z := by
  unfold ip; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
  simp; ring

lemma norm_add_sq' (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

lemma nsq_add (x y : α → ℂ) : nsq (x + y) = nsq x + nsq y + 2 * (ip x y).re := by
  unfold nsq ip
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, norm_add_sq']

lemma nsq_sub_le (a b : α → ℂ) : nsq (a - b) ≤ 2 * nsq a + 2 * nsq b := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  have h1 := norm_sub_le (a i) (b i)
  have h2 : 0 ≤ ‖a i - b i‖ := norm_nonneg _
  nlinarith [norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

/-- `P` acts as an orthogonal projection: `P x ⊥ (1 - P) y`. -/
def OrthP (P : Matrix α α ℂ) : Prop := ∀ x y : α → ℂ, (ip (P *ᵥ x) (y - P *ᵥ y)).re = 0

lemma pyth {P : Matrix α α ℂ} (hP : OrthP P) (x : α → ℂ) :
    nsq x = nsq (P *ᵥ x) + nsq (x - P *ᵥ x) := by
  have e : x = P *ᵥ x + (x - P *ᵥ x) := by abel
  conv_lhs => rw [e]
  rw [nsq_add, hP x x]; ring

lemma orth_swap {P : Matrix α α ℂ} (hP : OrthP P) (x y : α → ℂ) :
    (ip (x - P *ᵥ x) (P *ᵥ y)).re = 0 := by
  rw [ip_conj, Complex.star_def, Complex.conj_re]
  exact hP y x

/-- Gao's quantum union bound, in the sharp form with the error term `2‖v - u_m‖²`. -/
lemma gao (P : ℕ → Matrix α α ℂ) (hP : ∀ t, OrthP (P t)) (v : α → ℂ) (u : ℕ → α → ℂ)
    (hu0 : u 0 = v) (hu : ∀ t, u (t + 1) = P t *ᵥ u t) (m : ℕ) :
    nsq v - nsq (u m) + 2 * nsq (v - u m) ≤
      4 * ∑ t ∈ Finset.range m, nsq (v - P t *ᵥ v) := by
  induction m with
  | zero => simp [hu0, nsq_zero]
  | succ m ih =>
    set w := v - u m with hw
    have h1 : nsq (u m) = nsq (u (m + 1)) + nsq (u m - P m *ᵥ u m) := by
      rw [hu]; exact pyth (hP m) (u m)
    have h2 : v - u (m + 1) = (v - P m *ᵥ v) + P m *ᵥ w := by
      rw [hu, hw, Matrix.mulVec_sub]; abel
    have h3 : nsq (v - u (m + 1)) = nsq (v - P m *ᵥ v) + nsq (P m *ᵥ w) := by
      rw [h2, nsq_add, orth_swap (hP m) v w]; ring
    have h4 : nsq w = nsq (P m *ᵥ w) + nsq (w - P m *ᵥ w) := pyth (hP m) w
    have h5 : u m - P m *ᵥ u m = (v - P m *ᵥ v) - (w - P m *ᵥ w) := by
      rw [hw, Matrix.mulVec_sub]; abel
    have h6 : nsq (u m - P m *ᵥ u m) ≤ 2 * nsq (v - P m *ᵥ v) + 2 * nsq (w - P m *ᵥ w) := by
      rw [h5]; exact nsq_sub_le _ _
    rw [Finset.sum_range_succ]
    linarith

lemma proj_mulVec (φ x : α → ℂ) : proj φ *ᵥ x = (ip φ x) • φ := by
  funext i
  simp only [proj, Matrix.mulVec, dotProduct, ip, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma orth_proj {φ : α → ℂ} (hφ : nsq φ = 1) : OrthP (proj φ) := by
  intro x y
  rw [proj_mulVec, proj_mulVec, ip_smul_left, ip_sub_right, ip_smul_right, ip_self, hφ]
  simp

lemma orth_one_sub [DecidableEq α] {P : Matrix α α ℂ} (hP : OrthP P) : OrthP (1 - P) := by
  intro x y
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have : y - (y - P *ᵥ y) = P *ᵥ y := by abel
  rw [this]
  exact orth_swap hP x y


end TN

namespace TN

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The trace norm of a Hermitian matrix is the sum of the absolute eigenvalues. -/
lemma traceNorm_herm (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    traceNorm Y = ∑ i, |hY.eigenvalues i| := by
  set hB := (posSemidef_conjTranspose_mul_self Y).isHermitian with hBdef
  have hYY : Yᴴ * Y = cfc (fun x : ℝ => x ^ 2) Y := by
    rw [hY.eq]
    rw [cfc_pow (fun x : ℝ => x) 2 Y (ha := hY.isSelfAdjoint), cfc_id' ℝ Y (ha := hY.isSelfAdjoint),
      pow_two]
  have h1 : (Yᴴ * Y).charpoly.roots =
      Multiset.map (fun i => (((hY.eigenvalues i) ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hYY, hY.charpoly_cfc_eq, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _))]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  have h2 := hB.roots_charpoly_eq_eigenvalues
  rw [h1] at h2
  have h3 : Multiset.map hB.eigenvalues Finset.univ.val =
      Multiset.map (fun i => (hY.eigenvalues i) ^ 2) Finset.univ.val := by
    apply Multiset.map_injective Complex.ofReal_injective
    rw [Multiset.map_map, Multiset.map_map]
    exact h2.symm
  have h5 : traceNorm Y = ∑ i, Real.sqrt (hB.eigenvalues i) := rfl
  rw [h5]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h4 : Multiset.map (fun i => Real.sqrt (hB.eigenvalues i)) Finset.univ.val =
      Multiset.map Real.sqrt (Multiset.map hB.eigenvalues Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [h4, h3, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  simp [Real.sqrt_sq_eq_abs]

/-- A matrix of numerical radius at most one (real part). -/
def Contr (M : Matrix S S ℂ) : Prop := ∀ v : S → ℂ, |(ip v (M *ᵥ v)).re| ≤ nsq v

lemma ip_adj' (A : Matrix S S ℂ) (v w : S → ℂ) : ip (A *ᵥ v) w = ip v (Aᴴ *ᵥ w) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma spec (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    Y = (hY.eigenvectorUnitary : Matrix S S ℂ) * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) *
      star (hY.eigenvectorUnitary : Matrix S S ℂ) := by
  conv_lhs => rw [hY.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma unit_star_mul (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    star (hY.eigenvectorUnitary : Matrix S S ℂ) * (hY.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
  Unitary.star_mul_self_of_mem hY.eigenvectorUnitary.2

lemma unit_mul_star (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    (hY.eigenvectorUnitary : Matrix S S ℂ) * star (hY.eigenvectorUnitary : Matrix S S ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.2

/-- Hölder-type bound: `|Re tr(M Y)| ≤ ‖Y‖₁` for a contraction `M`. -/
lemma re_trace_le (Y : Matrix S S ℂ) (hY : Y.IsHermitian) (M : Matrix S S ℂ) (hM : Contr M) :
    |(M * Y).trace.re| ≤ traceNorm Y := by
  set U := (hY.eigenvectorUnitary : Matrix S S ℂ) with hU
  have hUU := unit_star_mul Y hY
  rw [← hU] at hUU
  have hYs := spec Y hY
  rw [← hU] at hYs
  have htr : (M * Y).trace = ∑ i, ip (fun a => U a i) (M *ᵥ fun a => U a i) *
      ((hY.eigenvalues i : ℝ) : ℂ) := by
    nth_rewrite 1 [hYs]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc]
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag, Matrix.mul_diagonal]
    congr 1
  have hcol : ∀ i, nsq (fun a => U a i) = 1 := by
    intro i
    have h := congrFun (congrFun hUU i) i
    simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h
    have h2 : ip (fun a => U a i) (fun a => U a i) = 1 := by
      unfold ip; rw [← h]
    rw [ip_self] at h2
    exact_mod_cast h2
  rw [htr, traceNorm_herm Y hY, Complex.re_sum]
  calc |∑ i, (ip (fun a => U a i) (M *ᵥ fun a => U a i) * ((hY.eigenvalues i : ℝ) : ℂ)).re|
      ≤ ∑ i, |(ip (fun a => U a i) (M *ᵥ fun a => U a i) * ((hY.eigenvalues i : ℝ) : ℂ)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |hY.eigenvalues i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
        have := hM (fun a => U a i)
        rw [hcol i] at this
        nlinarith [abs_nonneg (hY.eigenvalues i)]

/-- The sign of a Hermitian matrix attains the trace norm. -/
lemma exists_sign (Y : Matrix S S ℂ) (hY : Y.IsHermitian) :
    ∃ M : Matrix S S ℂ, Contr M ∧ (M * Y).trace.re = traceNorm Y := by
  set U := (hY.eigenvectorUnitary : Matrix S S ℂ) with hU
  have hUU := unit_star_mul Y hY
  have hUU' := unit_mul_star Y hY
  rw [← hU] at hUU hUU'
  have hYs := spec Y hY
  rw [← hU] at hYs
  let sg : S → ℂ := fun i => if 0 ≤ hY.eigenvalues i then 1 else -1
  refine ⟨U * diagonal sg * star U, ?_, ?_⟩
  · intro v
    have h1 : ip v ((U * diagonal sg * star U) *ᵥ v) =
        ip (star U *ᵥ v) (diagonal sg *ᵥ (star U *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have key := ip_adj' (Uᴴ) v (diagonal sg *ᵥ (star U *ᵥ v))
      rw [Matrix.conjTranspose_conjTranspose] at key
      rw [← key]
      rfl
    rw [h1]
    set w := star U *ᵥ v with hw
    have h2 : nsq w = nsq v := by
      have := ip_adj' (star U) v w
      have h3 : ip w w = ip v v := by
        rw [hw, ip_adj', Matrix.mulVec_mulVec]
        rw [show (star U)ᴴ = U by rw [star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]]
        rw [hUU', Matrix.one_mulVec]
      rw [ip_self, ip_self] at h3
      exact_mod_cast h3
    rw [← h2]
    unfold ip nsq
    rw [Complex.re_sum]
    calc |∑ i, (star (w i) * (diagonal sg *ᵥ w) i).re|
        ≤ ∑ i, |(star (w i) * (diagonal sg *ᵥ w) i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖w i‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Matrix.mulVec_diagonal]
          have hn : (star (w i) * (sg i * w i)) = sg i * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
            push_cast; ring
          rw [hn]
          simp only [sg]
          have hx : (0 : ℝ) ≤ ‖w i‖ ^ 2 := by positivity
          split_ifs
          · rw [one_mul, Complex.ofReal_re, abs_of_nonneg hx]
          · rw [neg_one_mul, Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_nonneg hx]
  · have htr : (U * diagonal sg * star U * Y).trace =
        ∑ i, sg i * ((hY.eigenvalues i : ℝ) : ℂ) := by
      conv_lhs => rw [hYs]
      have : U * diagonal sg * star U * (U * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) * star U) =
          U * (diagonal sg * diagonal (fun i => ((hY.eigenvalues i : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
      rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [htr, traceNorm_herm Y hY, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sg]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push_neg at h; simp [abs_of_neg h]

lemma tn_nonneg {β : Type} [Fintype β] [DecidableEq β] (Y : Matrix β β ℂ) : 0 ≤ traceNorm Y :=
  Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

lemma tn_sub (Y Z : Matrix S S ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y - Z) ≤ traceNorm Y + traceNorm Z := by
  obtain ⟨M, hM, hMe⟩ := exists_sign (Y - Z) (hY.sub hZ)
  rw [← hMe, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have h1 := re_trace_le Y hY M hM
  have h2 := re_trace_le Z hZ M hM
  have h3 := le_abs_self ((M * Y).trace.re)
  have h4 := neg_abs_le ((M * Z).trace.re)
  linarith

lemma tn_add (Y Z : Matrix S S ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y + Z) ≤ traceNorm Y + traceNorm Z := by
  obtain ⟨M, hM, hMe⟩ := exists_sign (Y + Z) (hY.add hZ)
  rw [← hMe, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := re_trace_le Y hY M hM
  have h2 := re_trace_le Z hZ M hM
  have h3 := le_abs_self ((M * Y).trace.re)
  have h4 := le_abs_self ((M * Z).trace.re)
  linarith

lemma herm_kraus {ι : Type} [Fintype ι] (K : ι → Matrix S S ℂ) (Y : Matrix S S ℂ)
    (hY : Y.IsHermitian) : (krausMap K Y).IsHermitian := by
  simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hY.eq,
    Matrix.mul_assoc]

lemma ip_sum_right' {ι : Type} [Fintype ι] (v : S → ℂ) (w : ι → S → ℂ) :
    ∑ i, ip v (w i) = ip v (∑ i, w i) := by
  unfold ip
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_apply, Finset.mul_sum]

lemma kraus_complete {ι : Type} [Fintype ι] (K : ι → Matrix S S ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (v : S → ℂ) : ∑ i, nsq (K i *ᵥ v) = nsq v := by
  have h2 : ((∑ i, nsq (K i *ᵥ v) : ℝ) : ℂ) = ((nsq v : ℝ) : ℂ) := by
    push_cast
    simp_rw [← ip_self, ip_adj', Matrix.mulVec_mulVec]
    rw [ip_sum_right' v (fun i => ((K i)ᴴ * K i) *ᵥ v), ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
  exact_mod_cast h2

/-- Kraus channels contract the trace norm of Hermitian matrices. -/
lemma tn_kraus {ι : Type} [Fintype ι] (K : ι → Matrix S S ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (Y : Matrix S S ℂ) (hY : Y.IsHermitian) : traceNorm (krausMap K Y) ≤ traceNorm Y := by
  obtain ⟨M, hM, hMe⟩ := exists_sign _ (herm_kraus K Y hY)
  have htr : (M * krausMap K Y).trace = ((∑ i, (K i)ᴴ * M * K i) * Y).trace := by
    simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hC : Contr (∑ i, (K i)ᴴ * M * K i) := by
    intro v
    have e1 : ip v ((∑ i, (K i)ᴴ * M * K i) *ᵥ v) = ∑ i, ip (K i *ᵥ v) (M *ᵥ (K i *ᵥ v)) := by
      rw [Matrix.sum_mulVec, ← ip_sum_right']
      apply Finset.sum_congr rfl; intro i _
      rw [ip_adj', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e1, Complex.re_sum, ← kraus_complete K hK v]
    calc |∑ i, (ip (K i *ᵥ v) (M *ᵥ (K i *ᵥ v))).re|
        ≤ ∑ i, |(ip (K i *ᵥ v) (M *ᵥ (K i *ᵥ v))).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, nsq (K i *ᵥ v) := Finset.sum_le_sum fun i _ => hM _
  rw [← hMe, htr]
  exact le_trans (le_abs_self _) (re_trace_le Y hY _ hC)

end TN

namespace TN

lemma density_kraus {β ι : Type} [Fintype β] [DecidableEq β] [Fintype ι] (K : ι → Matrix β β ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (ρ : Matrix β β ℂ) (hρ : IsDensity ρ) :
    IsDensity (krausMap K ρ) := by
  constructor
  · simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk]
    exact Matrix.posSemidef_sum _ (fun i _ => hρ.1.mul_mul_conjTranspose_same (K i))
  · simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum]
    have : ∀ i, (K i * ρ * (K i)ᴴ).trace = ((K i)ᴴ * K i * ρ).trace := by
      intro i
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [this, ← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul]
    exact hρ.2

lemma tn_density {β : Type} [Fintype β] [DecidableEq β] (ρ : Matrix β β ℂ) (hρ : IsDensity ρ) :
    traceNorm ρ = 1 := by
  obtain ⟨hpsd, htr⟩ := hρ
  have h := traceNorm_herm ρ hpsd.1
  rw [h]
  simp_rw [abs_of_nonneg (hpsd.eigenvalues_nonneg _)]
  have h2 := hpsd.1.trace_eq_sum_eigenvalues
  have h3 : ((∑ i, hpsd.1.eigenvalues i : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]; exact h2.symm.trans htr
  exact_mod_cast h3

lemma kron_complete {β γ ι : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype ι] (K : ι → Matrix β β ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (K i ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix γ γ ℂ)) = 1 := by
  have : ∀ i, (K i ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix γ γ ℂ)) =
      ((K i)ᴴ * K i) ⊗ₖ (1 : Matrix γ γ ℂ) := by
    intro i
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  simp_rw [this]
  ext ⟨a, c⟩ ⟨b, d⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul, ← Matrix.sum_apply, hK]
  by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [Matrix.one_apply, hab, hcd]

lemma density_tensor {β : Type} [Fintype β] [DecidableEq β] (Λ : Superop β β) (hΛ : IsChannel Λ)
    (k : ℕ) (ρ : Matrix (β × Fin k) (β × Fin k) ℂ) (hρ : IsDensity ρ) :
    IsDensity (tensorMap Λ (idS (Fin k)) ρ) := by
  obtain ⟨n, K, hK, rfl⟩ := hΛ
  rw [L3K.tensorMap_krausMap_id]
  exact density_kraus _ (kron_complete K hK) ρ hρ

lemma herm_density {β : Type} [Fintype β] {ρ : Matrix β β ℂ} (hρ : IsDensity ρ) :
    ρ.IsHermitian := hρ.1.isHermitian

end TN


namespace G

open TN

section rect

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma ip_adj2 (A : Matrix b a ℂ) (v : a → ℂ) (w : b → ℂ) : ip (A *ᵥ v) w = ip v (Aᴴ *ᵥ w) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma ip_sum_right2 {α ι : Type} [Fintype α] [Fintype ι] (v : α → ℂ) (w : ι → α → ℂ) :
    ∑ i, ip v (w i) = ip v (∑ i, w i) := by
  unfold ip
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_apply, Finset.mul_sum]

lemma kraus_complete2 {ι : Type} [Fintype ι] (K : ι → Matrix b a ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (v : a → ℂ) : ∑ i, nsq (K i *ᵥ v) = nsq v := by
  have h2 : ((∑ i, nsq (K i *ᵥ v) : ℝ) : ℂ) = ((nsq v : ℝ) : ℂ) := by
    push_cast
    simp_rw [← ip_self, ip_adj2, Matrix.mulVec_mulVec]
    rw [ip_sum_right2 v (fun i => ((K i)ᴴ * K i) *ᵥ v), ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
  exact_mod_cast h2

lemma herm_kraus2 {ι : Type} [Fintype ι] (K : ι → Matrix b a ℂ) (Y : Matrix a a ℂ)
    (hY : Y.IsHermitian) : (krausMap K Y).IsHermitian := by
  simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hY.eq,
    Matrix.mul_assoc]

lemma tn_kraus2 {ι : Type} [Fintype ι] (K : ι → Matrix b a ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (Y : Matrix a a ℂ) (hY : Y.IsHermitian) : traceNorm (krausMap K Y) ≤ traceNorm Y := by
  obtain ⟨M, hM, hMe⟩ := exists_sign _ (herm_kraus2 K Y hY)
  have htr : (M * krausMap K Y).trace = ((∑ i, (K i)ᴴ * M * K i) * Y).trace := by
    simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hC : Contr (∑ i, (K i)ᴴ * M * K i) := by
    intro v
    have e1 : ip v ((∑ i, (K i)ᴴ * M * K i) *ᵥ v) = ∑ i, ip (K i *ᵥ v) (M *ᵥ (K i *ᵥ v)) := by
      rw [Matrix.sum_mulVec, ← ip_sum_right2]
      apply Finset.sum_congr rfl; intro i _
      rw [ip_adj2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e1, Complex.re_sum, ← kraus_complete2 K hK v]
    calc |∑ i, (ip (K i *ᵥ v) (M *ᵥ (K i *ᵥ v))).re|
        ≤ ∑ i, |(ip (K i *ᵥ v) (M *ᵥ (K i *ᵥ v))).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, nsq (K i *ᵥ v) := Finset.sum_le_sum fun i _ => hM _
  rw [← hMe, htr]
  exact le_trans (le_abs_self _) (re_trace_le Y hY _ hC)

lemma density_kraus2 {ι : Type} [Fintype ι] (K : ι → Matrix b a ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (ρ : Matrix a a ℂ) (hρ : IsDensity ρ) :
    IsDensity (krausMap K ρ) := by
  constructor
  · simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk]
    exact Matrix.posSemidef_sum _ (fun i _ => hρ.1.mul_mul_conjTranspose_same (K i))
  · simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum]
    have : ∀ i, (K i * ρ * (K i)ᴴ).trace = ((K i)ᴴ * K i * ρ).trace := by
      intro i
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [this, ← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul]
    exact hρ.2

lemma expand_apply2 (Φ : Superop a b) (σ : Matrix a a ℂ) (i j : b) :
    Φ σ i j = ∑ a₁, ∑ a₂, σ a₁ a₂ * Φ (single a₁ a₂ 1) i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single σ]
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro a₂ _
  have : single a₁ a₂ (σ a₁ a₂) = σ a₁ a₂ • single a₁ a₂ (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, Matrix.smul_apply, smul_eq_mul]

end rect

section tensor

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {R : Type} [Fintype R] [DecidableEq R]

lemma kron_complete2 {ι : Type} [Fintype ι] (K : ι → Matrix b a ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (K i ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
  have : ∀ i, (K i ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix R R ℂ)) =
      ((K i)ᴴ * K i) ⊗ₖ (1 : Matrix R R ℂ) := by
    intro i
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  simp_rw [this]
  ext ⟨x, c⟩ ⟨y, d⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul, ← Matrix.sum_apply, hK]
  by_cases hxy : x = y <;> by_cases hcd : c = d <;> simp [Matrix.one_apply, hxy, hcd]

lemma tensor_kraus (Λ : Superop a b) (hΛ : IsChannel Λ) :
    ∃ (k : ℕ) (K : Fin k → Matrix (b × R) (a × R) ℂ), ∑ i, (K i)ᴴ * K i = 1 ∧
      tensorMap Λ (idS R) = krausMap K := by
  obtain ⟨k, K, hK, rfl⟩ := hΛ
  exact ⟨k, fun i => K i ⊗ₖ (1 : Matrix R R ℂ), kron_complete2 K hK, L3K.tensorMap_krausMap_id K⟩

lemma tensor_channel (Λ : Superop a b) (hΛ : IsChannel Λ) : IsChannel (tensorMap Λ (idS R)) :=
  tensor_kraus Λ hΛ

lemma density_tensor2 (Λ : Superop a b) (hΛ : IsChannel Λ) (ρ : Matrix (a × R) (a × R) ℂ)
    (hρ : IsDensity ρ) : IsDensity (tensorMap Λ (idS R) ρ) := by
  obtain ⟨k, K, hK, he⟩ := tensor_kraus (R := R) Λ hΛ
  rw [he]; exact density_kraus2 K hK ρ hρ

lemma herm_tensor (Λ : Superop a b) (hΛ : IsChannel Λ) (Y : Matrix (a × R) (a × R) ℂ)
    (hY : Y.IsHermitian) : (tensorMap Λ (idS R) Y).IsHermitian := by
  obtain ⟨k, K, hK, he⟩ := tensor_kraus (R := R) Λ hΛ
  rw [he]; exact herm_kraus2 K Y hY

lemma tn_tensor (Λ : Superop a b) (hΛ : IsChannel Λ) (Y : Matrix (a × R) (a × R) ℂ)
    (hY : Y.IsHermitian) : traceNorm (tensorMap Λ (idS R) Y) ≤ traceNorm Y := by
  obtain ⟨k, K, hK, he⟩ := tensor_kraus (R := R) Λ hΛ
  rw [he]; exact tn_kraus2 K hK Y hY

lemma tensor_id_apply (Φ : Superop a b) (X : Matrix (a × R) (a × R) ℂ) (i j : b × R) :
    tensorMap Φ (idS R) X i j = ∑ a₁, ∑ a₂, X (a₁, i.2) (a₂, j.2) * Φ (single a₁ a₂ 1) i.1 j.1 := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, idS, LinearMap.id_apply]
  apply Finset.sum_congr rfl; intro a₁ _
  apply Finset.sum_congr rfl; intro a₂ _
  rw [Finset.sum_eq_single i.2]
  · rw [Finset.sum_eq_single j.2]
    · simp
    · intro c _ hc; simp [Matrix.single_apply, hc]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero; intro c' _
    simp [Matrix.single_apply, hc]
  · simp

lemma tensor_sub2 (Λ₁ Λ₂ : Superop a b) (X : Matrix (a × R) (a × R) ℂ) :
    tensorMap (Λ₁ - Λ₂) (idS R) X = tensorMap Λ₁ (idS R) X - tensorMap Λ₂ (idS R) X := by
  ext i j
  rw [Matrix.sub_apply, tensor_id_apply, tensor_id_apply, tensor_id_apply]
  simp only [LinearMap.sub_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma swap3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_comm]

lemma swap4 {α β : Type} [Fintype α] [Fintype β] (F : α → α → β → β → ℂ) :
    ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, F a₁ a₂ b₁ b₂ = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, F a₁ a₂ b₁ b₂ := by
  have h1 : ∀ a₁, ∑ a₂, ∑ b₁, ∑ b₂, F a₁ a₂ b₁ b₂ = ∑ b₁, ∑ b₂, ∑ a₂, F a₁ a₂ b₁ b₂ :=
    fun a₁ => swap3 (fun a₂ b₁ b₂ => F a₁ a₂ b₁ b₂)
  simp_rw [h1]
  exact swap3 (fun a₁ b₁ b₂ => ∑ a₂, F a₁ a₂ b₁ b₂)

lemma tensor_comp {c : Type} [Fintype c] [DecidableEq c] (Θ : Superop b c) (Φ : Superop a b)
    (X : Matrix (a × R) (a × R) ℂ) :
    tensorMap (Θ ∘ₗ Φ) (idS R) X = tensorMap Θ (idS R) (tensorMap Φ (idS R) X) := by
  ext i j
  rw [tensor_id_apply, tensor_id_apply]
  simp_rw [tensor_id_apply, LinearMap.comp_apply]
  simp_rw [expand_apply2 Θ (Φ _) i.1 j.1]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [swap4]
  apply Finset.sum_congr rfl; intro b₁ _
  apply Finset.sum_congr rfl; intro b₂ _
  apply Finset.sum_congr rfl; intro a₁ _
  apply Finset.sum_congr rfl; intro a₂ _
  ring

end tensor

end G

namespace G

open TN

section dn

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma dnorm_bdd2 (Λ₁ Λ₂ : Superop a b) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    BddAbove {t : ℝ | ∃ (k : ℕ) (ρ : Matrix (a × Fin k) (a × Fin k) ℂ), IsDensity ρ ∧
      t = traceNorm (tensorMap (Λ₁ - Λ₂) (idS (Fin k)) ρ)} := by
  refine ⟨2, ?_⟩
  rintro t ⟨k, ρ, hρ, rfl⟩
  rw [tensor_sub2]
  have dA := density_tensor2 Λ₁ h1 ρ hρ
  have dB := density_tensor2 Λ₂ h2 ρ hρ
  have := tn_sub _ _ dA.1.isHermitian dB.1.isHermitian
  rw [tn_density _ dA, tn_density _ dB] at this
  linarith

lemma le_dnorm (Φ : Superop a b)
    (hB : BddAbove {t : ℝ | ∃ (k : ℕ) (ρ : Matrix (a × Fin k) (a × Fin k) ℂ), IsDensity ρ ∧
      t = traceNorm (tensorMap Φ (idS (Fin k)) ρ)})
    (k : ℕ) (ρ : Matrix (a × Fin k) (a × Fin k) ℂ) (hρ : IsDensity ρ) :
    traceNorm (tensorMap Φ (idS (Fin k)) ρ) ≤ dnorm Φ :=
  le_csSup hB ⟨k, ρ, hρ, rfl⟩

lemma dnorm_le (Φ : Superop a b) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (k : ℕ) (ρ : Matrix (a × Fin k) (a × Fin k) ℂ), IsDensity ρ →
      traceNorm (tensorMap Φ (idS (Fin k)) ρ) ≤ c) : dnorm Φ ≤ c := by
  unfold dnorm
  apply Real.sSup_le _ hc
  rintro t ⟨k, ρ, hρ, rfl⟩
  exact h k ρ hρ

lemma dnorm_nonneg (Φ : Superop a b) : 0 ≤ dnorm Φ := by
  unfold dnorm
  apply Real.sSup_nonneg
  rintro t ⟨k, ρ, hρ, rfl⟩
  exact tn_nonneg _

end dn

section reidx

lemma tn_submatrix_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix β β ℂ) (hX : X.IsHermitian) (e : α ≃ β) :
    traceNorm X ≤ traceNorm (X.submatrix e e) := by
  obtain ⟨M, hM, hMe⟩ := exists_sign _ hX
  have hM' : Contr (M.submatrix e e) := by
    intro v
    set w : β → ℂ := fun x => v (e.symm x) with hw
    have e1 : ip v (M.submatrix e e *ᵥ v) = ip w (M *ᵥ w) := by
      unfold ip
      rw [← Equiv.sum_comp e.symm]
      apply Finset.sum_congr rfl; intro x _
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply, hw]
      congr 1
      rw [← Equiv.sum_comp e.symm]
      simp
    have e2 : nsq v = nsq w := by
      unfold nsq
      rw [← Equiv.sum_comp e.symm]
    rw [e1, e2]; exact hM w
  have htr : (M.submatrix e e * X.submatrix e e).trace = (M * X).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl; intro x _
    rw [← Equiv.sum_comp e.symm]
    simp
  rw [← hMe, ← htr]
  exact le_trans (le_abs_self _) (re_trace_le _ (hX.submatrix e) _ hM')

lemma tn_submatrix {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix β β ℂ) (hX : X.IsHermitian) (e : α ≃ β) :
    traceNorm (X.submatrix e e) = traceNorm X := by
  apply le_antisymm _ (tn_submatrix_le X hX e)
  have := tn_submatrix_le (X.submatrix e e) (hX.submatrix e) e.symm
  rw [Matrix.submatrix_submatrix] at this
  simpa using this

lemma density_submatrix {α β : Type} [Fintype α] [Fintype β] (ρ : Matrix β β ℂ)
    (hρ : IsDensity ρ) (e : α ≃ β) : IsDensity (ρ.submatrix e e) := by
  refine ⟨hρ.1.submatrix e, ?_⟩
  have : (ρ.submatrix e e).trace = ρ.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun x => ρ x x)
  rw [this]; exact hρ.2

/-- Conjugation by an isometry does not decrease the trace norm. -/
lemma tn_embed_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix α α ℂ) (hX : X.IsHermitian) (P : Matrix β α ℂ) (hP : Pᴴ * P = 1) :
    traceNorm X ≤ traceNorm (P * X * Pᴴ) := by
  obtain ⟨M, hM, hMe⟩ := exists_sign _ hX
  have hnorm : ∀ w : α → ℂ, nsq (P *ᵥ w) = nsq w := by
    intro w
    have h : ip (P *ᵥ w) (P *ᵥ w) = ip w w := by
      rw [ip_adj2, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
    rw [ip_self, ip_self] at h
    exact_mod_cast h
  have hproj : ∀ v : β → ℂ, nsq (Pᴴ *ᵥ v) ≤ nsq v := by
    intro v
    have hO : OrthP (P * Pᴴ) := by
      intro x y
      have : (P * Pᴴ) *ᵥ x = P *ᵥ (Pᴴ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      rw [this, ip_adj2, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP,
        Matrix.one_mul, sub_self]
      simp [ip]
    have h := pyth hO v
    have h2 : nsq ((P * Pᴴ) *ᵥ v) = nsq (Pᴴ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, hnorm]
    have h3 := nsq_nonneg (v - (P * Pᴴ) *ᵥ v)
    linarith
  have hC : Contr (P * M * Pᴴ) := by
    intro v
    have e1 : ip v ((P * M * Pᴴ) *ᵥ v) = ip (Pᴴ *ᵥ v) (M *ᵥ (Pᴴ *ᵥ v)) := by
      rw [ip_adj2, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [e1]
    exact le_trans (hM _) (hproj v)
  have htr : (P * M * Pᴴ * (P * X * Pᴴ)).trace = (M * X).trace := by
    have : P * M * Pᴴ * (P * X * Pᴴ) = P * (M * X) * Pᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᴴ P, hP, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hH : (P * X * Pᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.eq, Matrix.mul_assoc]
  rw [← hMe, ← htr]
  exact le_trans (le_abs_self _) (re_trace_le _ hH _ hC)

end reidx

end G

namespace G

open TN

section parts

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma part1 (Λ₁ Λ₂ : Superop a b) (R : Type) [Fintype R] [DecidableEq R]
    (ρ : Matrix (a × R) (a × R) ℂ) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) (hρ : IsDensity ρ) :
    traceNorm (tensorMap Λ₁ (idS R) ρ - tensorMap Λ₂ (idS R) ρ) ≤ dnorm (Λ₁ - Λ₂) := by
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let E : a × Fin (Fintype.card R) ≃ a × R := Equiv.prodCongr (Equiv.refl a) e.symm
  let Eb : b × Fin (Fintype.card R) ≃ b × R := Equiv.prodCongr (Equiv.refl b) e.symm
  have hρ' := density_submatrix ρ hρ E
  have hT : tensorMap (Λ₁ - Λ₂) (idS (Fin (Fintype.card R))) (ρ.submatrix E E) =
      (tensorMap (Λ₁ - Λ₂) (idS R) ρ).submatrix Eb Eb := by
    ext i j
    rw [Matrix.submatrix_apply, tensor_id_apply, tensor_id_apply]
    rfl
  have hH : (tensorMap (Λ₁ - Λ₂) (idS R) ρ).IsHermitian := by
    rw [tensor_sub2]
    exact (density_tensor2 Λ₁ h1 ρ hρ).1.isHermitian.sub (density_tensor2 Λ₂ h2 ρ hρ).1.isHermitian
  rw [← tensor_sub2, ← tn_submatrix _ hH Eb, ← hT]
  exact le_dnorm _ (dnorm_bdd2 Λ₁ Λ₂ h1 h2) _ _ hρ'

lemma part2 (Λ : Superop a b) (R : Type) [Fintype R] [DecidableEq R]
    (ρ σ : Matrix (a × R) (a × R) ℂ) (hΛ : IsChannel Λ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    traceNorm (tensorMap Λ (idS R) ρ - tensorMap Λ (idS R) σ) ≤ traceNorm (ρ - σ) := by
  rw [← map_sub]
  exact tn_tensor Λ hΛ _ (hρ.1.isHermitian.sub hσ.1.isHermitian)

lemma part3 (Λ₁ Λ₂ : Superop a b) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    dnorm (Λ₁ - Λ₂) ≤ 2 := by
  apply dnorm_le _ 2 (by norm_num)
  intro k ρ hρ
  rw [tensor_sub2]
  have dA := density_tensor2 Λ₁ h1 ρ hρ
  have dB := density_tensor2 Λ₂ h2 ρ hρ
  have := tn_sub _ _ dA.1.isHermitian dB.1.isHermitian
  rw [tn_density _ dA, tn_density _ dB] at this
  linarith

lemma herm_diff (Λ₁ Λ₂ : Superop a b) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) (k : ℕ)
    (ρ : Matrix (a × Fin k) (a × Fin k) ℂ) (hρ : IsDensity ρ) :
    (tensorMap (Λ₁ - Λ₂) (idS (Fin k)) ρ).IsHermitian := by
  rw [tensor_sub2]
  exact (density_tensor2 Λ₁ h1 ρ hρ).1.isHermitian.sub (density_tensor2 Λ₂ h2 ρ hρ).1.isHermitian

lemma tn_sum_smul {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (D : ι → Matrix α α ℂ) (hD : ∀ i, (D i).IsHermitian) :
    traceNorm (∑ i, ((p i : ℝ) : ℂ) • D i) ≤ ∑ i, p i * traceNorm (D i) := by
  have hH : (∑ i, ((p i : ℝ) : ℂ) • D i).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.conjTranspose_smul, (hD i).eq, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨M, hM, hMe⟩ := exists_sign _ hH
  rw [← hMe, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_le_sum; intro i _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (re_trace_le _ (hD i) M hM)) (hp i)

lemma part4 {ι : Type} [Fintype ι] (p : ι → ℝ) (Λs : ι → Superop a b) (Λ : Superop a b)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hΛs : ∀ i, IsChannel (Λs i)) (hΛ : IsChannel Λ) :
    dnorm ((∑ i, ((p i : ℝ) : ℂ) • Λs i) - Λ) ≤ ∑ i, p i * dnorm (Λs i - Λ) := by
  apply dnorm_le _ _ (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (dnorm_nonneg _)))
  intro k ρ hρ
  have hp1' : ∑ i, ((p i : ℝ) : ℂ) = 1 := by exact_mod_cast hp1
  have hexp : tensorMap ((∑ i, ((p i : ℝ) : ℂ) • Λs i) - Λ) (idS (Fin k)) ρ =
      ∑ i, ((p i : ℝ) : ℂ) • tensorMap (Λs i - Λ) (idS (Fin k)) ρ := by
    ext x y
    rw [tensor_id_apply, Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, tensor_id_apply]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum]
    rw [swap3]
    apply Finset.sum_congr rfl; intro a₁ _
    apply Finset.sum_congr rfl; intro a₂ _
    set L := Λ (single a₁ a₂ 1) x.1 y.1
    rw [show ρ (a₁, x.2) (a₂, y.2) * (∑ i, ((p i : ℝ) : ℂ) * Λs i (single a₁ a₂ 1) x.1 y.1 - L) =
        ρ (a₁, x.2) (a₂, y.2) * (∑ i, ((p i : ℝ) : ℂ) * Λs i (single a₁ a₂ 1) x.1 y.1 -
          (∑ i, ((p i : ℝ) : ℂ)) * L) by rw [hp1', one_mul]]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    ring
  rw [hexp]
  calc traceNorm (∑ i, ((p i : ℝ) : ℂ) • tensorMap (Λs i - Λ) (idS (Fin k)) ρ)
      ≤ ∑ i, p i * traceNorm (tensorMap (Λs i - Λ) (idS (Fin k)) ρ) :=
        tn_sum_smul p hp _ (fun i => herm_diff _ _ (hΛs i) hΛ k ρ hρ)
    _ ≤ ∑ i, p i * dnorm (Λs i - Λ) := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul_of_nonneg_left
          (le_dnorm _ (dnorm_bdd2 _ _ (hΛs i) hΛ) k ρ hρ) (hp i)

lemma part5 (Λ₁ Λ₂ Λ₃ : Superop a b) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂)
    (h3 : IsChannel Λ₃) : dnorm (Λ₁ - Λ₃) ≤ dnorm (Λ₁ - Λ₂) + dnorm (Λ₂ - Λ₃) := by
  apply dnorm_le _ _ (add_nonneg (dnorm_nonneg _) (dnorm_nonneg _))
  intro k ρ hρ
  have : tensorMap (Λ₁ - Λ₃) (idS (Fin k)) ρ =
      tensorMap (Λ₁ - Λ₂) (idS (Fin k)) ρ + tensorMap (Λ₂ - Λ₃) (idS (Fin k)) ρ := by
    rw [tensor_sub2, tensor_sub2, tensor_sub2]; abel
  rw [this]
  calc traceNorm (tensorMap (Λ₁ - Λ₂) (idS (Fin k)) ρ + tensorMap (Λ₂ - Λ₃) (idS (Fin k)) ρ)
      ≤ traceNorm (tensorMap (Λ₁ - Λ₂) (idS (Fin k)) ρ) +
          traceNorm (tensorMap (Λ₂ - Λ₃) (idS (Fin k)) ρ) :=
        tn_add _ _ (herm_diff _ _ h1 h2 k ρ hρ) (herm_diff _ _ h2 h3 k ρ hρ)
    _ ≤ dnorm (Λ₁ - Λ₂) + dnorm (Λ₂ - Λ₃) :=
        add_le_add (le_dnorm _ (dnorm_bdd2 _ _ h1 h2) k ρ hρ)
          (le_dnorm _ (dnorm_bdd2 _ _ h2 h3) k ρ hρ)

lemma part6 {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Θ : Superop b c) (Λ₁ Λ₂ : Superop a b) (Ψ : Superop d a)
    (hΘ : IsChannel Θ) (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) (hΨ : IsChannel Ψ) :
    dnorm (Θ ∘ₗ Λ₁ ∘ₗ Ψ - Θ ∘ₗ Λ₂ ∘ₗ Ψ) ≤ dnorm (Λ₁ - Λ₂) := by
  apply dnorm_le _ _ (dnorm_nonneg _)
  intro k ρ hρ
  rw [tensor_sub2, tensor_comp, tensor_comp, tensor_comp, tensor_comp, ← map_sub]
  set ρ' := tensorMap Ψ (idS (Fin k)) ρ
  have hρ' : IsDensity ρ' := density_tensor2 Ψ hΨ ρ hρ
  have hH : (tensorMap Λ₁ (idS (Fin k)) ρ' - tensorMap Λ₂ (idS (Fin k)) ρ').IsHermitian :=
    (density_tensor2 Λ₁ h1 ρ' hρ').1.isHermitian.sub (density_tensor2 Λ₂ h2 ρ' hρ').1.isHermitian
  calc traceNorm (tensorMap Θ (idS (Fin k))
        (tensorMap Λ₁ (idS (Fin k)) ρ' - tensorMap Λ₂ (idS (Fin k)) ρ'))
      ≤ traceNorm (tensorMap Λ₁ (idS (Fin k)) ρ' - tensorMap Λ₂ (idS (Fin k)) ρ') :=
        tn_tensor Θ hΘ _ hH
    _ = traceNorm (tensorMap (Λ₁ - Λ₂) (idS (Fin k)) ρ') := by rw [tensor_sub2]
    _ ≤ dnorm (Λ₁ - Λ₂) := le_dnorm _ (dnorm_bdd2 Λ₁ Λ₂ h1 h2) k ρ' hρ'

end parts

end G

namespace G

open TN

section p7

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {B : Type} [Fintype B] [DecidableEq B]

lemma nested_apply (Λ : Superop a b) (k : ℕ) (X : Matrix ((a × B) × Fin k) ((a × B) × Fin k) ℂ)
    (i j : (b × B) × Fin k) :
    tensorMap (tensorMap Λ (idS B)) (idS (Fin k)) X i j =
      ∑ a₁, ∑ a₂, X ((a₁, i.1.2), i.2) ((a₂, j.1.2), j.2) * Λ (single a₁ a₂ 1) i.1.1 j.1.1 := by
  rw [tensor_id_apply]
  simp_rw [tensor_id_apply]
  simp only [Finset.mul_sum]
  rw [swap4]
  apply Finset.sum_congr rfl; intro a₁ _
  apply Finset.sum_congr rfl; intro a₂ _
  rw [Finset.sum_eq_single (a₁, i.1.2)]
  · rw [Finset.sum_eq_single (a₂, j.1.2)]
    · simp
    · intro x _ hx
      have : (single (a₁, i.1.2) x (1 : ℂ)) (a₁, i.1.2) (a₂, j.1.2) = 0 := by
        rw [Matrix.single_apply]; simp only [true_and]; rw [if_neg hx]
      rw [this]; ring
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero; intro x' _
    have : (single x x' (1 : ℂ)) (a₁, i.1.2) (a₂, j.1.2) = 0 := by
      rw [Matrix.single_apply]; rw [if_neg (fun h => hx h.1)]
    rw [this]; ring
  · simp

/-- The isometry `|x, c⟩ ↦ |x, b₀, c⟩`. -/
noncomputable def emb (α : Type) (k : ℕ) (b0 : B) : Matrix ((α × B) × Fin k) (α × Fin k) ℂ :=
  Matrix.of fun x y => if x.1.1 = y.1 ∧ x.1.2 = b0 ∧ x.2 = y.2 then 1 else 0

lemma emb_iso {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (b0 : B) :
    (emb α k b0)ᴴ * emb α k b0 = 1 := by
  ext y y'
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, emb, Matrix.of_apply]
  rw [Finset.sum_eq_single ((y.1, b0), y.2)]
  · by_cases h : y = y'
    · subst h; simp
    · rw [Matrix.one_apply_ne h]
      simp
      intro h1 h2
      exact h (Prod.ext h1 h2)
  · intro x _ hx
    have : ¬ (x.1.1 = y.1 ∧ x.1.2 = b0 ∧ x.2 = y.2) := by
      rintro ⟨h1, h2, h3⟩; apply hx
      obtain ⟨⟨x1, x2⟩, x3⟩ := x
      simp only at h1 h2 h3
      rw [h1, h2, h3]
    simp [this]
  · simp

lemma emb_apply {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (b0 : B)
    (X : Matrix (α × Fin k) (α × Fin k) ℂ) (x y : (α × B) × Fin k) :
    (emb α k b0 * X * (emb α k b0)ᴴ) x y =
      if x.1.2 = b0 ∧ y.1.2 = b0 then X (x.1.1, x.2) (y.1.1, y.2) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, emb, Matrix.of_apply]
  rw [Finset.sum_eq_single (y.1.1, y.2)]
  · rw [Finset.sum_eq_single (x.1.1, x.2)]
    · by_cases hx : x.1.2 = b0 <;> by_cases hy : y.1.2 = b0 <;> simp [hx, hy]
    · intro u _ hu
      have : ¬ (x.1.1 = u.1 ∧ x.1.2 = b0 ∧ x.2 = u.2) := by
        rintro ⟨h1, -, h3⟩; exact hu (Prod.ext h1.symm h3.symm)
      simp [this]
    · simp
  · intro v _ hv
    have : ¬ (y.1.1 = v.1 ∧ y.1.2 = b0 ∧ y.2 = v.2) := by
      rintro ⟨h1, -, h3⟩; exact hv (Prod.ext h1.symm h3.symm)
    simp [this]
  · simp

lemma part7 (Λ₁ Λ₂ : Superop a b) [Nonempty B] (h1 : IsChannel Λ₁) (h2 : IsChannel Λ₂) :
    dnorm (tensorMap Λ₁ (idS B) - tensorMap Λ₂ (idS B)) = dnorm (Λ₁ - Λ₂) := by
  have hc1 := tensor_channel (R := B) Λ₁ h1
  have hc2 := tensor_channel (R := B) Λ₂ h2
  apply le_antisymm
  · apply dnorm_le _ _ (dnorm_nonneg _)
    intro k ρ hρ
    let E : a × (B × Fin k) ≃ (a × B) × Fin k := (Equiv.prodAssoc a B (Fin k)).symm
    let Eb : b × (B × Fin k) ≃ (b × B) × Fin k := (Equiv.prodAssoc b B (Fin k)).symm
    have hρ' := density_submatrix ρ hρ E
    have hkey : ∀ Λ : Superop a b, tensorMap (tensorMap Λ (idS B)) (idS (Fin k)) ρ =
        (tensorMap Λ (idS (B × Fin k)) (ρ.submatrix E E)).submatrix Eb.symm Eb.symm := by
      intro Λ
      ext i j
      rw [nested_apply, Matrix.submatrix_apply, tensor_id_apply]
      rfl
    have hH : (tensorMap Λ₁ (idS (B × Fin k)) (ρ.submatrix E E) -
        tensorMap Λ₂ (idS (B × Fin k)) (ρ.submatrix E E)).IsHermitian :=
      (density_tensor2 Λ₁ h1 _ hρ').1.isHermitian.sub (density_tensor2 Λ₂ h2 _ hρ').1.isHermitian
    have hsub : ((tensorMap Λ₁ (idS (B × Fin k))) (ρ.submatrix E E)).submatrix Eb.symm Eb.symm -
        ((tensorMap Λ₂ (idS (B × Fin k))) (ρ.submatrix E E)).submatrix Eb.symm Eb.symm =
        (tensorMap Λ₁ (idS (B × Fin k)) (ρ.submatrix E E) -
          tensorMap Λ₂ (idS (B × Fin k)) (ρ.submatrix E E)).submatrix Eb.symm Eb.symm := by
      ext x y; simp
    rw [tensor_sub2, hkey, hkey, hsub, tn_submatrix _ hH Eb.symm]
    exact part1 Λ₁ Λ₂ (B × Fin k) _ h1 h2 hρ'
  · apply dnorm_le _ _ (dnorm_nonneg _)
    intro k ρ hρ
    obtain ⟨b0⟩ := ‹Nonempty B›
    set ρ'' := emb a k b0 * ρ * (emb a k b0)ᴴ with hρ''
    have hd : IsDensity ρ'' := by
      have h := density_kraus2 (fun _ : Unit => emb a k b0) (by simp [emb_iso]) ρ hρ
      simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_unique,
        Finset.sum_singleton] at h
      exact h
    have hkey : ∀ Λ : Superop a b, tensorMap (tensorMap Λ (idS B)) (idS (Fin k)) ρ'' =
        emb b k b0 * tensorMap Λ (idS (Fin k)) ρ * (emb b k b0)ᴴ := by
      intro Λ
      ext i j
      rw [nested_apply, emb_apply, tensor_id_apply]
      simp_rw [hρ'', emb_apply]
      by_cases hi : i.1.2 = b0 <;> by_cases hj : j.1.2 = b0 <;> simp [hi, hj]
    have hH : (tensorMap Λ₁ (idS (Fin k)) ρ - tensorMap Λ₂ (idS (Fin k)) ρ).IsHermitian :=
      (density_tensor2 Λ₁ h1 _ hρ).1.isHermitian.sub (density_tensor2 Λ₂ h2 _ hρ).1.isHermitian
    calc traceNorm (tensorMap (Λ₁ - Λ₂) (idS (Fin k)) ρ)
        = traceNorm (tensorMap Λ₁ (idS (Fin k)) ρ - tensorMap Λ₂ (idS (Fin k)) ρ) := by
          rw [tensor_sub2]
      _ ≤ traceNorm (emb b k b0 * (tensorMap Λ₁ (idS (Fin k)) ρ - tensorMap Λ₂ (idS (Fin k)) ρ) *
          (emb b k b0)ᴴ) := tn_embed_le _ hH _ (emb_iso k b0)
      _ = traceNorm (tensorMap (tensorMap Λ₁ (idS B) - tensorMap Λ₂ (idS B)) (idS (Fin k)) ρ'') := by
          rw [tensor_sub2, hkey, hkey, Matrix.mul_sub, Matrix.sub_mul]
      _ ≤ dnorm (tensorMap Λ₁ (idS B) - tensorMap Λ₂ (idS B)) :=
          le_dnorm _ (dnorm_bdd2 _ _ hc1 hc2) k ρ'' hd

end p7

end G

namespace L14K

variable {a b c d ι κ : Type}

theorem krausMap_apply [Fintype a] [Fintype ι] (K : ι → Matrix b a ℂ) (X : Matrix a a ℂ) :
    krausMap K X = ∑ i, K i * X * (K i)ᴴ := rfl

theorem conjChan_apply [Fintype a] (V : Matrix b a ℂ) (X : Matrix a a ℂ) :
    conjChan V X = V * X * Vᴴ := rfl

theorem conjChan_eq_krausMap [Fintype a] (V : Matrix b a ℂ) :
    conjChan V = krausMap (fun _ : Unit => V) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]

theorem krausMap_comp [Fintype a] [Fintype b] [Fintype ι] [Fintype κ]
    (A : ι → Matrix c b ℂ) (B : κ → Matrix b a ℂ) :
    krausMap A ∘ₗ krausMap B = krausMap (fun p : ι × κ => A p.1 * B p.2) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem krausMap_comp_conjChan [Fintype a] [Fintype b] [Fintype ι]
    (A : ι → Matrix c b ℂ) (V : Matrix b a ℂ) :
    krausMap A ∘ₗ conjChan V = krausMap (fun i => A i * V) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem conjChan_comp_krausMap [Fintype a] [Fintype b] [Fintype ι]
    (V : Matrix c b ℂ) (A : ι → Matrix b a ℂ) :
    conjChan V ∘ₗ krausMap A = krausMap (fun i => V * A i) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, krausMap_apply, conjChan_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]

theorem krausMap_equiv [Fintype a] [Fintype ι] [Fintype κ] (e : ι ≃ κ) (K : κ → Matrix b a ℂ) :
    krausMap (fun i => K (e i)) = krausMap K := by
  apply LinearMap.ext; intro X
  simp only [krausMap_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- permutation matrix of an equivalence -/
noncomputable def permMat (e : a ≃ b) : Matrix b a ℂ := Matrix.of fun y x => if y = e x then 1 else 0

theorem sum_ite_equiv [Fintype a] (e : a ≃ b) (y : b) (f : a → ℂ) :
    (∑ x, if y = e x then f x else 0) = f (e.symm y) := by
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx; rw [if_neg]; rintro rfl; simp at hx
  · simp

theorem permMat_mul_apply [Fintype a] (e : a ≃ b) (X : Matrix a c ℂ) (y : b) (z : c) :
    (permMat e * X) y z = X (e.symm y) z := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  exact sum_ite_equiv e y (fun x => X x z)

theorem mul_permMat_conjTranspose_apply [Fintype a] (e : a ≃ b) (X : Matrix c a ℂ) (z : c) (y : b) :
    (X * (permMat e)ᴴ) z y = X z (e.symm y) := by
  simp only [Matrix.mul_apply, permMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : ∀ x, X z x * star (if y = e x then (1 : ℂ) else 0) = if y = e x then X z x else 0 := by
    intro x; split_ifs <;> simp
  simp only [this]
  exact sum_ite_equiv e y (fun x => X z x)

theorem mul_permMat_apply [Fintype a] [Fintype b] (e : a ≃ b) (X : Matrix c b ℂ) (z : c) (x : a) :
    (X * permMat e) z x = X z (e x) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  simp

theorem reindexChan_eq [Fintype a] [Fintype b] (e : a ≃ b) : reindexChan e = conjChan (permMat e) := by
  apply LinearMap.ext; intro X
  ext y y'
  rw [conjChan_apply, mul_permMat_conjTranspose_apply, permMat_mul_apply]
  rfl

theorem krausMap_single_apply [Fintype a] [DecidableEq a] [Fintype ι] (K : ι → Matrix b a ℂ) (x y : a) (i j : b) :
    krausMap K (Matrix.single x y 1) i j = ∑ p, K p i x * star (K p j y) := by
  simp only [krausMap_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  · intro u _ hu
    rw [Finset.sum_eq_zero]; · simp
    intro v _; simp [Ne.symm hu]
  · simp

theorem superop_ext [Fintype a] [DecidableEq a] {Φ Ψ : Superop a b}
    (h : ∀ u v : a, Φ (Matrix.single u v 1) = Ψ (Matrix.single u v 1)) : Φ = Ψ := by
  apply LinearMap.ext; intro X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [map_add, map_add, hp, hq]
  | h_std_basis i j x =>
    have : Matrix.single i j x = x • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h]

theorem tensorMap_single_apply [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c]
    (Φ : Superop a b) (Ψ : Superop c d) (u v : a × c) (i j : b × d) :
    tensorMap Φ Ψ (Matrix.single u v 1) i j =
      Φ (Matrix.single u.1 v.1 1) i.1 j.1 * Ψ (Matrix.single u.2 v.2 1) i.2 j.2 := by
  simp only [tensorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u.1, Finset.sum_eq_single v.1, Finset.sum_eq_single u.2,
    Finset.sum_eq_single v.2]
  · simp
  all_goals first
    | (intro x _ hx; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | (intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _;
        apply Finset.sum_eq_zero; intro w _; simp [Matrix.single_apply, Prod.ext_iff, hx, Ne.symm hx])
    | simp

theorem piMap_single_apply {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Φ : ι → Superop α β) (u v : ι → α) (y₁ y₂ : ι → β) :
    piMap Φ (Matrix.single u v 1) y₁ y₂ = ∏ i, Φ i (Matrix.single (u i) (v i) 1) (y₁ i) (y₂ i) := by
  simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro x _ hx; simp [Matrix.single_apply, Ne.symm hx]
  · simp
  · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Matrix.single_apply, Ne.symm hx]
  · simp

theorem tensorMap_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    [Fintype κ] (A : ι → Matrix b a ℂ) (B : κ → Matrix d c ℂ) :
    tensorMap (krausMap A) (krausMap B) = krausMap (fun p : ι × κ => A p.1 ⊗ₖ B p.2) := by
  apply superop_ext; intro u v
  ext i j
  rw [tensorMap_single_apply, krausMap_single_apply, krausMap_single_apply, krausMap_single_apply,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [kroneckerMap_apply, star_mul']
  ring

theorem piMap_krausMap {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype κ] (K : ι → κ → Matrix β α ℂ) :
    piMap (fun i => krausMap (K i)) =
      krausMap (fun s : ι → κ => Matrix.of fun (y : ι → β) (x : ι → α) => ∏ i, K i (s i) (y i) (x i)) := by
  apply superop_ext; intro u v
  ext y₁ y₂
  rw [piMap_single_apply, krausMap_single_apply]
  simp only [krausMap_single_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

theorem idS_eq_krausMap [Fintype a] [DecidableEq a] :
    idS a = krausMap (fun _ : Unit => (1 : Matrix a a ℂ)) := by
  apply LinearMap.ext; intro X; simp [krausMap_apply]

theorem tensorMap_id_krausMap [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (B : ι → Matrix d c ℂ) :
    tensorMap (idS a) (krausMap B) = krausMap (fun i => (1 : Matrix a a ℂ) ⊗ₖ B i) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.punitProd ι).symm (fun p : Unit × ι => (1 : Matrix a a ℂ) ⊗ₖ B p.2)).symm

theorem tensorMap_krausMap_id [Fintype a] [Fintype c] [DecidableEq a] [DecidableEq c] [Fintype ι]
    (A : ι → Matrix b a ℂ) :
    tensorMap (krausMap A) (idS c) = krausMap (fun i => A i ⊗ₖ (1 : Matrix c c ℂ)) := by
  rw [idS_eq_krausMap, tensorMap_krausMap]
  exact (krausMap_equiv (Equiv.prodPUnit ι).symm (fun p : ι × Unit => A p.1 ⊗ₖ (1 : Matrix c c ℂ))).symm

theorem krausMap_unique [Fintype a] [Fintype ι] [Unique ι] (K : ι → Matrix b a ℂ) :
    krausMap K = conjChan (K default) := by
  apply LinearMap.ext; intro X
  simp [krausMap_apply, conjChan_apply]


end L14K

namespace L14

variable {α : Type} [Fintype α]

/-- The squared norm `‖x‖²`. -/
noncomputable def nsq (x : α → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma nsq_nonneg (x : α → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma vnorm_sq (x : α → ℂ) : vnorm x ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)

lemma nsq_zero : nsq (0 : α → ℂ) = 0 := by simp [nsq]

lemma ip_self (x : α → ℂ) : ip x x = ((nsq x : ℝ) : ℂ) := by
  unfold ip nsq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']

lemma ip_conj (x y : α → ℂ) : ip y x = star (ip x y) := by
  unfold ip
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, star_star, mul_comm]

lemma ip_smul_left (c : ℂ) (x y : α → ℂ) : ip (c • x) y = star c * ip x y := by
  unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  simp [star_mul]; ring

lemma ip_smul_right (c : ℂ) (x y : α → ℂ) : ip x (c • y) = c * ip x y := by
  unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  simp; ring

lemma ip_sub_right (x y z : α → ℂ) : ip x (y - z) = ip x y - ip x z := by
  unfold ip; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
  simp; ring

lemma norm_add_sq' (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

lemma nsq_add (x y : α → ℂ) : nsq (x + y) = nsq x + nsq y + 2 * (ip x y).re := by
  unfold nsq ip
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, norm_add_sq']

lemma nsq_sub_le (a b : α → ℂ) : nsq (a - b) ≤ 2 * nsq a + 2 * nsq b := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  have h1 := norm_sub_le (a i) (b i)
  have h2 : 0 ≤ ‖a i - b i‖ := norm_nonneg _
  nlinarith [norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

/-- `P` acts as an orthogonal projection: `P x ⊥ (1 - P) y`. -/
def OrthP (P : Matrix α α ℂ) : Prop := ∀ x y : α → ℂ, (ip (P *ᵥ x) (y - P *ᵥ y)).re = 0

lemma pyth {P : Matrix α α ℂ} (hP : OrthP P) (x : α → ℂ) :
    nsq x = nsq (P *ᵥ x) + nsq (x - P *ᵥ x) := by
  have e : x = P *ᵥ x + (x - P *ᵥ x) := by abel
  conv_lhs => rw [e]
  rw [nsq_add, hP x x]; ring

lemma orth_swap {P : Matrix α α ℂ} (hP : OrthP P) (x y : α → ℂ) :
    (ip (x - P *ᵥ x) (P *ᵥ y)).re = 0 := by
  rw [ip_conj, Complex.star_def, Complex.conj_re]
  exact hP y x

/-- Gao's quantum union bound, in the sharp form with the error term `2‖v - u_m‖²`. -/
lemma gao (P : ℕ → Matrix α α ℂ) (hP : ∀ t, OrthP (P t)) (v : α → ℂ) (u : ℕ → α → ℂ)
    (hu0 : u 0 = v) (hu : ∀ t, u (t + 1) = P t *ᵥ u t) (m : ℕ) :
    nsq v - nsq (u m) + 2 * nsq (v - u m) ≤
      4 * ∑ t ∈ Finset.range m, nsq (v - P t *ᵥ v) := by
  induction m with
  | zero => simp [hu0, nsq_zero]
  | succ m ih =>
    set w := v - u m with hw
    have h1 : nsq (u m) = nsq (u (m + 1)) + nsq (u m - P m *ᵥ u m) := by
      rw [hu]; exact pyth (hP m) (u m)
    have h2 : v - u (m + 1) = (v - P m *ᵥ v) + P m *ᵥ w := by
      rw [hu, hw, Matrix.mulVec_sub]; abel
    have h3 : nsq (v - u (m + 1)) = nsq (v - P m *ᵥ v) + nsq (P m *ᵥ w) := by
      rw [h2, nsq_add, orth_swap (hP m) v w]; ring
    have h4 : nsq w = nsq (P m *ᵥ w) + nsq (w - P m *ᵥ w) := pyth (hP m) w
    have h5 : u m - P m *ᵥ u m = (v - P m *ᵥ v) - (w - P m *ᵥ w) := by
      rw [hw, Matrix.mulVec_sub]; abel
    have h6 : nsq (u m - P m *ᵥ u m) ≤ 2 * nsq (v - P m *ᵥ v) + 2 * nsq (w - P m *ᵥ w) := by
      rw [h5]; exact nsq_sub_le _ _
    rw [Finset.sum_range_succ]
    linarith

lemma proj_mulVec (φ x : α → ℂ) : proj φ *ᵥ x = (ip φ x) • φ := by
  funext i
  simp only [proj, Matrix.mulVec, dotProduct, ip, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma orth_proj {φ : α → ℂ} (hφ : nsq φ = 1) : OrthP (proj φ) := by
  intro x y
  rw [proj_mulVec, proj_mulVec, ip_smul_left, ip_sub_right, ip_smul_right, ip_self, hφ]
  simp

lemma orth_one_sub [DecidableEq α] {P : Matrix α α ℂ} (hP : OrthP P) : OrthP (1 - P) := by
  intro x y
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have : y - (y - P *ᵥ y) = P *ᵥ y := by abel
  rw [this]
  exact orth_swap hP x y

section spec

variable {n : ℕ}

lemma sgn_prod (a z : Bits n) :
    sgn a z = ∏ i, (if (a i && z i) = true then (-1 : ℂ) else 1) := by
  unfold sgn
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma sgn_mul (a b z : Bits n) : sgn a z * sgn b z = sgn (xorB a b) z := by
  rw [sgn_prod, sgn_prod, sgn_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases z i <;> simp

lemma star_sgn (a z : Bits n) : star (sgn a z) = sgn a z := by
  unfold sgn; simp

lemma norm_sgn (a z : Bits n) : ‖sgn a z‖ = 1 := by
  unfold sgn; simp

lemma zStr_mulVec (a : Bits n) (x : Bits n → ℂ) (z : Bits n) :
    (zStr a *ᵥ x) z = sgn a z * x z := by
  unfold zStr; rw [Matrix.mulVec_diagonal]

lemma nsq_z (a : Bits n) (x : Bits n → ℂ) : nsq (zStr a *ᵥ x) = nsq x := by
  unfold nsq
  apply Finset.sum_congr rfl
  intro z _
  rw [zStr_mulVec, norm_mul, norm_sgn, one_mul]

lemma zStr_mul (a b : Bits n) : zStr a * zStr b = zStr (xorB a b) := by
  unfold zStr
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  exact sgn_mul a b z

lemma ip_z (a b : Bits n) (x : Bits n → ℂ) :
    ip (zStr a *ᵥ x) (zStr b *ᵥ x) = ip x (zStr (xorB a b) *ᵥ x) := by
  unfold ip
  apply Finset.sum_congr rfl
  intro z _
  rw [zStr_mulVec, zStr_mulVec, zStr_mulVec, star_mul, star_sgn, ← sgn_mul]
  ring

lemma xorB_comm (a b : Bits n) : xorB a b = xorB b a := by
  funext i; unfold xorB; cases a i <;> cases b i <;> rfl

lemma xorB_self (a : Bits n) : xorB a a = zeroB n := by
  funext i; unfold xorB zeroB; cases a i <;> rfl

lemma zStr_zero : zStr (zeroB n) = 1 := by
  unfold zStr
  rw [← Matrix.diagonal_one]
  congr 1
  funext z
  unfold sgn dotB zeroB
  simp

lemma weight_zeroB : weight (zeroB n) = 0 := by
  unfold weight zeroB; simp

lemma weight_pos_of_ne (a b : Bits n) (h : a ≠ b) : 1 ≤ weight (xorB a b) := by
  by_contra hc
  push_neg at hc
  have h0 : weight (xorB a b) = 0 := by omega
  unfold weight at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  apply h
  funext i
  have := h0 (Finset.mem_univ i)
  unfold xorB at this
  cases ha : a i <;> cases hb : b i <;> simp_all

lemma weight_xor_le (a b : Bits n) : weight (xorB a b) ≤ weight a + weight b := by
  unfold weight
  calc (Finset.univ.filter fun i => xorB a b i = true).card
      ≤ ((Finset.univ.filter fun i => a i = true) ∪ (Finset.univ.filter fun i => b i = true)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        unfold xorB at hi
        cases ha : a i <;> cases hb : b i <;> simp_all
    _ ≤ _ := Finset.card_union_le _ _

/-- Consequences of the EOC. -/
lemma eoc_unit {Θ : Bits n → ℂ} {r : ℕ} (h : EOC Θ r) : nsq Θ = 1 := by
  have := h (zeroB n) (zeroB n) (by rw [weight_zeroB]; omega) (by rw [weight_zeroB]; omega)
  rw [if_pos rfl, zStr_zero, Matrix.mul_one, Matrix.one_mulVec, ip_self] at this
  exact_mod_cast this

lemma eoc_orth {Θ : Bits n → ℂ} {r : ℕ} (h : EOC Θ r) (a b : Bits n) (ha : weight a ≤ r)
    (hb : weight b ≤ r) (hab : a ≠ b) : ip (zStr a *ᵥ Θ) (zStr b *ᵥ Θ) = 0 := by
  have := h a b ha hb
  rw [if_neg hab, zStr_mul] at this
  rw [ip_z]; exact this

lemma eoc_vanish {Θ : Bits n → ℂ} {r : ℕ} (h : EOC Θ r) (c : Bits n) (hc1 : 1 ≤ weight c)
    (hc2 : weight c ≤ 2 * r) : ip Θ (zStr c *ᵥ Θ) = 0 := by
  obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => c i = true) (n := min (weight c) r) (min_le_left _ _)
  set a : Bits n := fun i => decide (i ∈ A) with ha
  set b : Bits n := xorB c a with hb
  have hwa : weight a = min (weight c) r := by
    unfold weight
    have : (Finset.univ.filter fun i => a i = true) = A := by ext i; simp [ha]
    rw [this, hAcard]; rfl
  have hab : xorB a b = c := by
    funext i; rw [hb]; unfold xorB; cases a i <;> cases c i <;> simp
  have hwb : weight b ≤ r := by
    have hsuppb : (Finset.univ.filter fun i => b i = true) =
        (Finset.univ.filter fun i => c i = true) \ A := by
      ext i
      simp only [hb, ha, xorB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      by_cases hi : i ∈ A
      · have := hA hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [hi, this]
      · simp [hi]
    unfold weight
    rw [hsuppb, Finset.card_sdiff_of_subset hA, hAcard]
    have : (Finset.univ.filter fun i => c i = true).card = weight c := rfl
    omega
  have hne : a ≠ b := by
    intro hab'
    rw [hab', xorB_self] at hab
    rw [← hab, weight_zeroB] at hc1
    omega
  have := eoc_orth h a b (by rw [hwa]; exact min_le_right _ _) hwb hne
  rw [ip_z, hab] at this
  exact this

lemma unit_z {Θ : Bits n → ℂ} (hΘ : nsq Θ = 1) (a : Bits n) : nsq (zStr a *ᵥ Θ) = 1 := by
  rw [nsq_z, hΘ]

lemma testProj_orth {Θ : Bits n → ℂ} (hΘ : nsq Θ = 1) (a : Bits n) : OrthP (testProj Θ a) :=
  orth_proj (unit_z hΘ a)

lemma rejProd_zero (Θ : Bits n → ℂ) (ord : List (Bits n)) : rejProd Θ (ord.take 0) = 1 := by
  simp [rejProd]

lemma rejProd_succ (Θ : Bits n → ℂ) (ord : List (Bits n)) (k : ℕ) (hk : k < ord.length) :
    rejProd Θ (ord.take (k + 1)) = (1 - testProj Θ ord[k]) * rejProd Θ (ord.take k) := by
  unfold rejProd
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one]

end spec


section main

variable {n : ℕ}

lemma nsq_smul (c : ℂ) (x : Bits n → ℂ) : nsq (c • x) = ‖c‖ ^ 2 * nsq x := by
  unfold nsq; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Completeness of the sequential test: the outcome probabilities sum to `‖v‖²`. -/
lemma complete (Θ : Bits n → ℂ) (hΘ : nsq Θ = 1) (ord : List (Bits n)) (v : Bits n → ℂ) :
    ∑ o : Option (Fin ord.length), nsq (measOp Θ ord o *ᵥ v) = nsq v := by
  have hstep : ∀ k (hk : k < ord.length), nsq (rejProd Θ (ord.take k) *ᵥ v) =
      nsq (testProj Θ ord[k] *ᵥ (rejProd Θ (ord.take k) *ᵥ v)) +
        nsq (rejProd Θ (ord.take (k + 1)) *ᵥ v) := by
    intro k hk
    rw [rejProd_succ Θ ord k hk, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact pyth (testProj_orth hΘ _) _
  rw [Fintype.sum_option]
  have h1 : ∀ k : Fin ord.length, nsq (measOp Θ ord (some k) *ᵥ v) =
      nsq (rejProd Θ (ord.take k.val) *ᵥ v) - nsq (rejProd Θ (ord.take (k.val + 1)) *ᵥ v) := by
    intro k
    have := hstep k.val k.isLt
    simp only [measOp, ← Matrix.mulVec_mulVec, List.get_eq_getElem]
    linarith
  rw [Finset.sum_congr rfl (fun k _ => h1 k)]
  rw [Fin.sum_univ_eq_sum_range (fun k => nsq (rejProd Θ (ord.take k) *ᵥ v) -
    nsq (rejProd Θ (ord.take (k + 1)) *ᵥ v)) ord.length]
  rw [Finset.sum_range_sub', rejProd_zero, Matrix.one_mulVec]
  simp only [measOp, List.take_length]
  ring

end main



section meas

variable {n : ℕ}

/-- The sequential test identifies a correctable error exactly (case 1 of Lemma 16). -/
lemma meas_exact (Θs : Bits n → ℂ) (r rseq : ℕ) (hr : r ≤ rseq) (hEOC : EOC Θs r)
    (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) (e : Bits n) (hw : weight e ≤ r)
    (o : Option (Fin ord.length)) :
    measOp Θs ord o *ᵥ (zStr e *ᵥ Θs) =
      if (∃ k : Fin ord.length, o = some k ∧ k.val = ord.idxOf e) then zStr e *ᵥ Θs else 0 := by
  have hΘ := eoc_unit hEOC
  obtain ⟨hnd, hmem, hpw⟩ := hord
  set v := zStr e *ᵥ Θs with hvdef
  have hv : nsq v = 1 := unit_z hΘ e
  have hPe : testProj Θs e *ᵥ v = v := by
    have : testProj Θs e = proj v := rfl
    rw [this, proj_mulVec, ip_self, hv]; simp
  have he : e ∈ ord := (hmem e).mpr (le_trans hw hr)
  set K := ord.idxOf e with hKdef
  have hK : K < ord.length := List.idxOf_lt_length_of_mem he
  have hget : ord[K] = e := List.getElem_idxOf hK
  have hpos : ∀ t (ht : t < K), ord[t]'(lt_trans ht hK) ≠ e ∧
      weight (ord[t]'(lt_trans ht hK)) ≤ weight e := by
    intro t ht
    constructor
    · intro h
      have := List.get_idxOf hnd ⟨t, lt_trans ht hK⟩
      simp only [List.get_eq_getElem] at this
      rw [h] at this
      omega
    · have := hpw.rel_get_of_lt (a := ⟨t, lt_trans ht hK⟩) (b := ⟨ord.idxOf e, hK⟩) ht
      simp only [List.get_eq_getElem, List.getElem_idxOf] at this
      exact this
  have hA : ∀ k (hk : k ≤ K), rejProd Θs (ord.take k) *ᵥ v = v := by
    intro k hk
    induction k with
    | zero => rw [rejProd_zero, Matrix.one_mulVec]
    | succ k ih =>
      have hkK : k < K := by omega
      rw [rejProd_succ Θs ord k (lt_trans hkK hK), ← Matrix.mulVec_mulVec, ih (by omega),
        Matrix.sub_mulVec, Matrix.one_mulVec]
      obtain ⟨hne, hwt⟩ := hpos k hkK
      unfold testProj
      rw [proj_mulVec, eoc_orth hEOC _ _ (le_trans hwt hw) hw hne]
      simp
  have hB : ∀ k, K < k → k ≤ ord.length → rejProd Θs (ord.take k) *ᵥ v = 0 := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rw [rejProd_succ Θs ord k (by omega), ← Matrix.mulVec_mulVec]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk1) with h | h
      · subst h
        rw [hA K le_rfl, Matrix.sub_mulVec, Matrix.one_mulVec, hget, hPe, sub_self]
      · rw [ih h (by omega), Matrix.mulVec_zero]
  cases o with
  | none =>
    have hn : ¬ (∃ k : Fin ord.length, (none : Option (Fin ord.length)) = some k ∧ k.val = K) := by
      rintro ⟨k, hk, -⟩; cases hk
    rw [if_neg hn]
    simp only [measOp]
    have := hB ord.length hK le_rfl
    rw [List.take_length] at this
    exact this
  | some k =>
    simp only [measOp, ← Matrix.mulVec_mulVec, List.get_eq_getElem]
    by_cases hkK : k.val = K
    · rw [if_pos ⟨k, rfl, hkK⟩, hA k.val (le_of_eq hkK)]
      have : ord[k.val] = e := by
        have : ord[k.val] = ord[K] := by congr 1
        rw [this, hget]
      rw [this, hPe]
    · have hn : ¬ (∃ k' : Fin ord.length, some k = some k' ∧ k'.val = K) := by
        rintro ⟨k', hk', hk''⟩
        cases hk'
        exact hkK hk''
      rw [if_neg hn]
      rcases lt_or_gt_of_ne hkK with h | h
      · rw [hA k.val h.le]
        obtain ⟨hne, hwt⟩ := hpos k.val h
        unfold testProj
        rw [proj_mulVec, eoc_orth hEOC _ _ (le_trans hwt hw) hw hne]
        simp
      · rw [hB k.val h k.isLt.le, Matrix.mulVec_zero]

end meas

section basis

variable {n : ℕ}

lemma sgn_comm' (a z : Bits n) : sgn a z = sgn z a := by
  unfold sgn dotB; congr 2; ext i; simp [Bool.and_comm]

lemma sgn_xor_right (e z a : Bits n) : sgn e (xorB z a) = sgn e z * sgn e a := by
  rw [sgn_comm' e (xorB z a), ← sgn_mul, sgn_comm' z e, sgn_comm' a e]

lemma sgn_xorAll {L : ℕ} (e : Fin L → Bits n) (z : Bits n) :
    sgn (xorAll e) z = ∏ l, sgn (e l) z := by
  simp_rw [sgn_prod]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorAll
  by_cases hz : z i = true
  · simp only [hz, Bool.and_true]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    by_cases ho : Odd (Finset.univ.filter fun l => e l i = true).card
    · rw [decide_eq_true ho, if_pos rfl, Odd.neg_one_pow ho]
    · have he : Even (Finset.univ.filter fun l => e l i = true).card := by
        rcases Nat.even_or_odd (Finset.univ.filter fun l => e l i = true).card with h | h
        · exact h
        · exact absurd h ho
      rw [decide_eq_false ho, Even.neg_one_pow he]; simp
  · simp only [Bool.not_eq_true] at hz
    simp [hz]

lemma sgn_sq' (a z : Bits n) : sgn a z * sgn a z = 1 := by
  rw [sgn_mul, xorB_self]; unfold sgn dotB zeroB; simp

lemma xorB_xorB (q x : Bits n) : xorB (xorB q x) x = q := by
  funext i; unfold xorB; cases q i <;> cases x i <;> rfl

lemma piMat_mulVec_prod {L : ℕ} (N : Fin L → Matrix (Bits n) (Bits n) ℂ)
    (v : Fin L → Bits n → ℂ) (q : QI n L) :
    (piMat N *ᵥ (fun q' => ∏ l, v l (q' l))) q = ∏ l, (N l *ᵥ v l) (q l) := by
  simp only [Matrix.mulVec, dotProduct, piMat, Matrix.of_apply]
  rw [Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun l b => N l (q l) b * v l b), Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro q' _
  rw [Finset.prod_mul_distrib]

/-- The recovery Kraus operator on an encoded correctable error pattern. -/
lemma T_basis (Θs : Bits n → ℂ) (r rseq : ℕ) (hr : r ≤ rseq) (hEOC : EOC Θs r)
    (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) {L : ℕ}
    (o : Fin L → Option (Fin ord.length)) (e : Fin L → Bits n) (he : ∀ l, weight (e l) ≤ r)
    (q : QI n L) (x a : Bits n) :
    (seqKraus Θs ord o * ((piMat (fun l => zStr (e l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) *
      encIV Θs L)) (q, x) a =
      if x = a ∧ (∀ l, ∃ k : Fin ord.length, o l = some k ∧ k.val = ord.idxOf (e l)) then
        ∏ l, (zStr (e l) *ᵥ Θs) (q l) else 0 := by
  -- the encoded, corrupted state
  have hY : ∀ (q' : QI n L) (x' : Bits n),
      ((piMat (fun l => zStr (e l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * encIV Θs L) (q', x') a =
        if x' = a then ∏ l, (sgn (e l) (q' l) * Θs (xorB (q' l) a)) else 0 := by
    intro q' x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, encIV, Matrix.of_apply, queryState]
    rw [Finset.sum_eq_single q']
    · rw [Finset.sum_eq_single x']
      · simp only [if_true, mul_one]
        have hpm : piMat (fun l => zStr (e l)) q' q' = ∏ l, sgn (e l) (q' l) := by
          simp only [piMat, Matrix.of_apply, zStr, Matrix.diagonal_apply, if_true]
        rw [hpm]
        split_ifs with h
        · rw [Finset.prod_mul_distrib]
        · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      have : piMat (fun l => zStr (e l)) q' b = 0 := by
        simp only [piMat, Matrix.of_apply]
        obtain ⟨l, hl⟩ : ∃ l, q' l ≠ b l := by
          by_contra hc; push_neg at hc; exact hb (funext hc).symm
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [zStr, Matrix.diagonal_apply, hl])
      rw [this]; ring
    · simp
  -- undoing the encoding
  have hU : ∀ (W : Matrix (QI n L × Bits n) (Bits n) ℂ) (q' : QI n L) (x' : Bits n),
      ((uEncAll n L)ᴴ * W) (q', x') a = W ((fun l => xorB (q' l) x'), x') a := by
    intro W q' x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, uEncAll, Matrix.of_apply]
    rw [Finset.sum_eq_single (fun l => xorB (q' l) x')]
    · rw [Finset.sum_eq_single x']
      · simp
      · intro b _ hb
        rw [if_neg]; · simp
        intro h; exact hb h.1
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      rw [if_neg]; · simp
      intro h
      apply hb
      funext l
      have h1 := h.1
      have h2 := h.2 l
      subst h1
      exact h2
    · simp
  -- the measurement layer
  have hM : ∀ (W : Matrix (QI n L × Bits n) (Bits n) ℂ) (q' : QI n L) (x' : Bits n),
      ((piMat (fun l => measOp Θs ord (o l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * W) (q', x') a =
        ∑ q'' : QI n L, piMat (fun l => measOp Θs ord (o l)) q' q'' * W (q'', x') a := by
    intro W q' x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro q'' _
    simp only [kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  -- the correction
  have hZ : ∀ (W : Matrix (QI n L × Bits n) (Bits n) ℂ) (c : Bits n) (q' : QI n L) (x' : Bits n),
      (((1 : Matrix (QI n L) (QI n L) ℂ) ⊗ₖ zStr c) * W) (q', x') a = sgn c x' * W (q', x') a := by
    intro W c q' x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q']
    · rw [Finset.sum_eq_single x']
      · simp [kroneckerMap_apply, zStr, Matrix.diagonal_apply]
      · intro b _ hb; simp [kroneckerMap_apply, zStr, Matrix.diagonal_apply, Ne.symm hb]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c' _
      simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
    · simp
  unfold seqKraus
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hZ, hM]
  simp_rw [hU, hY]
  by_cases hxa : x = a
  · subst hxa
    simp only [if_true, true_and]
    -- the product vector
    have hprod : ∀ q'' : QI n L, ∏ l, (sgn (e l) (xorB (q'' l) x) * Θs (xorB (xorB (q'' l) x) x)) =
        (∏ l, sgn (e l) x) * ∏ l, (zStr (e l) *ᵥ Θs) (q'' l) := by
      intro q''
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro l _
      rw [xorB_xorB, sgn_xor_right, zStr_mulVec]; ring
    simp_rw [hprod]
    simp_rw [mul_left_comm _ (∏ l, sgn (e l) x)]
    rw [← Finset.mul_sum]
    have hsum : ∑ q'' : QI n L, piMat (fun l => measOp Θs ord (o l)) q q'' *
        ∏ l, (zStr (e l) *ᵥ Θs) (q'' l) =
        ∏ l, (measOp Θs ord (o l) *ᵥ (zStr (e l) *ᵥ Θs)) (q l) := by
      rw [← piMat_mulVec_prod]; rfl
    rw [hsum]
    simp_rw [meas_exact Θs r rseq hr hEOC ord hord _ (he _)]
    split_ifs with hall
    · have hacc : (fun l => accepted ord (o l)) = e := by
        funext l
        obtain ⟨k, hk, hkv⟩ := hall l
        rw [hk]
        simp only [accepted, List.get_eq_getElem]
        have he' : e l ∈ ord := (hord.2.1 (e l)).mpr (le_trans (he l) hr)
        have : ord[k.val] = ord[ord.idxOf (e l)]'(List.idxOf_lt_length_of_mem he') := by
          congr 1
        rw [this, List.getElem_idxOf]
      have hfac : ∀ l, (if ∃ k : Fin ord.length, o l = some k ∧ k.val = ord.idxOf (e l) then
          zStr (e l) *ᵥ Θs else 0) (q l) = (zStr (e l) *ᵥ Θs) (q l) := by
        intro l; rw [if_pos (hall l)]
      simp_rw [hfac]
      rw [hacc, sgn_xorAll, ← mul_assoc, ← Finset.prod_mul_distrib]
      have : ∀ l, sgn (e l) x * sgn (e l) x = 1 := fun l => sgn_sq' _ _
      simp_rw [this, Finset.prod_const_one, one_mul]
    · push_neg at hall
      obtain ⟨l, hl⟩ := hall
      have hz : ∏ l, (if ∃ k : Fin ord.length, o l = some k ∧ k.val = ord.idxOf (e l) then
          zStr (e l) *ᵥ Θs else 0) (q l) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        rw [if_neg]; · rfl
        rintro ⟨k, hk, hkv⟩; exact hl k hk hkv
      rw [hz]; ring
  · simp [hxa]

end basis

lemma ip_sum_right {α ι : Type} [Fintype α] [Fintype ι] (v : α → ℂ) (w : ι → α → ℂ) :
    ∑ i, ip v (w i) = ip v (∑ i, w i) := by
  unfold ip
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_apply, Finset.mul_sum]

section assembly

variable {n : ℕ}

/-- The product state `Θ^{⊗L}` and its error images `Z^{e⃗} Θ^{⊗L}`. -/
def thetaL (Θs : Bits n → ℂ) (L : ℕ) : QI n L → ℂ := fun q => ∏ l, Θs (q l)

def phiE (Θs : Bits n → ℂ) {L : ℕ} (e : Fin L → Bits n) : QI n L → ℂ :=
  fun q => ∏ l, (zStr (e l) *ᵥ Θs) (q l)

lemma phiE_eq (Θs : Bits n → ℂ) {L : ℕ} (e : Fin L → Bits n) :
    phiE Θs e = piMat (fun l => zStr (e l)) *ᵥ thetaL Θs L := by
  funext q
  unfold phiE thetaL
  rw [piMat_mulVec_prod]

/-- `⟨Z^{e⃗}Θ^{⊗L}, Z^{e⃗'}Θ^{⊗L}⟩ = ∏_l ⟨Z^{e_l}Θ, Z^{e'_l}Θ⟩`. -/
lemma ip_phiE (Θs : Bits n → ℂ) {L : ℕ} (e e' : Fin L → Bits n) :
    ip (phiE Θs e) (phiE Θs e') = ∏ l, ip (zStr (e l) *ᵥ Θs) (zStr (e' l) *ᵥ Θs) := by
  unfold ip phiE
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun l b => star ((zStr (e l) *ᵥ Θs) b) * (zStr (e' l) *ᵥ Θs) b), Fintype.piFinset_univ]

lemma ip_phiE_orth (Θs : Bits n → ℂ) (r : ℕ) (hEOC : EOC Θs r) {L : ℕ} (e e' : Fin L → Bits n)
    (he : ∀ l, weight (e l) ≤ r) (he' : ∀ l, weight (e' l) ≤ r) :
    ip (phiE Θs e) (phiE Θs e') = if e = e' then 1 else 0 := by
  have hΘ := eoc_unit hEOC
  rw [ip_phiE]
  split_ifs with h
  · subst h
    apply Finset.prod_eq_one; intro l _
    rw [ip_self, unit_z hΘ]; simp
  · obtain ⟨l, hl⟩ : ∃ l, e l ≠ e' l := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (eoc_orth hEOC _ _ (he l) (he' l) hl)

lemma nsq_phiE (Θs : Bits n → ℂ) (r : ℕ) (hEOC : EOC Θs r) {L : ℕ} (e : Fin L → Bits n) :
    nsq (phiE Θs e) = 1 := by
  have hΘ := eoc_unit hEOC
  have h := ip_phiE Θs e e
  rw [ip_self] at h
  have h2 : ∏ l, ip (zStr (e l) *ᵥ Θs) (zStr (e l) *ᵥ Θs) = 1 := by
    apply Finset.prod_eq_one; intro l _; rw [ip_self, unit_z hΘ]; simp
  rw [h2] at h
  exact_mod_cast h

lemma conj_proj' {α β : Type} [Fintype α] (V : Matrix β α ℂ) (v : α → ℂ) :
    V * proj v * Vᴴ = proj (V *ᵥ v) := by
  ext i j
  simp only [proj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

lemma ip_adj {α : Type} [Fintype α] (A : Matrix α α ℂ) (v w : α → ℂ) :
    ip (A *ᵥ v) w = ip v (Aᴴ *ᵥ w) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma trace_kraus_proj {α ι : Type} [Fintype α] [Fintype ι] (A : ι → Matrix α α ℂ)
    (v : α → ℂ) : (krausMap A (proj v)).trace = ((∑ i, nsq (A i *ᵥ v) : ℝ) : ℂ) := by
  simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [conj_proj', ← ip_self]
  simp only [Matrix.trace, Matrix.diag, proj, ip]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Kraus operators of a channel are complete on any unit vector. -/
lemma kraus_norm {α : Type} [Fintype α] [DecidableEq α] {j : ℕ} (K : Fin j → Matrix α α ℂ)
    (hK : IsChannel (krausMap K)) (v : α → ℂ) (hv : nsq v = 1) :
    ∑ i, nsq (K i *ᵥ v) = 1 := by
  obtain ⟨k, K', hK', hEq⟩ := hK
  have h1 := trace_kraus_proj K v
  rw [hEq, trace_kraus_proj K' v] at h1
  have h2 : ((∑ i, nsq (K' i *ᵥ v) : ℝ) : ℂ) = 1 := by
    push_cast
    simp_rw [← ip_self, ip_adj, Matrix.mulVec_mulVec]
    rw [ip_sum_right v (fun i => ((K' i)ᴴ * K' i) *ᵥ v), ← Matrix.sum_mulVec, hK',
      Matrix.one_mulVec, ip_self, hv]
    simp
  have h3 : ((∑ i, nsq (K i *ᵥ v) : ℝ) : ℂ) = 1 := by rw [← h1, h2]
  exact_mod_cast h3

end assembly

section final

variable {n : ℕ}

lemma matches_eq {L : ℕ} (ord : List (Bits n)) (hnd : ord.Nodup) (o : Fin L → Option (Fin ord.length))
    (e : Fin L → Bits n) (hm : ∀ l, ∃ k : Fin ord.length, o l = some k ∧ k.val = ord.idxOf (e l))
    (hmem : ∀ l, e l ∈ ord) : (fun l => accepted ord (o l)) = e := by
  funext l
  obtain ⟨k, hk, hkv⟩ := hm l
  rw [hk]
  simp only [accepted, List.get_eq_getElem]
  have : ord[k.val] = ord[ord.idxOf (e l)]'(List.idxOf_lt_length_of_mem (hmem l)) := by
    congr 1
  rw [this, List.getElem_idxOf]

end final

section final2

variable {n : ℕ}

lemma ip_sum_left {α ι : Type} [Fintype α] [Fintype ι] (w : ι → α → ℂ) (v : α → ℂ) :
    ip (∑ i, w i) v = ∑ i, ip (w i) v := by
  unfold ip
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_apply, star_sum, Finset.sum_mul]

lemma thetaL_eq (Θs : Bits n → ℂ) (L : ℕ) : thetaL Θs L = phiE Θs (fun _ : Fin L => zeroB n) := by
  funext q
  unfold thetaL phiE
  apply Finset.prod_congr rfl
  intro l _
  simp [zStr_zero]

end final2

end L14



namespace L15

open L14

section gen

variable {n : ℕ}

lemma T_gen (Θs : Bits n → ℂ) (ord : List (Bits n)) {L : ℕ}
    (o : Fin L → Option (Fin ord.length)) (e : Fin L → Bits n)
    (q : QI n L) (x a : Bits n) :
    (seqKraus Θs ord o * ((piMat (fun l => zStr (e l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) *
      encIV Θs L)) (q, x) a =
      if x = a then sgn (xorB (xorAll fun l => accepted ord (o l)) (xorAll e)) a *
        ∏ l, (measOp Θs ord (o l) *ᵥ (zStr (e l) *ᵥ Θs)) (q l) else 0 := by
  -- the encoded, corrupted state
  have hY : ∀ (q' : QI n L) (x' : Bits n),
      ((piMat (fun l => zStr (e l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * encIV Θs L) (q', x') a =
        if x' = a then ∏ l, (sgn (e l) (q' l) * Θs (xorB (q' l) a)) else 0 := by
    intro q' x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, encIV, Matrix.of_apply, queryState]
    rw [Finset.sum_eq_single q']
    · rw [Finset.sum_eq_single x']
      · simp only [if_true, mul_one]
        have hpm : piMat (fun l => zStr (e l)) q' q' = ∏ l, sgn (e l) (q' l) := by
          simp only [piMat, Matrix.of_apply, zStr, Matrix.diagonal_apply, if_true]
        rw [hpm]
        split_ifs with h
        · rw [Finset.prod_mul_distrib]
        · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      have : piMat (fun l => zStr (e l)) q' b = 0 := by
        simp only [piMat, Matrix.of_apply]
        obtain ⟨l, hl⟩ : ∃ l, q' l ≠ b l := by
          by_contra hc; push_neg at hc; exact hb (funext hc).symm
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [zStr, Matrix.diagonal_apply, hl])
      rw [this]; ring
    · simp
  -- undoing the encoding
  have hU : ∀ (W : Matrix (QI n L × Bits n) (Bits n) ℂ) (q' : QI n L) (x' : Bits n),
      ((uEncAll n L)ᴴ * W) (q', x') a = W ((fun l => xorB (q' l) x'), x') a := by
    intro W q' x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, uEncAll, Matrix.of_apply]
    rw [Finset.sum_eq_single (fun l => xorB (q' l) x')]
    · rw [Finset.sum_eq_single x']
      · simp
      · intro b _ hb
        rw [if_neg]; · simp
        intro h; exact hb h.1
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      rw [if_neg]; · simp
      intro h
      apply hb
      funext l
      have h1 := h.1
      have h2 := h.2 l
      subst h1
      exact h2
    · simp
  -- the measurement layer
  have hM : ∀ (W : Matrix (QI n L × Bits n) (Bits n) ℂ) (q' : QI n L) (x' : Bits n),
      ((piMat (fun l => measOp Θs ord (o l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * W) (q', x') a =
        ∑ q'' : QI n L, piMat (fun l => measOp Θs ord (o l)) q' q'' * W (q'', x') a := by
    intro W q' x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro q'' _
    simp only [kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  -- the correction
  have hZ : ∀ (W : Matrix (QI n L × Bits n) (Bits n) ℂ) (c : Bits n) (q' : QI n L) (x' : Bits n),
      (((1 : Matrix (QI n L) (QI n L) ℂ) ⊗ₖ zStr c) * W) (q', x') a = sgn c x' * W (q', x') a := by
    intro W c q' x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q']
    · rw [Finset.sum_eq_single x']
      · simp [kroneckerMap_apply, zStr, Matrix.diagonal_apply]
      · intro b _ hb; simp [kroneckerMap_apply, zStr, Matrix.diagonal_apply, Ne.symm hb]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c' _
      simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
    · simp
  unfold seqKraus
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hZ, hM]
  simp_rw [hU, hY]
  by_cases hxa : x = a
  · subst hxa
    simp only [if_true, true_and]
    -- the product vector
    have hprod : ∀ q'' : QI n L, ∏ l, (sgn (e l) (xorB (q'' l) x) * Θs (xorB (xorB (q'' l) x) x)) =
        (∏ l, sgn (e l) x) * ∏ l, (zStr (e l) *ᵥ Θs) (q'' l) := by
      intro q''
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro l _
      rw [xorB_xorB, sgn_xor_right, zStr_mulVec]; ring
    simp_rw [hprod]
    simp_rw [mul_left_comm _ (∏ l, sgn (e l) x)]
    rw [← Finset.mul_sum]
    have hsum : ∑ q'' : QI n L, piMat (fun l => measOp Θs ord (o l)) q q'' *
        ∏ l, (zStr (e l) *ᵥ Θs) (q'' l) =
        ∏ l, (measOp Θs ord (o l) *ᵥ (zStr (e l) *ᵥ Θs)) (q l) := by
      rw [← piMat_mulVec_prod]; rfl
    rw [hsum]
    rw [← sgn_mul, sgn_xorAll, sgn_xorAll]
    ring
  · simp [hxa]

end gen

end L15


namespace L15

open L14

section meas

variable {n : ℕ}

lemma meas_complete (Θs : Bits n → ℂ) (hΘ : nsq Θs = 1) (ord : List (Bits n)) (v : Bits n → ℂ) :
    ∑ o : Option (Fin ord.length), nsq (measOp Θs ord o *ᵥ v) = nsq v := by
  have key : ∀ K, K ≤ ord.length →
      (∑ k ∈ Finset.univ.filter (fun k : Fin ord.length => k.val < K),
        nsq (measOp Θs ord (some k) *ᵥ v)) + nsq (rejProd Θs (ord.take K) *ᵥ v) = nsq v := by
    intro K
    induction K with
    | zero =>
      intro _
      rw [rejProd_zero, Matrix.one_mulVec]
      have : Finset.univ.filter (fun k : Fin ord.length => k.val < 0) = ∅ := by
        ext k; simp
      rw [this, Finset.sum_empty, zero_add]
    | succ K ih =>
      intro hK
      have hK' : K < ord.length := by omega
      have hfil : Finset.univ.filter (fun k : Fin ord.length => k.val < K + 1) =
          insert ⟨K, hK'⟩ (Finset.univ.filter (fun k : Fin ord.length => k.val < K)) := by
        ext k; simp [Fin.ext_iff]; omega
      have hnot : (⟨K, hK'⟩ : Fin ord.length) ∉ Finset.univ.filter (fun k : Fin ord.length => k.val < K) := by
        simp
      rw [hfil, Finset.sum_insert hnot]
      have hm : measOp Θs ord (some ⟨K, hK'⟩) *ᵥ v =
          testProj Θs ord[K] *ᵥ (rejProd Θs (ord.take K) *ᵥ v) := by
        simp only [measOp, List.get_eq_getElem]
        rw [Matrix.mulVec_mulVec]
      rw [hm, rejProd_succ Θs ord K hK', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec]
      have hp := pyth (testProj_orth hΘ ord[K]) (rejProd Θs (ord.take K) *ᵥ v)
      have := ih (by omega)
      linarith
  have h := key ord.length le_rfl
  rw [List.take_length] at h
  have hall : Finset.univ.filter (fun k : Fin ord.length => k.val < ord.length) = Finset.univ := by
    ext k; simp [k.isLt]
  rw [hall] at h
  rw [Fintype.sum_option]
  have hnone : measOp Θs ord none = rejProd Θs ord := rfl
  rw [hnone]
  linarith

end meas

end L15


namespace L15

open L14

section deph

variable {n : ℕ}

def cq (p : ℝ) (x y : Bool) : ℂ := if x = y then 1 else ((1 - 2 * p : ℝ) : ℂ)

lemma dephase_single (p : ℝ) (x y c d : Bool) :
    dephase p (single x y 1) c d = if c = x ∧ d = y then cq p x y else 0 := by
  simp only [dephase, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, idS, LinearMap.id_apply, conjChan, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul]
  cases x <;> cases y <;> cases c <;> cases d <;>
    simp [Matrix.mul_apply, pZ, Matrix.single_apply, cq, Fintype.sum_bool,
      Matrix.conjTranspose_apply] <;> ring

lemma piMap_schur {k : ℕ} {α : Type} [Fintype α] [DecidableEq α] (Φ : Superop α α)
    (w : α → α → ℂ) (hΦ : ∀ x y c d, Φ (single x y 1) c d = if c = x ∧ d = y then w x y else 0)
    (Y : Matrix (Fin k → α) (Fin k → α) ℂ) (y₁ y₂ : Fin k → α) :
    piMap (fun _ : Fin k => Φ) Y y₁ y₂ = Y y₁ y₂ * ∏ i, w (y₁ i) (y₂ i) := by
  simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hΦ]
  rw [Finset.sum_eq_single y₁]
  · rw [Finset.sum_eq_single y₂]
    · congr 1; apply Finset.prod_congr rfl; intro i _; simp
    · intro x₂ _ hx₂
      obtain ⟨i, hi⟩ : ∃ i, x₂ i ≠ y₂ i := by
        by_contra h; push_neg at h; exact hx₂ (funext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · ring
      · rw [if_neg]; rintro ⟨-, h⟩; exact hi h.symm
    · simp
  · intro x₁ _ hx₁
    apply Finset.sum_eq_zero; intro x₂ _
    obtain ⟨i, hi⟩ : ∃ i, x₁ i ≠ y₁ i := by
      by_contra h; push_neg at h; exact hx₁ (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · ring
    · rw [if_neg]; rintro ⟨h, -⟩; exact hi h.symm
  · simp

/-- Per-qubit dephasing on a block: a Schur multiplier. -/
def wIn (p : ℝ) (x y : Bits n) : ℂ := ∏ i, cq p (x i) (y i)

lemma inner_single (p : ℝ) (x y c d : Bits n) :
    piMap (fun _ : Fin n => dephase p) (single x y 1) c d = if c = x ∧ d = y then wIn p x y else 0 := by
  rw [piMap_schur (dephase p) (cq p) (dephase_single p)]
  simp only [Matrix.single_apply, wIn]
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, rfl⟩ := h1; simp
  · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
  · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
  · simp

lemma layer_apply {L : ℕ} (p : ℝ) (X : Matrix (QI n L × Bits n) (QI n L × Bits n) ℂ)
    (i j : QI n L × Bits n) :
    tensorMap (piMap fun _ : Fin L => piMap fun _ : Fin n => dephase p) (idS (Bits n)) X i j =
      X i j * ∏ l, wIn p (i.1 l) (j.1 l) := by
  rw [G.tensor_id_apply]
  have h : ∀ a₁ a₂ : QI n L, (piMap fun _ : Fin L => piMap fun _ : Fin n => dephase p)
      (single a₁ a₂ 1) i.1 j.1 = if i.1 = a₁ ∧ j.1 = a₂ then ∏ l, wIn p (a₁ l) (a₂ l) else 0 := by
    intro a₁ a₂
    rw [piMap_schur _ (wIn p) (inner_single p)]
    simp only [Matrix.single_apply]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1; simp
    · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
    · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
    · simp
  simp_rw [h]
  rw [Finset.sum_eq_single i.1]
  · rw [Finset.sum_eq_single j.1]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro b' _
    simp [Ne.symm hb]
  · simp

/-- The weight of an error pattern on one block. -/
def pw (p : ℝ) (e : Bits n) : ℝ := ∏ i, (if e i = true then p else 1 - p)

lemma pw_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : Bits n) : 0 ≤ pw p e :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

lemma prod_sum_bool {k : ℕ} (g : Fin k → Bool → ℂ) :
    ∑ z : Bits k, ∏ i, g i (z i) = ∏ i, ∑ b, g i b := by
  rw [Finset.prod_univ_sum (t := fun _ => Finset.univ) (f := fun i b => g i b),
    Fintype.piFinset_univ]

lemma prod_sum_gen {L : ℕ} {β : Type} [Fintype β] [DecidableEq β] (g : Fin L → β → ℂ) :
    ∑ x : Fin L → β, ∏ l, g l (x l) = ∏ l, ∑ b, g l b := by
  rw [Finset.prod_univ_sum (t := fun _ => Finset.univ) (f := fun l b => g l b),
    Fintype.piFinset_univ]

lemma sum_pw (p : ℝ) : ∑ e : Bits n, (pw p e : ℂ) = 1 := by
  simp only [pw, Complex.ofReal_prod]
  rw [prod_sum_bool (fun _ b => (((if b = true then p else 1 - p) : ℝ) : ℂ))]
  simp [Fintype.sum_bool]

lemma block_sum (p : ℝ) (u v : Bits n) :
    ∑ e : Bits n, (pw p e : ℂ) * (sgn e u * sgn e v) = wIn p u v := by
  simp only [pw, sgn_prod, Complex.ofReal_prod]
  have h : ∀ e : Bits n, (∏ i, (((if e i = true then p else 1 - p) : ℝ) : ℂ)) *
      ((∏ i, (if (e i && u i) = true then (-1 : ℂ) else 1)) *
        ∏ i, (if (e i && v i) = true then (-1 : ℂ) else 1)) =
      ∏ i, ((((if e i = true then p else 1 - p) : ℝ) : ℂ) *
        (if (e i && u i) = true then (-1 : ℂ) else 1) *
        (if (e i && v i) = true then (-1 : ℂ) else 1)) := by
    intro e; simp only [Finset.prod_mul_distrib]; ring
  simp_rw [h]
  rw [prod_sum_bool (fun i b => (((if b = true then p else 1 - p) : ℝ) : ℂ) *
      (if (b && u i) = true then (-1 : ℂ) else 1) * (if (b && v i) = true then (-1 : ℂ) else 1))]
  unfold wIn
  apply Finset.prod_congr rfl; intro i _
  simp only [Fintype.sum_bool, cq]
  cases u i <;> cases v i <;> simp <;> push_cast <;> ring

/-- The weight of an error pattern on all blocks. -/
def pW {L : ℕ} (p : ℝ) (e : Fin L → Bits n) : ℝ := ∏ l, pw p (e l)

/-- Kraus operators of the dephasing layer. -/
noncomputable def KD {L : ℕ} (p : ℝ) (e : Fin L → Bits n) :
    Matrix (QI n L × Bits n) (QI n L × Bits n) ℂ :=
  ((Real.sqrt (pW p e) : ℝ) : ℂ) • (piMat (fun l => zStr (e l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ))

lemma diag_conj_apply15 {β : Type} [Fintype β] [DecidableEq β] (d : β → ℂ) (X : Matrix β β ℂ)
    (u v : β) : (diagonal d * X * (diagonal d)ᴴ) u v = d u * X u v * star (d v) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [Ne.symm hw]
  · simp

lemma piMat_z_apply {L : ℕ} (e : Fin L → Bits n) (q q' : QI n L) :
    piMat (fun l => zStr (e l)) q q' = if q = q' then ∏ l, sgn (e l) (q l) else 0 := by
  simp only [piMat, Matrix.of_apply, zStr, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; simp
  · obtain ⟨l, hl⟩ : ∃ l, q l ≠ q' l := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

lemma layer_kraus {L : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tensorMap (piMap fun _ : Fin L => piMap fun _ : Fin n => dephase p) (idS (Bits n)) =
      krausMap (KD (L := L) p) := by
  apply LinearMap.ext; intro X
  ext i j
  rw [layer_apply]
  simp only [krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  have hterm : ∀ e : Fin L → Bits n, (KD p e * X * (KD p e)ᴴ) i j =
      (pW p e : ℂ) * ((∏ l, sgn (e l) (i.1 l)) * (∏ l, sgn (e l) (j.1 l))) * X i j := by
    intro e
    have hdiag : (piMat (fun l => zStr (e l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) =
        diagonal (fun ij : QI n L × Bits n => ∏ l, sgn (e l) (ij.1 l)) := by
      have h1 : piMat (fun l => zStr (e l)) = diagonal (fun q : QI n L => ∏ l, sgn (e l) (q l)) := by
        ext q q'; rw [piMat_z_apply, Matrix.diagonal_apply]
      rw [h1, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
      congr 1; funext ij; simp
    simp only [KD, hdiag, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    rw [diag_conj_apply15]
    have hs : star (((Real.sqrt (pW p e) : ℝ) : ℂ)) * ((Real.sqrt (pW p e) : ℝ) : ℂ) =
        (pW p e : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (show 0 ≤ pW p e from Finset.prod_nonneg fun l _ => pw_nonneg p hp0 hp1 _)]
    have hst : star (∏ l, sgn (e l) (j.1 l)) = ∏ l, sgn (e l) (j.1 l) := by
      rw [star_prod]; apply Finset.prod_congr rfl; intro l _; exact star_sgn _ _
    rw [hst]
    calc _ = (star (((Real.sqrt (pW p e) : ℝ) : ℂ)) * ((Real.sqrt (pW p e) : ℝ) : ℂ)) *
          ((∏ l, sgn (e l) (i.1 l)) * (∏ l, sgn (e l) (j.1 l))) * X i j := by ring
      _ = _ := by rw [hs]
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  have hsum : ∑ e : Fin L → Bits n, (pW p e : ℂ) * ((∏ l, sgn (e l) (i.1 l)) *
      (∏ l, sgn (e l) (j.1 l))) = ∏ l, wIn p (i.1 l) (j.1 l) := by
    simp only [pW]
    push_cast
    have h : ∀ e : Fin L → Bits n, (∏ l, ((pw p (e l) : ℝ) : ℂ)) * ((∏ l, sgn (e l) (i.1 l)) *
        (∏ l, sgn (e l) (j.1 l))) =
        ∏ l, (((pw p (e l) : ℝ) : ℂ) * (sgn (e l) (i.1 l) * sgn (e l) (j.1 l))) := by
      intro e; simp only [Finset.prod_mul_distrib]
    simp_rw [h]
    rw [prod_sum_gen (fun l b => ((pw p b : ℝ) : ℂ) * (sgn b (i.1 l) * sgn b (j.1 l)))]
    apply Finset.prod_congr rfl; intro l _
    exact block_sum p _ _
  rw [hsum]
  ring

end deph

end L15


namespace L15

open L14

section mix

variable {n : ℕ}

def Phi (Θs : Bits n → ℂ) (ord : List (Bits n)) {L : ℕ}
    (k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n)) : QI n L → ℂ :=
  fun q => ∏ l, (measOp Θs ord (k.1 l) *ᵥ (zStr (k.2 l) *ᵥ Θs)) (q l)

def cc (ord : List (Bits n)) {L : ℕ} (k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n)) :
    Bits n := xorB (xorAll fun l => accepted ord (k.1 l)) (xorAll k.2)

noncomputable def lam (Θs : Bits n → ℂ) (ord : List (Bits n)) {L : ℕ} (p : ℝ)
    (k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n)) : ℝ :=
  pW p k.2 * nsq (Phi Θs ord k)

lemma conj_z_apply (c : Bits n) (X : Matrix (Bits n) (Bits n) ℂ) (x x' : Bits n) :
    conjChan (zStr c) X x x' = sgn c x * X x x' * sgn c x' := by
  simp only [conjChan, LinearMap.coe_mk, AddHom.coe_mk, zStr]
  rw [diag_conj_apply15, star_sgn]

lemma psi_mix (Θs : Bits n → ℂ) (ord : List (Bits n)) {L : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    seqRec Θs ord L ∘ₗ
        tensorMap (piMap fun _ : Fin L => piMap fun _ : Fin n => dephase p) (idS (Bits n)) ∘ₗ
          encI Θs L =
      ∑ k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n),
        ((lam Θs ord p k : ℝ) : ℂ) • conjChan (zStr (cc ord k)) := by
  rw [layer_kraus p hp0 hp1]
  unfold seqRec encI
  rw [L14K.krausMap_comp_conjChan, LinearMap.comp_assoc, L14K.krausMap_comp]
  apply LinearMap.ext; intro X
  ext x x'
  simp only [LinearMap.comp_apply, ptraceLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    L14K.krausMap_apply, Matrix.sum_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [conj_z_apply]
  -- entries of the Kraus operator
  have hK : ∀ (q : QI n L) (y a : Bits n),
      (seqKraus Θs ord k.1 * (KD p k.2 * encIV Θs L)) (q, y) a =
        if y = a then ((Real.sqrt (pW p k.2) : ℝ) : ℂ) * (sgn (cc ord k) a * Phi Θs ord k q) else 0 := by
    intro q y a
    simp only [KD, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [T_gen]
    unfold cc Phi
    split_ifs <;> ring
  have hterm : ∀ q : QI n L,
      (seqKraus Θs ord k.1 * (KD p k.2 * encIV Θs L) * X *
        (seqKraus Θs ord k.1 * (KD p k.2 * encIV Θs L))ᴴ) (q, x) (q, x') =
      (pW p k.2 : ℂ) * (Phi Θs ord k q * star (Phi Θs ord k q)) *
        (sgn (cc ord k) x * X x x' * sgn (cc ord k) x') := by
    intro q
    rw [Matrix.mul_apply]
    have h1 : ∀ b, (seqKraus Θs ord k.1 * (KD p k.2 * encIV Θs L) * X) (q, x) b =
        ((Real.sqrt (pW p k.2) : ℝ) : ℂ) * (sgn (cc ord k) x * Phi Θs ord k q) * X x b := by
      intro b
      rw [Matrix.mul_apply]
      simp only [hK, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    simp only [h1, Matrix.conjTranspose_apply, hK]
    rw [Finset.sum_eq_single x']
    · rw [if_pos rfl]
      have hs : ((Real.sqrt (pW p k.2) : ℝ) : ℂ) * star (((Real.sqrt (pW p k.2) : ℝ) : ℂ)) =
          (pW p k.2 : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (show 0 ≤ pW p k.2 from
            Finset.prod_nonneg fun l _ => pw_nonneg p hp0 hp1 _)]
      rw [star_mul', star_mul', star_sgn]
      calc _ = (((Real.sqrt (pW p k.2) : ℝ) : ℂ) * star (((Real.sqrt (pW p k.2) : ℝ) : ℂ))) *
            (Phi Θs ord k q * star (Phi Θs ord k q)) *
            (sgn (cc ord k) x * X x x' * sgn (cc ord k) x') := by ring
        _ = _ := by rw [hs]
    · intro b _ hb; rw [if_neg (Ne.symm hb), star_zero, mul_zero]
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hn : ∑ q : QI n L, Phi Θs ord k q * star (Phi Θs ord k q) = ((nsq (Phi Θs ord k) : ℝ) : ℂ) := by
    rw [← ip_self]
    unfold ip
    apply Finset.sum_congr rfl; intro q _; ring
  rw [hn]
  unfold lam
  push_cast
  ring

end mix

end L15


namespace L15

open L14

section weights

variable {n : ℕ}

lemma prod_sum_genR {L : ℕ} {β : Type} [Fintype β] [DecidableEq β] (g : Fin L → β → ℝ) :
    ∑ x : Fin L → β, ∏ l, g l (x l) = ∏ l, ∑ b, g l b := by
  rw [Finset.prod_univ_sum (t := fun _ => Finset.univ) (f := fun l b => g l b),
    Fintype.piFinset_univ]

lemma nsq_prod {L : ℕ} (v : Fin L → Bits n → ℂ) :
    nsq (fun q : QI n L => ∏ l, v l (q l)) = ∏ l, nsq (v l) := by
  unfold nsq
  show ∑ q : QI n L, ‖∏ l, v l (q l)‖ ^ 2 = ∏ l, ∑ b, ‖v l b‖ ^ 2
  simp_rw [norm_prod, ← Finset.prod_pow]
  exact prod_sum_genR (fun l b => ‖v l b‖ ^ 2)

lemma pw_eq (p : ℝ) (e : Bits n) : pw p e = p ^ weight e * (1 - p) ^ (n - weight e) := by
  unfold pw weight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => e i = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

lemma sum_pwR (p : ℝ) : ∑ e : Bits n, pw p e = 1 := by
  have h := sum_pw (n := n) p
  have : ((∑ e : Bits n, pw p e : ℝ) : ℂ) = 1 := by push_cast; exact h
  exact_mod_cast this

lemma lam_nonneg (Θs : Bits n → ℂ) (ord : List (Bits n)) {L : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n)) :
    0 ≤ lam Θs ord p k :=
  mul_nonneg (Finset.prod_nonneg fun l _ => pw_nonneg p hp0 hp1 _) (nsq_nonneg _)

/-- Sums over pairs of patterns as sums over block-wise pairs. -/
lemma sum_pairs {L : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (F : (Fin L → α) × (Fin L → β) → ℝ) :
    ∑ k : (Fin L → α) × (Fin L → β), F k =
      ∑ z : Fin L → α × β, F (fun l => (z l).1, fun l => (z l).2) := by
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => α) (fun _ => β)) _ _
    (fun z => rfl)).symm

lemma lam_factor (Θs : Bits n → ℂ) (ord : List (Bits n)) {L : ℕ} (p : ℝ)
    (k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n)) :
    lam Θs ord p k = ∏ l, (pw p (k.2 l) * nsq (measOp Θs ord (k.1 l) *ᵥ (zStr (k.2 l) *ᵥ Θs))) := by
  unfold lam Phi pW
  rw [nsq_prod (fun l => measOp Θs ord (k.1 l) *ᵥ (zStr (k.2 l) *ᵥ Θs)), ← Finset.prod_mul_distrib]

lemma sum_lam (Θs : Bits n → ℂ) (hΘ : nsq Θs = 1) (ord : List (Bits n)) {L : ℕ} (p : ℝ) :
    ∑ k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n), lam Θs ord p k = 1 := by
  simp_rw [lam_factor]
  rw [sum_pairs (fun k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n) =>
    ∏ l, (pw p (k.2 l) * nsq (measOp Θs ord (k.1 l) *ᵥ (zStr (k.2 l) *ᵥ Θs))))]
  rw [prod_sum_genR (fun l (oe : Option (Fin ord.length) × Bits n) =>
    pw p oe.2 * nsq (measOp Θs ord oe.1 *ᵥ (zStr oe.2 *ᵥ Θs)))]
  apply Finset.prod_eq_one; intro l _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, meas_complete Θs hΘ ord, unit_z hΘ, mul_one]
  exact sum_pwR p

lemma bad_le (Θs : Bits n → ℂ) (hΘ : nsq Θs = 1) (ord : List (Bits n)) {L : ℕ} (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n),
      lam Θs ord p k * (if cc ord k = zeroB n then 0 else 1) ≤ L * pfail Θs ord p := by
  -- union bound over the blocks
  have hb : ∀ k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n),
      (if cc ord k = zeroB n then (0 : ℝ) else 1) ≤
        ∑ l, (if accepted ord (k.1 l) = k.2 l then (0 : ℝ) else 1) := by
    intro k
    split_ifs with h
    · exact Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
    · by_contra hc
      push_neg at hc
      apply h
      have hall : ∀ l, accepted ord (k.1 l) = k.2 l := by
        intro l
        by_contra hl
        have : (1 : ℝ) ≤ ∑ l, (if accepted ord (k.1 l) = k.2 l then (0 : ℝ) else 1) := by
          calc (1 : ℝ) = (if accepted ord (k.1 l) = k.2 l then (0 : ℝ) else 1) := by rw [if_neg hl]
            _ ≤ _ := Finset.single_le_sum (f := fun l => if accepted ord (k.1 l) = k.2 l then (0 : ℝ) else 1)
                (fun l _ => by split_ifs <;> norm_num) (Finset.mem_univ l)
        linarith
      unfold cc
      have : (fun l => accepted ord (k.1 l)) = k.2 := funext hall
      rw [this, xorB_self]
  calc ∑ k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n),
        lam Θs ord p k * (if cc ord k = zeroB n then 0 else 1)
      ≤ ∑ k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n),
        lam Θs ord p k * ∑ l, (if accepted ord (k.1 l) = k.2 l then (0 : ℝ) else 1) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k) (lam_nonneg Θs ord p hp0 hp1 k)
    _ = ∑ l₀ : Fin L, ∑ k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n),
        lam Θs ord p k * (if accepted ord (k.1 l₀) = k.2 l₀ then (0 : ℝ) else 1) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ l₀ : Fin L, pfail Θs ord p := by
        apply Finset.sum_congr rfl; intro l₀ _
        simp_rw [lam_factor]
        have h1 : ∀ k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n),
            (∏ l, (pw p (k.2 l) * nsq (measOp Θs ord (k.1 l) *ᵥ (zStr (k.2 l) *ᵥ Θs)))) *
              (if accepted ord (k.1 l₀) = k.2 l₀ then (0 : ℝ) else 1) =
            ∏ l, (pw p (k.2 l) * nsq (measOp Θs ord (k.1 l) *ᵥ (zStr (k.2 l) *ᵥ Θs)) *
              (if l = l₀ then (if accepted ord (k.1 l) = k.2 l then (0 : ℝ) else 1) else 1)) := by
          intro k
          symm
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite_eq']
          simp
        simp_rw [h1]
        rw [sum_pairs (fun k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n) =>
          ∏ l, (pw p (k.2 l) * nsq (measOp Θs ord (k.1 l) *ᵥ (zStr (k.2 l) *ᵥ Θs)) *
            (if l = l₀ then (if accepted ord (k.1 l) = k.2 l then (0 : ℝ) else 1) else 1)))]
        rw [prod_sum_genR (fun l (oe : Option (Fin ord.length) × Bits n) =>
          pw p oe.2 * nsq (measOp Θs ord oe.1 *ᵥ (zStr oe.2 *ᵥ Θs)) *
            (if l = l₀ then (if accepted ord oe.1 = oe.2 then (0 : ℝ) else 1) else 1))]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
        have hrest : ∏ l ∈ Finset.univ.erase l₀, ∑ oe : Option (Fin ord.length) × Bits n,
            pw p oe.2 * nsq (measOp Θs ord oe.1 *ᵥ (zStr oe.2 *ᵥ Θs)) *
              (if l = l₀ then (if accepted ord oe.1 = oe.2 then (0 : ℝ) else 1) else 1) = 1 := by
          apply Finset.prod_eq_one; intro l hl
          simp only [if_neg (Finset.ne_of_mem_erase hl), mul_one]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, meas_complete Θs hΘ ord, unit_z hΘ, mul_one]
          exact sum_pwR p
        rw [hrest, mul_one]
        simp only [if_true]
        unfold pfail misProb
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro e _
        rw [← pw_eq, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro o _
        split_ifs <;> simp [vnorm_sq]
    _ = L * pfail Θs ord p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end weights

end L15


namespace L15

open L14

section fin

variable {n : ℕ}

lemma kraus_channel {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] {ι : Type} [Fintype ι]
    (K : ι → Matrix b a ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) : IsChannel (krausMap K) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => K (e.symm i), ?_, ?_⟩
  · rw [← hK]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · exact (L3K.krausMap_equiv e.symm K).symm

lemma idS_channel' {β : Type} [Fintype β] [DecidableEq β] : IsChannel (idS β) := by
  refine ⟨1, fun _ => 1, by simp, ?_⟩
  apply LinearMap.ext; intro X
  simp [krausMap, idS]

lemma zchan (c : Bits n) : IsChannel (conjChan (zStr c)) := by
  rw [L3K.conjChan_eq_krausMap]
  apply kraus_channel
  simp only [Finset.univ_unique, Finset.sum_singleton, zStr, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1; funext z
  simp only [Pi.star_apply, star_sgn]
  unfold sgn; rw [← pow_add, ← two_mul, pow_mul]; simp

lemma tn_zero15 {β : Type} [Fintype β] [DecidableEq β] : traceNorm (0 : Matrix β β ℂ) = 0 := by
  rw [TN.traceNorm_herm 0 Matrix.isHermitian_zero]
  have : (Matrix.isHermitian_zero : (0 : Matrix β β ℂ).IsHermitian).eigenvalues = 0 :=
    (Matrix.IsHermitian.eigenvalues_eq_zero_iff _).mpr rfl
  simp [this]

lemma dnorm_zero_le' {β : Type} [Fintype β] [DecidableEq β] : dnorm (0 : Superop β β) ≤ 0 := by
  apply G.dnorm_le _ 0 le_rfl
  intro k ρ hρ
  have : tensorMap (0 : Superop β β) (idS (Fin k)) ρ = 0 := by
    ext i j; rw [G.tensor_id_apply]; simp
  rw [this, tn_zero15]

lemma conj_one (β : Type) [Fintype β] [DecidableEq β] :
    conjChan (1 : Matrix β β ℂ) = idS β := by
  apply LinearMap.ext; intro X
  simp [conjChan, idS]

end fin

end L15

/-- **Lemma 15** (Recovery error bound for the sequential recovery; arXiv:2609.31596v1, Lemma 15,
p. 50). For every maximal candidate weight `r_seq ≤ n`, the recovery error of the sequential recovery
satisfies `‖Rec_{r_seq} ∘ (D^Z_{p_eff})^{⊗nL} ∘ Enc_I − I_DI‖⋄ ≤ 2L p_fail` (C14).
The seed is a unit vector, the test order is any admissible order of `K_{r_seq}`, `p_eff ∈ [0,1]`. -/
theorem solution {n : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (rseq L : ℕ) (hrseq : rseq ≤ n)
    (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) (peff : ℝ) (hp0 : 0 ≤ peff)
    (hp1 : peff ≤ 1) :
    dnorm (seqRec Θs ord L ∘ₗ
        tensorMap (piMap fun _ : Fin L => piMap fun _ : Fin n => dephase peff) (idS (Bits n)) ∘ₗ
          encI Θs L - idS (Bits n)) ≤ 2 * L * pfail Θs ord peff := by
  have hΘ' : L14.nsq Θs = 1 := hΘ
  rw [L15.psi_mix Θs ord peff hp0 hp1]
  have h4 := G.part4 (L15.lam Θs ord (L := L) peff)
    (fun k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n) => conjChan (zStr (L15.cc ord k)))
    (idS (Bits n))
    (L15.lam_nonneg Θs ord (L := L) peff hp0 hp1) (L15.sum_lam Θs hΘ' ord (L := L) peff)
    (fun k => L15.zchan _) L15.idS_channel'
  have hk : ∀ k : (Fin L → Option (Fin ord.length)) × (Fin L → Bits n),
      dnorm (conjChan (zStr (L15.cc ord k)) - idS (Bits n)) ≤
        2 * (if L15.cc ord k = zeroB n then 0 else 1) := by
    intro k
    by_cases hc : L15.cc ord k = zeroB n
    · rw [if_pos hc, hc, L14.zStr_zero, L15.conj_one, sub_self, mul_zero]
      exact L15.dnorm_zero_le'
    · rw [if_neg hc, mul_one]
      exact G.part3 _ _ (L15.zchan _) L15.idS_channel'
  calc dnorm ((∑ k, ((L15.lam Θs ord peff k : ℝ) : ℂ) • conjChan (zStr (L15.cc ord k))) - idS (Bits n))
      ≤ ∑ k, L15.lam Θs ord peff k * dnorm (conjChan (zStr (L15.cc ord k)) - idS (Bits n)) := h4
    _ ≤ ∑ k, L15.lam Θs ord peff k * (2 * (if L15.cc ord k = zeroB n then 0 else 1)) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hk k) (L15.lam_nonneg Θs ord peff hp0 hp1 k)
    _ = 2 * ∑ k, L15.lam Θs ord peff k * (if L15.cc ord k = zeroB n then 0 else 1) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ 2 * (L * pfail Θs ord peff) := by
        have := L15.bad_le Θs hΘ' ord (L := L) peff hp0 hp1
        linarith
    _ = 2 * L * pfail Θs ord peff := by ring
