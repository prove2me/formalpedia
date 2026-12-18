-- Prove2me | solution 1 for OracleDistill.theorem_2a
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:57:56.658773+00:00
-- url     : https://prove2.me/submissions/1c91c7b2-1010-4d27-9729-801922576080

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Theorems.hex_3e.hex_17.Thm_OracleDistill_lemma_38
import Theorems.hex_c4.hex_7c.Thm_OracleDistill_lemma_40
import Theorems.hex_8a.hex_57.Thm_OracleDistill_lemma_41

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


namespace L38

open TN G

section gen

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

lemma kraus_channel {ι : Type} [Fintype ι] (K : ι → Matrix b a ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    IsChannel (krausMap K) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => K (e.symm i), ?_, ?_⟩
  · rw [← hK]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · exact (L3K.krausMap_equiv e.symm K).symm

lemma conj_comp (A : Matrix c b ℂ) (B : Matrix b a ℂ) :
    conjChan A ∘ₗ conjChan B = conjChan (A * B) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.comp_apply, conjChan, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma tensor_conj {R : Type} [Fintype R] [DecidableEq R] (W : Matrix b a ℂ) :
    tensorMap (conjChan W) (idS R) = conjChan (W ⊗ₖ (1 : Matrix R R ℂ)) := by
  rw [L3K.conjChan_eq_krausMap, L3K.tensorMap_krausMap_id, L3K.conjChan_eq_krausMap]

lemma conj_proj2 (V : Matrix b a ℂ) (v : a → ℂ) : conjChan V (proj v) = proj (V *ᵥ v) := by
  simp only [conjChan, LinearMap.coe_mk, AddHom.coe_mk]
  ext i j
  simp only [proj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

lemma proj_herm (v : a → ℂ) : (proj v).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, mul_comm]

lemma proj_density (v : a → ℂ) (hv : IsUnitVec v) : IsDensity (proj v) := by
  have he : proj v = (Matrix.of fun i (_ : Unit) => v i) * (1 : Matrix Unit Unit ℂ) *
      (Matrix.of fun i (_ : Unit) => v i)ᴴ := by
    ext i j; simp [proj, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine ⟨?_, ?_⟩
  · rw [he]; exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same _
  · simp only [Matrix.trace, Matrix.diag, proj]
    have : ∀ i, v i * star (v i) = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      intro i; rw [mul_comm, Complex.star_def, Complex.conj_mul']; push_cast; ring
    simp_rw [this]
    rw [← Complex.ofReal_sum, hv]; simp

lemma unit_iso (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) (v : a → ℂ) (hv : IsUnitVec v) :
    IsUnitVec (V *ᵥ v) := by
  have h : ip (V *ᵥ v) (V *ᵥ v) = ip v v := by
    rw [ip_adj2, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  rw [ip_self, ip_self] at h
  have h2 : nsq (V *ᵥ v) = nsq v := by exact_mod_cast h
  unfold IsUnitVec
  have : nsq v = 1 := hv
  unfold nsq at h2 this
  rw [h2, this]

lemma ip_neg_right' (x y : a → ℂ) : ip x (-y) = -(ip x y) := by
  unfold ip; simp [Finset.sum_neg_distrib]

lemma tn_neg_le (Y : Matrix a a ℂ) (hY : Y.IsHermitian) : traceNorm (-Y) ≤ traceNorm Y := by
  obtain ⟨M, hM, hMe⟩ := exists_sign (-Y) (by simpa using hY.neg)
  have hM' : Contr (-M) := by
    intro v
    have := hM v
    rw [Matrix.neg_mulVec, ip_neg_right', Complex.neg_re, abs_neg]
    exact this
  rw [← hMe]
  have : (M * -Y).trace = ((-M) * Y).trace := by rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [this]
  exact le_trans (le_abs_self _) (re_trace_le Y hY _ hM')

lemma tn_sub_comm (Y Z : Matrix a a ℂ) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    traceNorm (Y - Z) = traceNorm (Z - Y) := by
  apply le_antisymm
  · have := tn_neg_le (Z - Y) (hZ.sub hY); rwa [neg_sub] at this
  · have := tn_neg_le (Y - Z) (hY.sub hZ); rwa [neg_sub] at this

/-- Partial trace as a Kraus map. -/
def Ka (x : c) : Matrix a (a × c) ℂ := Matrix.of fun o oa => if oa = (o, x) then 1 else 0

lemma ka_complete :
    (∑ x : c, Matrix.conjTranspose (Ka (a := a) x) * (Ka x : Matrix a (a × c) ℂ) :
      Matrix (a × c) (a × c) ℂ) = 1 := by
  refine Matrix.ext fun p p' => ?_
  rw [Matrix.sum_apply]
  have hterm : ∀ x : c, (Matrix.conjTranspose (Ka (a := a) x) * (Ka x : Matrix a (a × c) ℂ) :
      Matrix (a × c) (a × c) ℂ) p p' = if p.2 = x ∧ p' = p then 1 else 0 := by
    intro x
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Ka, Matrix.of_apply]
    rw [Finset.sum_eq_single p.1]
    · by_cases hx : p.2 = x
      · have e1 : p = (p.1, x) := Prod.ext rfl hx
        rw [if_pos e1, star_one, one_mul]
        by_cases hp : p' = p
        · rw [if_pos (hp.trans e1), if_pos ⟨hx, hp⟩]
        · rw [if_neg (fun h => hp (h.trans e1.symm)), if_neg (fun h => hp h.2)]
      · have e1 : p ≠ (p.1, x) := fun h => hx (by rw [h])
        rw [if_neg e1, star_zero, zero_mul, if_neg (fun h => hx h.1)]
    · intro o _ ho
      have : p ≠ (o, x) := fun h => ho (by rw [h])
      rw [if_neg this, star_zero, zero_mul]
    · simp
  simp_rw [hterm]
  by_cases hp : p' = p
  · subst hp
    rw [Matrix.one_apply_eq]
    rw [Finset.sum_eq_single p'.2]
    · simp
    · intro x _ hx; rw [if_neg]; rintro ⟨h, -⟩; exact hx h.symm
    · simp
  · rw [Matrix.one_apply_ne (Ne.symm hp)]
    apply Finset.sum_eq_zero; intro x _
    rw [if_neg]; rintro ⟨-, h⟩; exact hp h

lemma ptrace_kraus : (ptraceRight : Superop (a × c) a) = krausMap (fun x : c => Ka (a := a) x) := by
  apply LinearMap.ext; intro X
  ext i j
  simp only [ptraceRight, krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro x _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ka, Matrix.of_apply]
  rw [Finset.sum_eq_single (j, x)]
  · rw [Finset.sum_eq_single (i, x)]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  · intro p _ hp; simp [hp]
  · simp

lemma dnorm_ge' (Φ₁ Φ₂ : Superop a a) (h1 : IsChannel Φ₁) (h2 : IsChannel Φ₂)
    (σ : Matrix a a ℂ) (hσ : IsDensity σ) : traceNorm ((Φ₁ - Φ₂) σ) ≤ dnorm (Φ₁ - Φ₂) := by
  let e : a × Fin 1 ≃ a := Equiv.prodUnique a (Fin 1)
  have hσ' := density_submatrix σ hσ e
  have hT : tensorMap (Φ₁ - Φ₂) (idS (Fin 1)) (σ.submatrix e e) = ((Φ₁ - Φ₂) σ).submatrix e e := by
    ext i j
    rw [tensor_id_apply, Matrix.submatrix_apply, expand_apply2 (Φ₁ - Φ₂) σ]
    rfl
  have hH : ((Φ₁ - Φ₂) σ).IsHermitian := by
    rw [LinearMap.sub_apply]
    obtain ⟨k1, K1, hK1, rfl⟩ := h1
    obtain ⟨k2, K2, hK2, rfl⟩ := h2
    exact (herm_kraus2 K1 σ hσ.1.isHermitian).sub (herm_kraus2 K2 σ hσ.1.isHermitian)
  rw [← tn_submatrix _ hH e, ← hT]
  exact le_dnorm _ (dnorm_bdd2 Φ₁ Φ₂ h1 h2) 1 _ hσ'

end gen

end L38


namespace L38

open TN G

section proto

variable {O A : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]

def emb38 (anc : A → ℂ) : Matrix (O × A) O ℂ := Matrix.of fun oa o => if oa.1 = o then anc oa.2 else 0

lemma append_eq (anc : A → ℂ) :
    (appendRight (proj anc) : Superop O (O × A)) = conjChan (emb38 anc) := by
  apply LinearMap.ext; intro X
  refine Matrix.ext fun i j => ?_
  simp only [appendRight, conjChan, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  show X i.1 j.1 * proj anc i.2 j.2 = ∑ o', (∑ o, emb38 anc i o * X o o') * (emb38 anc)ᴴ o' j
  simp only [emb38, Matrix.conjTranspose_apply, Matrix.of_apply, proj]
  rw [Finset.sum_eq_single j.1]
  · rw [Finset.sum_eq_single i.1]
    · simp; ring
    · intro o _ ho; simp [Ne.symm ho]
    · simp
  · intro o _ ho; simp [Ne.symm ho]
  · simp

lemma emb_iso38 (anc : A → ℂ) (hanc : IsUnitVec anc) :
    (Matrix.conjTranspose (emb38 (O := O) anc) * (emb38 anc : Matrix (O × A) O ℂ) :
      Matrix O O ℂ) = 1 := by
  refine Matrix.ext fun o o' => ?_
  rw [Matrix.mul_apply]
  simp only [emb38, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single o]
  · by_cases h : o = o'
    · subst h
      rw [Matrix.one_apply_eq]
      simp only [if_true]
      have : ∀ x, star (anc x) * anc x = ((‖anc x‖ ^ 2 : ℝ) : ℂ) := by
        intro x; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
      simp_rw [this]
      rw [← Complex.ofReal_sum, hanc]; simp
    · rw [Matrix.one_apply_ne h]
      simp [h]
  · intro b _ hb; simp [hb]
  · simp

lemma uAt_unit {T : ℕ} (U : Fin (T + 1) → Matrix.unitaryGroup (O × A) ℂ) (t : ℕ) :
    ((uAt U t)ᴴ * uAt U t : Matrix (O × A) (O × A) ℂ) = 1 := by
  unfold uAt
  split_ifs with h
  · exact Unitary.star_mul_self_of_mem (U ⟨t, h⟩).2
  · simp

lemma run_aux_eq {T : ℕ} (Q : PureODProtocol O A T) (G : Matrix O O ℂ) (t : ℕ) :
    odRunAux (proj Q.anc) Q.U (conjChan G) t = conjChan (Q.isoAfter G t) := by
  induction t with
  | zero =>
    show conjChan (uAt Q.U 0) ∘ₗ appendRight (proj Q.anc) = conjChan (uAt Q.U 0 * emb38 Q.anc)
    rw [append_eq, conj_comp]
  | succ t ih =>
    show conjChan (uAt Q.U (t + 1)) ∘ₗ tensorMap (conjChan G) (idS A) ∘ₗ
        odRunAux (proj Q.anc) Q.U (conjChan G) t = conjChan (Q.isoAfter G (t + 1))
    rw [ih, tensor_conj, conj_comp, conj_comp, ← Matrix.mul_assoc]
    rfl

lemma iso_isometry {T : ℕ} (Q : PureODProtocol O A T) (G : Matrix O O ℂ) (hG : Gᴴ * G = 1)
    (t : ℕ) : (Matrix.conjTranspose (Q.isoAfter G t) * (Q.isoAfter G t : Matrix (O × A) O ℂ) :
      Matrix O O ℂ) = 1 := by
  induction t with
  | zero =>
    show (Matrix.conjTranspose (uAt Q.U 0 * emb38 Q.anc) *
      (uAt Q.U 0 * emb38 Q.anc : Matrix (O × A) O ℂ) : Matrix O O ℂ) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (uAt Q.U 0)ᴴ, uAt_unit,
      Matrix.one_mul]
    exact emb_iso38 _ Q.anc_unit
  | succ t ih =>
    show (Matrix.conjTranspose (uAt Q.U (t + 1) * (G ⊗ₖ (1 : Matrix A A ℂ)) * Q.isoAfter G t) *
      (uAt Q.U (t + 1) * (G ⊗ₖ (1 : Matrix A A ℂ)) * Q.isoAfter G t : Matrix (O × A) O ℂ) :
        Matrix O O ℂ) = 1
    have hGk : ((G ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (G ⊗ₖ (1 : Matrix A A ℂ)) :
        Matrix (O × A) (O × A) ℂ) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hG, Matrix.one_kronecker_one]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (uAt Q.U (t + 1))ᴴ, uAt_unit, Matrix.one_mul,
      ← Matrix.mul_assoc (G ⊗ₖ (1 : Matrix A A ℂ))ᴴ, hGk, Matrix.one_mul]
    exact ih

lemma run_kraus {T : ℕ} (Q : PureODProtocol O A T) (G : Matrix O O ℂ) :
    Q.run (conjChan G) = krausMap (fun x : A => Ka (a := O) x * Q.isoAfter G T) := by
  show ptraceRight ∘ₗ odRunAux (proj Q.anc) Q.U (conjChan G) T = _
  rw [run_aux_eq, ptrace_kraus, L3K.krausMap_comp_conjChan]

lemma run_complete {T : ℕ} (Q : PureODProtocol O A T) (G : Matrix O O ℂ) (hG : Gᴴ * G = 1) :
    ∑ x : A, Matrix.conjTranspose ((Ka (a := O) x : Matrix O (O × A) ℂ) *
      (Q.isoAfter G T : Matrix (O × A) O ℂ)) *
      ((Ka (a := O) x : Matrix O (O × A) ℂ) * (Q.isoAfter G T : Matrix (O × A) O ℂ)) = 1 := by
  calc ∑ x : A, Matrix.conjTranspose ((Ka (a := O) x : Matrix O (O × A) ℂ) *
        (Q.isoAfter G T : Matrix (O × A) O ℂ)) *
        ((Ka (a := O) x : Matrix O (O × A) ℂ) * (Q.isoAfter G T : Matrix (O × A) O ℂ))
      = ∑ x : A, Matrix.conjTranspose (Q.isoAfter G T) *
          ((Matrix.conjTranspose (Ka (a := O) x) * (Ka x : Matrix O (O × A) ℂ) :
            Matrix (O × A) (O × A) ℂ) * (Q.isoAfter G T : Matrix (O × A) O ℂ)) := by
        apply Finset.sum_congr rfl; intro x _
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = Matrix.conjTranspose (Q.isoAfter G T) *
          ((∑ x : A, Matrix.conjTranspose (Ka (a := O) x) * (Ka x : Matrix O (O × A) ℂ) :
            Matrix (O × A) (O × A) ℂ) * (Q.isoAfter G T : Matrix (O × A) O ℂ)) := by
        rw [Matrix.sum_mul, Matrix.mul_sum]
    _ = 1 := by
        rw [ka_complete, Matrix.one_mul]
        exact iso_isometry Q G hG T

lemma run_channel {T : ℕ} (Q : PureODProtocol O A T) (G : Matrix O O ℂ) (hG : Gᴴ * G = 1) :
    IsChannel (Q.run (conjChan G)) := by
  rw [run_kraus]
  exact kraus_channel _ (run_complete Q G hG)

end proto

end L38


namespace L38

open TN G

section sgns

lemma sgn_prod38 {k : ℕ} (a z : Bits k) :
    sgn a z = ∏ i, (if (a i && z i) = true then (-1 : ℂ) else 1) := by
  unfold sgn
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma sgn_mul38 {k : ℕ} (a b z : Bits k) : sgn a z * sgn b z = sgn (xorB a b) z := by
  rw [sgn_prod38, sgn_prod38, sgn_prod38, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases z i <;> simp

lemma star_sgn38 {k : ℕ} (a z : Bits k) : star (sgn a z) = sgn a z := by
  unfold sgn; simp

lemma chi_sum38 {k : ℕ} (d : Bits k) (hd : d ≠ fun _ => false) : ∑ z : Bits k, sgn d z = 0 := by
  simp_rw [sgn_prod38]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun i b => if (d i && b) = true then (-1 : ℂ) else 1)]
  obtain ⟨i, hi⟩ : ∃ i, d i = true := by
    by_contra h; push_neg at h; apply hd; funext i; simpa using h i
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi, Fintype.sum_bool]

lemma xor_ne {k : ℕ} (a b : Bits k) (h : a ≠ b) : xorB a b ≠ fun _ => false := by
  intro h'
  apply h
  funext i
  have := congrFun h' i
  unfold xorB at this
  cases ha : a i <;> cases hb : b i <;> simp_all

end sgns

end L38


namespace T2A

open TN

lemma pair_unit {n : ℕ} (x0 : Bits n) : IsUnitVec (pairInput (n := n) (m := 1) x0) := by
  unfold IsUnitVec
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x0]
  · have hc : ∀ y : Bits 1, ‖pairInput (n := n) (m := 1) x0 (x0, y)‖ ^ 2 = 1 / (2 : ℝ) ^ 1 := by
      intro y
      show ‖ket x0 x0 * plusState 1 y‖ ^ 2 = 1 / (2 : ℝ) ^ 1
      rw [show ket x0 x0 = (1 : ℂ) by simp [ket], one_mul]
      simp only [plusState]
      rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hc]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  · intro z _ hz
    apply Finset.sum_eq_zero; intro y _
    show ‖ket x0 z * plusState 1 y‖ ^ 2 = 0
    simp [ket, hz]
  · simp

lemma final_ineq (M N T a D u : ℝ) (hM1 : 1 ≤ M) (hN2 : 2 ≤ N) (hT0 : 0 ≤ T) (ha0 : 0 ≤ a)
    (hD0 : 0 < D) (hu0 : 0 ≤ u) (hS : u ^ 2 = Real.sqrt (M * N))
    (hMa : M * a = Real.sqrt (M * N)) (hDS : Real.sqrt (M * N) / Real.sqrt 2 ≤ D)
    (hmain : D / 8 ≤ 4 * (T * a + 2 * (T * T))) : 1 / 96 * min M u ≤ T := by
  by_contra hlt
  push_neg at hlt
  have hT1 : T < M / 96 := by
    have := lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left (min_le_left M u) (by norm_num))
    linarith
  have hT2 : T < u / 96 := by
    have := lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left (min_le_right M u) (by norm_num))
    linarith
  have hSpos : 0 < Real.sqrt (M * N) := Real.sqrt_pos.mpr (by nlinarith)
  have e1 : 4 * (T * a) ≤ Real.sqrt (M * N) / 24 := by
    have h1 : T * a ≤ M / 96 * a := mul_le_mul_of_nonneg_right hT1.le ha0
    have h2 : M / 96 * a = (M * a) / 96 := by ring
    rw [h2, hMa] at h1
    linarith
  have e2 : 8 * (T * T) ≤ Real.sqrt (M * N) / 1152 := by
    have h1 : T * T ≤ (u / 96) * (u / 96) := mul_le_mul hT2.le hT2.le hT0 (by positivity)
    have h2 : (u / 96) * (u / 96) = u ^ 2 / 9216 := by ring
    rw [h2, hS] at h1
    linarith
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hk : Real.sqrt (M * N) / (3 / 2) < Real.sqrt (M * N) / Real.sqrt 2 :=
    div_lt_div_of_pos_left hSpos (by positivity) hs2
  have h3 : Real.sqrt (M * N) / (3 / 2) = 2 / 3 * Real.sqrt (M * N) := by ring
  rw [h3] at hk
  linarith

end T2A

/-- **Theorem 2a** (Query complexity lower bound for distilling Grover oracles; arXiv:2609.31596v1,
Theorem 2a, p. 16). Any OD protocol that distills `O_{F_G}` into itself with precision `ϵ ≤ 1/2`, and
whose pre-query subspaces satisfy the KLC (38) for all `Z` errors of weight at most `r`, has query
complexity `T_OD = Ω(min{M_r, (M_r N)^{1/4}})` (39).
Encoding: `Ω` is one universal constant `c > 0` quantified before `n ≥ 1`, `r`, `ϵ` and the
protocol; the KL matrices `C_{t,f}` may depend on the round and the label; the protocol is written
with its ancilla purified to `|A⟩` (Sec. V); Grover oracles have one response qubit. -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (n r : ℕ), 1 ≤ n → ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits 1) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (groverSet n) ϵ →
        (∃ C : ℕ → (Bits n → Bits 1) → Matrix (Kr n r) (Kr n r) ℂ,
          ∀ t < T, ∀ f ∈ groverSet n, KLC r (Q.preProj f t) (C t f)) →
        c * min (Mr n r : ℝ) (((Mr n r : ℝ) * 2 ^ n) ^ ((1 : ℝ) / 4)) ≤ T := by
  refine ⟨1 / 96, by norm_num, ?_⟩
  intro n r hn ϵ hϵ A _ _ T Q hD hC
  obtain ⟨C, hC⟩ := hC
  have hKLC : ∀ t < T, ∀ x : Bits n, KLC r (Q.preProj (groverFun x) t) (C t (groverFun x)) :=
    fun t ht x => hC t ht _ ⟨x, rfl⟩
  have hDx : ∀ x : Bits n, dnorm (Q.run (boolOracle (groverFun x)) - boolOracle (groverFun x)) ≤ ϵ :=
    fun x => hD _ ⟨x, rfl⟩
  have hϵ0 : 0 ≤ ϵ := le_trans (G.dnorm_nonneg _) (hDx (fun _ => false))
  -- sizes
  have hN2 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hM1 : (1 : ℝ) ≤ Mr n r := by
    have : 1 ≤ Mr n r := by
      unfold Mr
      calc 1 = n.choose 0 := by simp
        _ ≤ ∑ j ∈ Finset.range (r + 1), n.choose j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le _) (by simp)
    exact_mod_cast this
  set N : ℝ := (2 : ℝ) ^ n with hNdef
  set M : ℝ := (Mr n r : ℝ) with hMdef
  -- the grover functions differ
  have hdiff : ∀ x y : Bits n, x ≠ y → groverFun x ≠ groverFun y ∧ groverFun x x ≠ groverFun y x := by
    intro x y hxy
    have h2 : groverFun x x ≠ groverFun y x := by
      intro h
      have := congrFun h 0
      simp [groverFun, hxy] at this
    exact ⟨fun h => h2 (by rw [h]), h2⟩
  -- the average progress at the start
  have hunit : ∀ (G : Matrix (Bits n × Bits 1) (Bits n × Bits 1) ℂ) (x : Bits n),
      (ip (Q.stateAfter G (pairInput x) 0) (Q.stateAfter G (pairInput x) 0)).re = 1 := by
    intro G x
    have hiso : (Matrix.conjTranspose (Q.isoAfter G 0) *
        (Q.isoAfter G 0 : Matrix ((Bits n × Bits 1) × A) (Bits n × Bits 1) ℂ) :
          Matrix (Bits n × Bits 1) (Bits n × Bits 1) ℂ) = 1 := by
      show (Matrix.conjTranspose (uAt Q.U 0 * L38.emb38 Q.anc) *
        (uAt Q.U 0 * L38.emb38 Q.anc : Matrix ((Bits n × Bits 1) × A) (Bits n × Bits 1) ℂ) :
          Matrix (Bits n × Bits 1) (Bits n × Bits 1) ℂ) = 1
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (uAt Q.U 0)ᴴ,
        L38.uAt_unit, Matrix.one_mul]
      exact L38.emb_iso38 _ Q.anc_unit
    have hu := L38.unit_iso _ hiso _ (T2A.pair_unit x)
    have h := TN.ip_self (Q.stateAfter G (pairInput x) 0)
    rw [h, Complex.ofReal_re]
    exact hu
  have hW0 : Q.avgProgress 0 = 1 := by
    unfold PureODProtocol.avgProgress
    have h1 : ∀ x y : Bits n, (if x = y then (0 : ℝ) else
        (ip (Q.stateAfter (boolOracleU (groverFun x)) (pairInput x) 0)
          (Q.stateAfter (boolOracleU (groverFun y)) (pairInput x) 0)).re) =
        if x = y then 0 else 1 := by
      intro x y
      split_ifs
      · rfl
      · exact hunit _ x
    simp_rw [h1]
    have h2 : ∀ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else 1) = N - 1 := by
      intro x
      have : ∑ y : Bits n, (if x = y then (0 : ℝ) else 1) =
          ∑ y : Bits n, (1 : ℝ) - ∑ y : Bits n, (if x = y then (1 : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
      rw [this, Finset.sum_ite_eq]
      simp [hNdef, Fintype.card_fun, Fintype.card_bool]
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hN1 : N - 1 ≠ 0 := by linarith
    have hN0 : N ≠ 0 := by linarith
    rw [← hNdef]
    field_simp
  -- the average progress at the end
  have hWT : Q.avgProgress T ≤ 7 / 8 := by
    unfold PureODProtocol.avgProgress
    have hb : ∀ x y : Bits n, (if x = y then (0 : ℝ) else
        (ip (Q.stateAfter (boolOracleU (groverFun x)) (pairInput x) T)
          (Q.stateAfter (boolOracleU (groverFun y)) (pairInput x) T)).re) ≤
        if x = y then 0 else 7 / 8 := by
      intro x y
      split_ifs with hxy
      · exact le_rfl
      · obtain ⟨hfg, hx0⟩ := hdiff x y hxy
        have h38 := lemma_38 Q (groverFun x) (groverFun y) hfg ϵ hϵ0 (by linarith) (hDx x) (hDx y)
          x hx0
        have hre := Complex.re_le_norm (ip (Q.stateAfter (boolOracleU (groverFun x)) (pairInput x) T)
          (Q.stateAfter (boolOracleU (groverFun y)) (pairInput x) T))
        have hsq : Real.sqrt (2 * ϵ - ϵ ^ 2) ≤ 7 / 8 := by
          rw [Real.sqrt_le_left (by norm_num)]
          nlinarith
        linarith
    have hsum : ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else
        (ip (Q.stateAfter (boolOracleU (groverFun x)) (pairInput x) T)
          (Q.stateAfter (boolOracleU (groverFun y)) (pairInput x) T)).re) ≤
        ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else 7 / 8) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hb x y
    have h2 : ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else 7 / 8) =
        7 / 8 * (N * (N - 1)) := by
      have : ∀ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else 7 / 8) = 7 / 8 * (N - 1) := by
        intro x
        have e : ∑ y : Bits n, (if x = y then (0 : ℝ) else 7 / 8) =
            ∑ y : Bits n, (7 / 8 : ℝ) - ∑ y : Bits n, (if x = y then (7 / 8 : ℝ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
        rw [e, Finset.sum_ite_eq]
        simp [hNdef, Fintype.card_fun, Fintype.card_bool]
        ring
      simp_rw [this]
      rw [Finset.sum_const, Finset.card_univ]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [← hNdef]
      ring
    have hpos : 0 < 1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1)) := by
      apply div_pos one_pos; rw [← hNdef]; nlinarith
    calc 1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1)) * ∑ x : Bits n, ∑ y : Bits n, (if x = y then (0 : ℝ) else
          (ip (Q.stateAfter (boolOracleU (groverFun x)) (pairInput x) T)
            (Q.stateAfter (boolOracleU (groverFun y)) (pairInput x) T)).re)
        ≤ 1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1)) * (7 / 8 * (N * (N - 1))) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left hsum hpos.le
      _ = 7 / 8 := by
          rw [← hNdef]
          have hN1 : N - 1 ≠ 0 := by linarith
          have hN0 : N ≠ 0 := by linarith
          field_simp
  -- per-step bound
  set a := Real.sqrt (N / M) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  set D := Real.sqrt (M * (N - 1)) with hDdef
  have hD0 : 0 < D := Real.sqrt_pos.mpr (by nlinarith)
  have hstep : ∀ t ∈ Finset.range T,
      |Q.avgProgress (t + 1) - Q.avgProgress t| ≤ 4 * (a + 2 * t) / D := by
    intro t ht
    rw [Finset.mem_range] at ht
    have h40 := lemma_40 hn Q r C hKLC t ht
    have h41 := lemma_41 Q r C hKLC t ht
    have hle : (∑ x : Bits n, christoffel (C t (groverFun x)) x) ≤ (a + 2 * t) ^ 2 :=
      le_trans h41 (min_le_right _ _)
    have hden : 0 < (Mr n r : ℝ) * ((2 : ℝ) ^ n - 1) := by nlinarith
    calc |Q.avgProgress (t + 1) - Q.avgProgress t|
        ≤ 4 * Real.sqrt ((∑ x : Bits n, christoffel (C t (groverFun x)) x) /
          ((Mr n r : ℝ) * ((2 : ℝ) ^ n - 1))) := h40
      _ ≤ 4 * Real.sqrt ((a + 2 * t) ^ 2 / ((Mr n r : ℝ) * ((2 : ℝ) ^ n - 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.sqrt_le_sqrt
          exact div_le_div_of_nonneg_right hle hden.le
      _ = 4 * (a + 2 * t) / D := by
          rw [Real.sqrt_div' _ hden.le, Real.sqrt_sq (by positivity)]
          ring
  -- telescoping
  have htel : Q.avgProgress 0 - Q.avgProgress T ≤
      ∑ t ∈ Finset.range T, |Q.avgProgress (t + 1) - Q.avgProgress t| := by
    have : Q.avgProgress 0 - Q.avgProgress T =
        ∑ t ∈ Finset.range T, (Q.avgProgress t - Q.avgProgress (t + 1)) := by
      rw [Finset.sum_range_sub']
    rw [this]
    apply Finset.sum_le_sum; intro t _
    rw [abs_sub_comm]
    exact le_abs_self _
  have hsumb : ∑ t ∈ Finset.range T, |Q.avgProgress (t + 1) - Q.avgProgress t| ≤
      4 * (T * a + 2 * (T * T)) / D := by
    calc ∑ t ∈ Finset.range T, |Q.avgProgress (t + 1) - Q.avgProgress t|
        ≤ ∑ t ∈ Finset.range T, 4 * (a + 2 * t) / D := Finset.sum_le_sum hstep
      _ ≤ ∑ t ∈ Finset.range T, 4 * (a + 2 * T) / D := by
          apply Finset.sum_le_sum; intro t ht
          rw [Finset.mem_range] at ht
          have : (t : ℝ) ≤ T := by exact_mod_cast ht.le
          apply div_le_div_of_nonneg_right _ hD0.le
          nlinarith
      _ = 4 * (T * a + 2 * (T * T)) / D := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hmain : D / 8 ≤ 4 * (T * a + 2 * (T * T)) := by
    have h1 : 1 / 8 ≤ 4 * (T * a + 2 * (T * T)) / D := by linarith
    rw [le_div_iff₀ hD0] at h1
    linarith
  -- conclude
  set u := ((Mr n r : ℝ) * 2 ^ n) ^ ((1 : ℝ) / 4) with hu
  have hu0 : 0 ≤ u := by positivity
  have hS : u ^ 2 = Real.sqrt (M * N) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    norm_num
    rfl
  have hMa : M * a = Real.sqrt (M * N) := by
    have h1 : (M * a) ^ 2 = M * N := by
      rw [mul_pow, ha, Real.sq_sqrt (by positivity)]
      field_simp
    rw [← h1, Real.sqrt_sq (by positivity)]
  have hDS : Real.sqrt (M * N) / Real.sqrt 2 ≤ D := by
    rw [div_le_iff₀ (by positivity), hDdef, ← Real.sqrt_mul' _ (by norm_num)]
    apply Real.sqrt_le_sqrt
    nlinarith
  exact T2A.final_ineq M N T a D u hM1 hN2 (Nat.cast_nonneg T) ha0 hD0 hu0 hS hMa hDS hmain
