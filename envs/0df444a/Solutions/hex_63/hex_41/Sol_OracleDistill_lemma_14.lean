-- Prove2me | solution 1 for OracleDistill.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:54:33.584846+00:00
-- url     : https://prove2.me/submissions/284a0a2f-d756-4d84-83f3-efc6bb2179d6

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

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

/-- **Lemma 14** (Sequential recovery satisfies the recovery identity; arXiv:2609.31596v1, Lemma 14,
p. 46). For every maximal candidate weight `r_seq` with `r ≤ r_seq ≤ n`, the sequential recovery
satisfies the recovery identity (B22), `Rec_{r_seq} ∘ E_I ∘ Enc_I = I_DI` (B67), for every channel
`E_I` whose Kraus operators are linear combinations of `{Z^{e⃗} : e⃗ ∈ K_r^L}`.

Standing assumption of Sec. B 2 (PDF 35): the query states satisfy the EOC for `r` errors. The
sequential recovery uses any admissible order of `K_{r_seq}`. -/
theorem solution {n : ℕ} (Θs : Bits n → ℂ) (r rseq L : ℕ) (hr : r ≤ rseq) (hrseq : rseq ≤ n)
    (hEOC : EOC Θs r) (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) :
    RecoveryIdentity Θs L r (seqRec Θs ord L) := by
  intro j K hK hKspan
  have hΘ := L14.eoc_unit hEOC
  have hnd := hord.1
  have hmemo := hord.2.1
  -- coefficients of the Kraus operators in the `Z`-string basis
  have hspan : ∀ i, ∃ c : {e : Fin L → Bits n // ∀ l, weight (e l) ≤ r} → ℂ,
      ∑ e, c e • piMat (fun l => zStr (e.1 l)) = K i := by
    intro i
    have h := hKspan i
    have heq : errSpan n L r = Submodule.span ℂ (Set.range
        (fun e : {e : Fin L → Bits n // ∀ l, weight (e l) ≤ r} => piMat fun l => zStr (e.1 l))) := by
      unfold errSpan; congr 1; ext M; constructor
      · rintro ⟨e, he, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩
      · rintro ⟨⟨e, he⟩, rfl⟩; exact ⟨e, he, rfl⟩
    rw [heq] at h
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  choose c hc using hspan
  -- the outcome determined by an error pattern
  let mt : (Fin L → Option (Fin ord.length)) → (Fin L → Bits n) → Prop :=
    fun o e => ∀ l, ∃ k : Fin ord.length, o l = some k ∧ k.val = ord.idxOf (e l)
  let lam : (Fin L → Option (Fin ord.length)) → Fin j → ℂ :=
    fun o i => ∑ e, c i e * (if mt o e.1 then 1 else 0)
  -- the Kraus operators of the composite
  have hT : ∀ o i (q : QI n L) (x a : Bits n),
      (seqKraus Θs ord o * ((K i ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * encIV Θs L)) (q, x) a =
        if x = a then lam o i * L14.phiE Θs (fun l => accepted ord (o l)) q else 0 := by
    intro o i q x a
    rw [← hc i]
    have hlin : ((∑ e, c i e • piMat (fun l => zStr (e.1 l))) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) =
        ∑ e, c i e • (piMat (fun l => zStr (e.1 l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) := by
      ext u v
      simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [hlin]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_apply, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    have hb : ∀ e : {e : Fin L → Bits n // ∀ l, weight (e l) ≤ r},
        (seqKraus Θs ord o * ((piMat (fun l => zStr (e.1 l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) *
          encIV Θs L)) (q, x) a =
        if x = a ∧ mt o e.1 then ∏ l, (zStr (e.1 l) *ᵥ Θs) (q l) else 0 :=
      fun e => L14.T_basis Θs r rseq hr hEOC ord hord o e.1 e.2 q x a
    simp_rw [hb]
    by_cases hxa : x = a
    · simp only [hxa, true_and, if_true]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hm : mt o e.1
      · have heq := L14.matches_eq ord hnd o e.1 hm
          (fun l => (hmemo (e.1 l)).mpr (le_trans (e.2 l) hr))
        rw [if_pos hm, if_pos hm, heq]
        unfold L14.phiE; ring
      · rw [if_neg hm, if_neg hm]; ring
    · simp [hxa]
  -- assemble the channel
  unfold seqRec encI
  rw [L14K.tensorMap_krausMap_id, L14K.krausMap_comp_conjChan, LinearMap.comp_assoc,
    L14K.krausMap_comp]
  apply LinearMap.ext; intro X
  ext x x'
  simp only [LinearMap.comp_apply, ptraceLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    L14K.krausMap_apply, Matrix.sum_apply, idS, LinearMap.id_apply]
  -- entries of each Kraus term
  have hterm : ∀ (p : (Fin L → Option (Fin ord.length)) × Fin j) (q : QI n L),
      (seqKraus Θs ord p.1 * ((K p.2 ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * encIV Θs L) * X *
        (seqKraus Θs ord p.1 * ((K p.2 ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * encIV Θs L))ᴴ)
          (q, x) (q, x') =
        lam p.1 p.2 * star (lam p.1 p.2) *
          (L14.phiE Θs (fun l => accepted ord (p.1 l)) q *
            star (L14.phiE Θs (fun l => accepted ord (p.1 l)) q)) * X x x' := by
    intro p q
    rw [Matrix.mul_apply]
    have h1 : ∀ b, (seqKraus Θs ord p.1 * ((K p.2 ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * encIV Θs L) *
        X) (q, x) b = lam p.1 p.2 * L14.phiE Θs (fun l => accepted ord (p.1 l)) q * X x b := by
      intro b
      rw [Matrix.mul_apply]
      simp only [hT, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    simp only [h1, Matrix.conjTranspose_apply, hT]
    rw [Finset.sum_eq_single x']
    · rw [if_pos rfl, star_mul']; ring
    · intro b _ hb; rw [if_neg (Ne.symm hb), star_zero, mul_zero]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hphi : ∀ o : Fin L → Option (Fin ord.length),
      ∑ q : QI n L, L14.phiE Θs (fun l => accepted ord (o l)) q *
        star (L14.phiE Θs (fun l => accepted ord (o l)) q) = 1 := by
    intro o
    have h := L14.nsq_phiE Θs r hEOC (fun l => accepted ord (o l))
    have h2 := L14.ip_self (L14.phiE Θs (fun l => accepted ord (o l)))
    rw [h, Complex.ofReal_one] at h2
    unfold ip at h2
    rw [← h2]
    push_cast
    apply Finset.sum_congr rfl; intro q _; ring
  have hsum1 : ∀ p : (Fin L → Option (Fin ord.length)) × Fin j,
      ∑ q : QI n L, lam p.1 p.2 * star (lam p.1 p.2) *
        (L14.phiE Θs (fun l => accepted ord (p.1 l)) q *
          star (L14.phiE Θs (fun l => accepted ord (p.1 l)) q)) * X x x' =
      lam p.1 p.2 * star (lam p.1 p.2) * X x x' := by
    intro p
    rw [← Finset.sum_mul, ← Finset.mul_sum, hphi, mul_one]
  simp_rw [hsum1]
  rw [← Finset.sum_mul]
  suffices hfin : ∑ p : (Fin L → Option (Fin ord.length)) × Fin j,
      lam p.1 p.2 * star (lam p.1 p.2) = 1 by rw [hfin, one_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  -- the unique outcome of a correctable pattern
  have huniq : ∀ (o : Fin L → Option (Fin ord.length))
      (e e' : {e : Fin L → Bits n // ∀ l, weight (e l) ≤ r}), mt o e.1 → mt o e'.1 → e = e' := by
    intro o e e' h1 h2
    apply Subtype.ext
    rw [← L14.matches_eq ord hnd o e.1 h1 (fun l => (hmemo (e.1 l)).mpr (le_trans (e.2 l) hr)),
      ← L14.matches_eq ord hnd o e'.1 h2 (fun l => (hmemo (e'.1 l)).mpr (le_trans (e'.2 l) hr))]
  have hcount : ∀ e : {e : Fin L → Bits n // ∀ l, weight (e l) ≤ r},
      ∑ o : Fin L → Option (Fin ord.length), (if mt o e.1 then (1 : ℂ) else 0) = 1 := by
    intro e
    have hmem' : ∀ l, e.1 l ∈ ord := fun l => (hmemo (e.1 l)).mpr (le_trans (e.2 l) hr)
    let o₀ : Fin L → Option (Fin ord.length) :=
      fun l => some ⟨ord.idxOf (e.1 l), List.idxOf_lt_length_of_mem (hmem' l)⟩
    have hiff : ∀ o, mt o e.1 ↔ o = o₀ := by
      intro o
      constructor
      · intro h
        funext l
        obtain ⟨k, hk, hkv⟩ := h l
        rw [hk]
        simp only [o₀, Option.some.injEq]
        exact Fin.ext hkv
      · rintro rfl l
        exact ⟨_, rfl, rfl⟩
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    simp
  have hlam : ∀ i, ∑ o : Fin L → Option (Fin ord.length), lam o i * star (lam o i) =
      ∑ e, c i e * star (c i e) := by
    intro i
    have h1 : ∀ o : Fin L → Option (Fin ord.length), lam o i * star (lam o i) =
        ∑ e, c i e * star (c i e) * (if mt o e.1 then 1 else 0) := by
      intro o
      by_cases hex : ∃ e : {e : Fin L → Bits n // ∀ l, weight (e l) ≤ r}, mt o e.1
      · obtain ⟨e₀, he₀⟩ := hex
        have hl : lam o i = c i e₀ := by
          simp only [lam]
          rw [Finset.sum_eq_single e₀]
          · rw [if_pos he₀, mul_one]
          · intro e _ hne
            rw [if_neg (fun h => hne (huniq o e e₀ h he₀)), mul_zero]
          · simp
        rw [hl, Finset.sum_eq_single e₀]
        · rw [if_pos he₀, mul_one]
        · intro e _ hne
          rw [if_neg (fun h => hne (huniq o e e₀ h he₀)), mul_zero]
        · simp
      · push_neg at hex
        have hl : lam o i = 0 := by
          simp only [lam]
          apply Finset.sum_eq_zero; intro e _; rw [if_neg (hex e), mul_zero]
        rw [hl, zero_mul]
        symm
        apply Finset.sum_eq_zero; intro e _; rw [if_neg (hex e), mul_zero]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    rw [← Finset.mul_sum, hcount e, mul_one]
  simp_rw [hlam]
  -- completeness of the Kraus operators on `Θ^{⊗L}`
  have hnormL : L14.nsq (L14.thetaL Θs L) = 1 := by
    rw [L14.thetaL_eq]; exact L14.nsq_phiE Θs r hEOC _
  have hk := L14.kraus_norm K hK (L14.thetaL Θs L) hnormL
  have hexp : ∀ i, ((L14.nsq (K i *ᵥ L14.thetaL Θs L) : ℝ) : ℂ) = ∑ e, c i e * star (c i e) := by
    intro i
    rw [← L14.ip_self, ← hc i, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, ← L14.phiE_eq]
    rw [L14.ip_sum_left]
    apply Finset.sum_congr rfl; intro e _
    rw [← L14.ip_sum_right]
    rw [Finset.sum_eq_single e]
    · rw [L14.ip_smul_left, L14.ip_smul_right, L14.ip_phiE_orth Θs r hEOC _ _ e.2 e.2, if_pos rfl]
      ring
    · intro e' _ hne
      rw [L14.ip_smul_left, L14.ip_smul_right, L14.ip_phiE_orth Θs r hEOC _ _ e.2 e'.2,
        if_neg (fun h => hne (Subtype.ext h).symm)]
      ring
    · simp
  rw [← Finset.sum_congr rfl (fun i _ => hexp i)]
  push_cast at hk ⊢
  exact_mod_cast hk

