-- Prove2me | solution 1 for ZSZLPCodes.corollary_C_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:20:04.849826+00:00
-- url     : https://prove2.me/submissions/7318ba0e-bdaa-4fa9-b047-8bbe528d0975

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_fe.hex_80.Def_ZSZLPCodes_ZSZGroup

open Matrix

open ZSZLPCodes

namespace P2M_92cab637_C2

open scoped commutatorElement

open Classical in
/-- `σ = Σ_{k ∈ [G,G]} k ∈ F₂[G]` (local copy). -/
noncomputable def sig (G : Type*) [Group G] [Fintype G] : GA G :=
  ∑ k ∈ Finset.univ.filter (fun g : G => g ∈ commutator G), MonoidAlgebra.of (ZMod 2) G k

/-- In `F₂[G]`, every element is its own additive inverse. -/
lemma add_self {G : Type*} [Group G] (x : GA G) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

variable {G : Type*} [Group G] [Fintype G]

/-- `c σ = σ` for `c ∈ [G, G]`. -/
lemma of_mul_sig {c : G} (hc : c ∈ commutator G) :
    MonoidAlgebra.of (ZMod 2) G c * sig G = sig G := by
  unfold sig
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun k => c * k) (fun k => c⁻¹ * k) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Subgroup.mul_mem _ hc ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hc) ha
  · intro a _
    simp
  · intro a _
    simp
  · intro a _
    exact (map_mul (MonoidAlgebra.of (ZMod 2) G) c a).symm

/-- `g h σ = h g σ` for `g, h ∈ G`. -/
lemma mul_comm_sig_of (g h : G) :
    MonoidAlgebra.of (ZMod 2) G g * MonoidAlgebra.of (ZMod 2) G h * sig G =
      MonoidAlgebra.of (ZMod 2) G h * MonoidAlgebra.of (ZMod 2) G g * sig G := by
  have hc : (g * h)⁻¹ * (h * g) ∈ commutator G := by
    have : (g * h)⁻¹ * (h * g) = ⁅h⁻¹, g⁻¹⁆ := by
      rw [commutatorElement_def]
      group
    rw [this, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have key : MonoidAlgebra.of (ZMod 2) G h * MonoidAlgebra.of (ZMod 2) G g =
      MonoidAlgebra.of (ZMod 2) G g * MonoidAlgebra.of (ZMod 2) G h *
        MonoidAlgebra.of (ZMod 2) G ((g * h)⁻¹ * (h * g)) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    group
  rw [key, mul_assoc (MonoidAlgebra.of (ZMod 2) G g * MonoidAlgebra.of (ZMod 2) G h),
    of_mul_sig hc]

/-- `a b σ = b a σ` for all `a, b ∈ F₂[G]`. -/
lemma mul_comm_sig (a b : GA G) : a * b * sig G = b * a * sig G := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h => exact mul_comm_sig_of g h
    | add x y hx hy => simp only [mul_add, add_mul, hx, hy]
    | smul r x hx => simp only [mul_smul_comm, smul_mul_assoc, hx]
  | add x y hx hy => simp only [add_mul, mul_add, hx, hy]
  | smul r x hx => simp only [smul_mul_assoc, mul_smul_comm, hx]

/-- Coefficient of a product as a convolution sum. -/
lemma coeff_mul_eq_sum (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  intro h
  simp

/-- `wt (x y) ≤ wt x · wt y`. -/
lemma wt_mul_le (x y : GA G) : wt (x * y) ≤ wt x * wt y := by
  classical
  unfold wt
  exact (Finset.card_le_card (MonoidAlgebra.support_coeff_mul_subset x y)).trans
    Finset.card_mul_le

/-- `wt (Σ_{k ∈ S} k) ≤ |S|`. -/
lemma wt_sum_of_le (S : Finset G) : wt (∑ k ∈ S, MonoidAlgebra.of (ZMod 2) G k) ≤ S.card := by
  classical
  unfold wt
  apply Finset.card_le_card
  intro x hx
  rw [MonoidAlgebra.coeff_sum, Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hx
  by_contra hxS
  apply hx
  apply Finset.sum_eq_zero
  intro k hk
  have : k ≠ x := fun h => hxS (h ▸ hk)
  simp [this]

/-- `wt σ ≤ |[G,G]|`. -/
lemma wt_sig_le : wt (sig G) ≤ Nat.card (commutator G) := by
  classical
  unfold sig
  refine (wt_sum_of_le _).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun x => by simp)).symm

/-- `σ ≠ 0` (its coefficient at `1` is `1`). -/
lemma sig_ne_zero : sig G ≠ 0 := by
  classical
  intro h
  have h1 : (sig G).coeff 1 = 1 := by
    unfold sig
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h1
      exfalso
      apply h1
      simp
  rw [h] at h1
  simp at h1

/-- Hamming weight of a two-block vector. -/
lemma hamming_two (u w : GA G) :
    hammingNorm (fun p : Fin 2 × G => (![u, w] p.1).coeff p.2) = wt u + wt w := by
  classical
  have hsupp : ∀ p : GA G, wt p = ∑ y, if p.coeff y ≠ 0 then 1 else 0 := by
    intro p
    unfold wt
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp
  unfold hammingNorm
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, hsupp u, hsupp w]
  rfl

/-- `H_left (u, w) = a u + b w`. -/
lemma Hleft_mulVec (a b u w : GA G) :
    Hleft a b *ᵥ (fun p : Fin 2 × G => (![u, w] p.1).coeff p.2) =
      fun g => (a * u + b * w).coeff g := by
  funext g
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : ∀ y, Hleft a b g (0, y) = a.coeff (g * y⁻¹) := fun y => rfl
  have h1 : ∀ y, Hleft a b g (1, y) = b.coeff (g * y⁻¹) := fun y => rfl
  simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_eq_sum, coeff_mul_eq_sum]

lemma codeDistance_le {m n : Type*} [Fintype n] (H : Matrix m n (ZMod 2)) (v : n → ZMod 2)
    (hv : H *ᵥ v = 0) (hne : v ≠ 0) : codeDistance H ≤ (hammingNorm v : ℕ∞) := by
  unfold codeDistance
  exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le hne le_rfl))

/-- Theorem C.2 (copied from the accepted proof): `d ≤ (wt a + wt b) |[G,G]|`. -/
theorem thmC2 {G : Type*} [Group G] [Fintype G] (a b : GA G)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    codeDistance (Hleft a b) ≤ (((wt a + wt b) * Nat.card (commutator G) : ℕ) : ℕ∞) := by
  classical
  have key : ∀ u w : GA G, a * u + b * w = 0 → (u ≠ 0 ∨ w ≠ 0) →
      codeDistance (Hleft a b) ≤ ((wt u + wt w : ℕ) : ℕ∞) := by
    intro u w huw hne
    rw [← hamming_two u w]
    apply codeDistance_le
    · rw [Hleft_mulVec, huw]
      funext g
      simp
    · intro h0
      rcases hne with hu | hw
      · apply hu
        ext y
        have := congrFun h0 (0, y)
        simpa using this
      · apply hw
        ext y
        have := congrFun h0 (1, y)
        simpa using this
  have hwa : 1 ≤ wt a := by
    unfold wt
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finsupp.support_eq_empty,
      MonoidAlgebra.coeff_eq_zero]
    exact ha
  set K := Nat.card (commutator G) with hK
  by_cases h : a * sig G = 0
  · refine (key (sig G) 0 (by rw [h, mul_zero, add_zero])
      (Or.inl sig_ne_zero)).trans ?_
    have h1 := wt_sig_le (G := G)
    have h2 : wt (0 : GA G) = 0 := by unfold wt; simp
    have : wt (sig G) + wt (0 : GA G) ≤ (wt a + wt b) * K := by
      rw [h2, add_zero]
      calc wt (sig G) ≤ K := h1
        _ = 1 * K := (one_mul K).symm
        _ ≤ (wt a + wt b) * K := Nat.mul_le_mul_right K (by omega)
    exact_mod_cast this
  · refine (key (b * sig G) (a * sig G) ?_ (Or.inr h)).trans ?_
    · rw [← mul_assoc, ← mul_assoc, mul_comm_sig a b, add_self]
    · have h1 := wt_mul_le b (sig G)
      have h2 := wt_mul_le a (sig G)
      have h3 := wt_sig_le (G := G)
      have : wt (b * sig G) + wt (a * sig G) ≤ (wt a + wt b) * K := by
        calc wt (b * sig G) + wt (a * sig G)
            ≤ wt b * wt (sig G) + wt a * wt (sig G) :=
              Nat.add_le_add h1 h2
          _ ≤ wt b * K + wt a * K :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h3)
          _ = (wt a + wt b) * K := by ring
      exact_mod_cast this

end P2M_92cab637_C2

namespace P2M_92cab637

open scoped commutatorElement

lemma comm_formula {N H : Type*} [CommGroup N] [CommGroup H] (φ : H →* MulAut N)
    (g h : N ⋊[φ] H) :
    ⁅g, h⁆ = SemidirectProduct.inl
      ((g.left⁻¹ * φ h.right g.left)⁻¹ * (h.left⁻¹ * φ g.right h.left)) := by
  have key : ∀ x, φ g.right (φ h.right ((φ g.right).symm x)) = φ h.right x := by
    intro x
    have hc : φ g.right * φ h.right = φ h.right * φ g.right := by
      rw [← map_mul, ← map_mul, mul_comm]
    calc φ g.right (φ h.right ((φ g.right).symm x))
        = (φ g.right * φ h.right) ((φ g.right).symm x) := rfl
      _ = (φ h.right * φ g.right) ((φ g.right).symm x) := by rw [hc]
      _ = φ h.right x := by simp [MulAut.mul_apply]
  ext
  · simp only [commutatorElement_def, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.left_inl]
    simp [key]
    ac_rfl
  · simp [commutatorElement_def]

variable (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₁] [NeZero ℓ₂] (q : ℤ) (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1)

omit [NeZero ℓ₁] in
lemma twistHom_one :
    twistHom ℓ₁ ℓ₂ q hq (Multiplicative.ofAdd 1) = twistUnit ℓ₁ ℓ₂ q hq := by
  rw [twistHom, AddMonoidHom.coe_toMultiplicativeLeft]
  simp only [Function.comp_apply, toAdd_ofAdd]
  have : (1 : ZMod ℓ₂) = ((1 : ℤ) : ZMod ℓ₂) := by simp
  rw [this, ZMod.lift_coe]
  simp

omit [NeZero ℓ₁] in
lemma twistHom_val (h : Multiplicative (ZMod ℓ₂)) :
    ((twistHom ℓ₁ ℓ₂ q hq h : (ZMod ℓ₁)ˣ) : ZMod ℓ₁) =
      (q : ZMod ℓ₁) ^ (Multiplicative.toAdd h).val := by
  have h2 : h = (Multiplicative.ofAdd (1 : ZMod ℓ₂)) ^ (Multiplicative.toAdd h).val := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl
  conv_lhs => rw [h2]
  rw [map_pow, twistHom_one, Units.val_pow_eq_pow_val]
  simp [twistUnit]

omit [NeZero ℓ₁] in
lemma action_apply (h : Multiplicative (ZMod ℓ₂)) (n : Multiplicative (ZMod ℓ₁)) :
    zszAction ℓ₁ ℓ₂ q hq h n = Multiplicative.ofAdd
      (((twistHom ℓ₁ ℓ₂ q hq h : (ZMod ℓ₁)ˣ) : ZMod ℓ₁) * Multiplicative.toAdd n) := rfl

lemma ofAdd_mul_mem (c t : ZMod ℓ₁) :
    Multiplicative.ofAdd (c * t) ∈ Subgroup.zpowers (Multiplicative.ofAdd c) := by
  refine ⟨(t.val : ℤ), ?_⟩
  simp only
  rw [← ofAdd_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  simp [mul_comm]

lemma act_mem (h : Multiplicative (ZMod ℓ₂)) (n : Multiplicative (ZMod ℓ₁)) :
    n⁻¹ * zszAction ℓ₁ ℓ₂ q hq h n ∈
      Subgroup.zpowers (Multiplicative.ofAdd ((q - 1 : ℤ) : ZMod ℓ₁)) := by
  have key : n⁻¹ * zszAction ℓ₁ ℓ₂ q hq h n = Multiplicative.ofAdd (((q - 1 : ℤ) : ZMod ℓ₁) *
      ((∑ i ∈ Finset.range (Multiplicative.toAdd h).val, (q : ZMod ℓ₁) ^ i) *
        Multiplicative.toAdd n)) := by
    rw [action_apply, twistHom_val]
    have hg := geom_sum_mul (q : ZMod ℓ₁) (Multiplicative.toAdd h).val
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    push_cast
    linear_combination (-(Multiplicative.toAdd n)) * hg
  rw [key]
  exact ofAdd_mul_mem ℓ₁ _ _

lemma zszX_zpow :
    zszX ℓ₁ ℓ₂ q hq ^ (q - 1) =
      SemidirectProduct.inl (Multiplicative.ofAdd ((q - 1 : ℤ) : ZMod ℓ₁)) := by
  rw [zszX, ← map_zpow, ← ofAdd_zsmul, zsmul_one]

lemma comm_le : commutator (ZSZ ℓ₁ ℓ₂ q hq) ≤ Subgroup.zpowers (zszX ℓ₁ ℓ₂ q hq ^ (q - 1)) := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ h _
  rw [comm_formula, zszX_zpow, ← MonoidHom.map_zpowers]
  exact ⟨_, Subgroup.mul_mem _ (Subgroup.inv_mem _ (act_mem ℓ₁ ℓ₂ q hq _ _))
    (act_mem ℓ₁ ℓ₂ q hq _ _), rfl⟩

lemma le_comm : Subgroup.zpowers (zszX ℓ₁ ℓ₂ q hq ^ (q - 1)) ≤ commutator (ZSZ ℓ₁ ℓ₂ q hq) := by
  rw [Subgroup.zpowers_le]
  have : zszX ℓ₁ ℓ₂ q hq ^ (q - 1) = ⁅zszY ℓ₁ ℓ₂ q hq, zszX ℓ₁ ℓ₂ q hq⁆ := by
    rw [comm_formula, zszX_zpow]
    congr 1
    simp [zszX, zszY, action_apply, twistHom_one, twistUnit]
    exact div_eq_inv_mul _ _
  rw [this, commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma comm_eq : commutator (ZSZ ℓ₁ ℓ₂ q hq) = Subgroup.zpowers (zszX ℓ₁ ℓ₂ q hq ^ (q - 1)) :=
  le_antisymm (comm_le ℓ₁ ℓ₂ q hq) (le_comm ℓ₁ ℓ₂ q hq)

lemma card_eq : Nat.card (Subgroup.zpowers (zszX ℓ₁ ℓ₂ q hq ^ (q - 1))) =
    ℓ₁ / Int.gcd (ℓ₁ : ℤ) (q - 1) := by
  rw [Nat.card_zpowers, zszX_zpow, orderOf_injective _ SemidirectProduct.inl_injective,
    orderOf_ofAdd_eq_addOrderOf]
  generalize q - 1 = m
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simp [Int.gcd, ZMod.addOrderOf_coe _ (NeZero.ne ℓ₁)]
  · simp [Int.gcd, addOrderOf_neg, ZMod.addOrderOf_coe _ (NeZero.ne ℓ₁)]

end P2M_92cab637

theorem solution (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₁] [NeZero ℓ₂] (q : ℤ)
    (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) :
    commutator (ZSZ ℓ₁ ℓ₂ q hq) = Subgroup.zpowers (zszX ℓ₁ ℓ₂ q hq ^ (q - 1)) ∧
      Nat.card (commutator (ZSZ ℓ₁ ℓ₂ q hq)) = ℓ₁ / Int.gcd (ℓ₁ : ℤ) (q - 1) ∧
      ∀ a b : GA (ZSZ ℓ₁ ℓ₂ q hq), a ≠ 0 → b ≠ 0 →
        codeDistance (Hleft a b) ≤
          (((wt a + wt b) * (ℓ₁ / Int.gcd (ℓ₁ : ℤ) (q - 1)) : ℕ) : ℕ∞) := by
  have h1 := P2M_92cab637.comm_eq ℓ₁ ℓ₂ q hq
  have h2 : Nat.card (commutator (ZSZ ℓ₁ ℓ₂ q hq)) = ℓ₁ / Int.gcd (ℓ₁ : ℤ) (q - 1) := by
    rw [h1]
    exact P2M_92cab637.card_eq ℓ₁ ℓ₂ q hq
  refine ⟨h1, h2, ?_⟩
  intro a b ha hb
  rw [← h2]
  exact P2M_92cab637_C2.thmC2 a b ha hb
