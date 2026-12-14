-- Prove2me | solution 1 for ZSZLPCodes.eq22_ogs_basis
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:14:24.458565+00:00
-- url     : https://prove2.me/submissions/4a6664c6-0684-435c-8d0b-de0a84528a29

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode
import Definitions.hex_fe.hex_0f.Def_ZSZLPCodes_OGSGenerators

open Matrix

open ZSZLPCodes

namespace P2M_64908ce2

variable {G : Type*} [Group G] [Fintype G]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

noncomputable def ofVec (w : G → ZMod 2) : GA G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm w)

lemma ofVec_coeff (w : G → ZMod 2) (g : G) : (ofVec w).coeff g = w g := by
  first
  | rfl
  | simp [ofVec]

lemma leftReg_sum (p q : GA G) (g : G) : ∑ h, leftReg p g h * q.coeff h = (p * q).coeff g := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  all_goals first | rfl | (intro i; simp)

lemma rightReg_sum (p q : GA G) (g : G) : ∑ h, rightReg p g h * q.coeff h = (q * p).coeff g := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  all_goals first | exact Finset.sum_congr rfl (fun h _ => mul_comm _ _) | (intro i; simp)

lemma funext_fin2 {β : Type*} {f g : Fin 2 × G → β} (h0 : ∀ x, f (0, x) = g (0, x))
    (h1 : ∀ x, f (1, x) = g (1, x)) : f = g := by
  funext p
  obtain ⟨i, x⟩ := p
  revert x
  revert i
  exact Fin.forall_fin_two.mpr ⟨h0, h1⟩

lemma Hleft_mulVec (a b u0 u1 : GA G) (g : G) :
    (Hleft a b *ᵥ blockVec ![u0, u1]) g = (a * u0 + b * u1).coeff g := by
  have e : (Hleft a b *ᵥ blockVec ![u0, u1]) g =
      ∑ h, leftReg a g h * u0.coeff h + ∑ h, leftReg b g h * u1.coeff h := by
    change ∑ x : Fin 2 × G, Hleft a b g x * blockVec ![u0, u1] x = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals rfl
  rw [e, leftReg_sum, leftReg_sum, MonoidAlgebra.coeff_add, Finsupp.add_apply]

lemma Hright_mulVec (c d u0 u1 : GA G) (g : G) :
    (Hright c d *ᵥ blockVec ![u0, u1]) g = (u0 * c + u1 * d).coeff g := by
  have e : (Hright c d *ᵥ blockVec ![u0, u1]) g =
      ∑ h, rightReg c g h * u0.coeff h + ∑ h, rightReg d g h * u1.coeff h := by
    change ∑ x : Fin 2 × G, Hright c d g x * blockVec ![u0, u1] x = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals rfl
  rw [e, rightReg_sum, rightReg_sum, MonoidAlgebra.coeff_add, Finsupp.add_apply]

lemma lpHX_mulVec0 (a b c d u0 u1 u2 u3 : GA G) (g : G) :
    (lpHX a b c d *ᵥ blockVec ![u0, u1, u2, u3, 0]) (0, g) = (a * u0 + b * u2).coeff g := by
  have e : (lpHX a b c d *ᵥ blockVec ![u0, u1, u2, u3, 0]) (0, g) =
      ∑ h, leftReg a g h * u0.coeff h + ∑ h, (0 : Matrix G G (ZMod 2)) g h * u1.coeff h
      + ∑ h, leftReg b g h * u2.coeff h + ∑ h, (0 : Matrix G G (ZMod 2)) g h * u3.coeff h
      + ∑ h, (rightReg c)ᵀ g h * (0 : GA G).coeff h := by
    change ∑ x : Fin 5 × G, lpHX a b c d (0, g) x * blockVec ![u0, u1, u2, u3, 0] x = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    all_goals rfl
  rw [e, leftReg_sum, leftReg_sum]
  first
  | (simp only [Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Finsupp.zero_apply, Pi.zero_apply,
      MonoidAlgebra.coeff_add, Finsupp.add_apply]; done)
  | simp

lemma lpHX_mulVec1 (a b c d u0 u1 u2 u3 : GA G) (g : G) :
    (lpHX a b c d *ᵥ blockVec ![u0, u1, u2, u3, 0]) (1, g) = (a * u1 + b * u3).coeff g := by
  have e : (lpHX a b c d *ᵥ blockVec ![u0, u1, u2, u3, 0]) (1, g) =
      ∑ h, (0 : Matrix G G (ZMod 2)) g h * u0.coeff h + ∑ h, leftReg a g h * u1.coeff h
      + ∑ h, (0 : Matrix G G (ZMod 2)) g h * u2.coeff h + ∑ h, leftReg b g h * u3.coeff h
      + ∑ h, (rightReg d)ᵀ g h * (0 : GA G).coeff h := by
    change ∑ x : Fin 5 × G, lpHX a b c d (1, g) x * blockVec ![u0, u1, u2, u3, 0] x = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    all_goals rfl
  rw [e, leftReg_sum, leftReg_sum]
  first
  | (simp only [Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Finsupp.zero_apply, Pi.zero_apply,
      MonoidAlgebra.coeff_add, Finsupp.add_apply]; done)
  | simp

lemma lpHZ_mulVec0 (a b c d u0 u1 u2 u3 : GA G) (g : G) :
    (lpHZ a b c d *ᵥ blockVec ![u0, u1, u2, u3, 0]) (0, g) = (u0 * c + u1 * d).coeff g := by
  have e : (lpHZ a b c d *ᵥ blockVec ![u0, u1, u2, u3, 0]) (0, g) =
      ∑ h, rightReg c g h * u0.coeff h + ∑ h, rightReg d g h * u1.coeff h
      + ∑ h, (0 : Matrix G G (ZMod 2)) g h * u2.coeff h
      + ∑ h, (0 : Matrix G G (ZMod 2)) g h * u3.coeff h
      + ∑ h, (leftReg a)ᵀ g h * (0 : GA G).coeff h := by
    change ∑ x : Fin 5 × G, lpHZ a b c d (0, g) x * blockVec ![u0, u1, u2, u3, 0] x = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    all_goals rfl
  rw [e, rightReg_sum, rightReg_sum]
  first
  | (simp only [Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Finsupp.zero_apply, Pi.zero_apply,
      MonoidAlgebra.coeff_add, Finsupp.add_apply]; done)
  | simp

lemma lpHZ_mulVec1 (a b c d u0 u1 u2 u3 : GA G) (g : G) :
    (lpHZ a b c d *ᵥ blockVec ![u0, u1, u2, u3, 0]) (1, g) = (u2 * c + u3 * d).coeff g := by
  have e : (lpHZ a b c d *ᵥ blockVec ![u0, u1, u2, u3, 0]) (1, g) =
      ∑ h, (0 : Matrix G G (ZMod 2)) g h * u0.coeff h
      + ∑ h, (0 : Matrix G G (ZMod 2)) g h * u1.coeff h
      + ∑ h, rightReg c g h * u2.coeff h + ∑ h, rightReg d g h * u3.coeff h
      + ∑ h, (leftReg b)ᵀ g h * (0 : GA G).coeff h := by
    change ∑ x : Fin 5 × G, lpHZ a b c d (1, g) x * blockVec ![u0, u1, u2, u3, 0] x = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    all_goals rfl
  rw [e, rightReg_sum, rightReg_sum]
  first
  | (simp only [Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Finsupp.zero_apply, Pi.zero_apply,
      MonoidAlgebra.coeff_add, Finsupp.add_apply]; done)
  | simp

lemma rank_of_surj {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n (ZMod 2))
    (h : ∀ w : m → ZMod 2, ∃ v, A *ᵥ v = w) : A.rank = Fintype.card m := by
  have hr : LinearMap.range A.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨v, hv⟩ := h w
    exact ⟨v, hv⟩
  rw [Matrix.rank, hr, finrank_top, Module.finrank_pi]

lemma orth_of_mem_rowSpace {m n : Type*} [Fintype n] (H : Matrix m n (ZMod 2))
    (v x : n → ZMod 2) (hv : v ∈ rowSpace H) (hx : H *ᵥ x = 0) : v ⬝ᵥ x = 0 := by
  unfold rowSpace at hv
  induction hv using Submodule.span_induction with
  | mem y hy => obtain ⟨r, rfl⟩ := hy; exact congr_fun hx r
  | zero => simp
  | add y z _ _ hy hz => simp [add_dotProduct, hy, hz]
  | smul t y _ hy => simp [smul_dotProduct, hy]

lemma sum_single_mul_single [DecidableEq G] (g h : G) :
    ∑ x, (MonoidAlgebra.single g (1 : ZMod 2)).coeff x *
        (MonoidAlgebra.single h (1 : ZMod 2)).coeff x = if g = h then 1 else 0 := by
  have key : ∀ (k x : G), (MonoidAlgebra.single k (1 : ZMod 2)).coeff x =
      if k = x then 1 else 0 := fun k x => MonoidAlgebra.coeff_single_apply
  simp only [key]
  rw [Finset.sum_eq_single g]
  · rw [if_pos rfl, one_mul]
    by_cases hgh : g = h
    · rw [if_pos hgh, if_pos hgh.symm]
    · rw [if_neg hgh, if_neg (Ne.symm hgh)]
  · intro x _ hx
    rw [if_neg (Ne.symm hx), zero_mul]
  · intro hg; exact absurd (Finset.mem_univ g) hg

lemma ogs_dot [DecidableEq G] (a c : GA G) (b d : (GA G)ˣ) (g h : G) :
    ogsZ a b g ⬝ᵥ ogsX c d h = if g = h then 1 else 0 := by
  have e : ogsZ a b g ⬝ᵥ ogsX c d h =
      ∑ x, (MonoidAlgebra.single g (1 : ZMod 2)).coeff x *
          (MonoidAlgebra.single h (1 : ZMod 2)).coeff x
      + ∑ x, (0 : GA G).coeff x *
          (MonoidAlgebra.single h (1 : ZMod 2) * c * ((d⁻¹ : (GA G)ˣ) : GA G)).coeff x
      + ∑ x, (((b⁻¹ : (GA G)ˣ) : GA G) * a * MonoidAlgebra.single g (1 : ZMod 2)).coeff x *
          (0 : GA G).coeff x
      + ∑ x, (0 : GA G).coeff x * (0 : GA G).coeff x
      + ∑ x, (0 : GA G).coeff x * (0 : GA G).coeff x := by
    change ∑ x : Fin 5 × G, ogsZ a b g x * ogsX c d h x = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    all_goals rfl
  rw [e, sum_single_mul_single]
  first
  | (simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Finsupp.zero_apply, Pi.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero]; done)
  | simp

end P2M_64908ce2

open P2M_64908ce2 in
theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (a c : GA G) (b d : (GA G)ˣ) :
    ((Hleft a b).rank = Fintype.card G ∧ (Hright c d).rank = Fintype.card G ∧
        (lpHX a b c d).rank = 2 * Fintype.card G ∧ (lpHZ a b c d).rank = 2 * Fintype.card G ∧
        cssDim (lpHX a b c d) (lpHZ a b c d) = Fintype.card G) ∧
      (∀ g : G, lpHX a b c d *ᵥ ogsZ a b g = 0 ∧ lpHZ a b c d *ᵥ ogsX c d g = 0) ∧
      (∀ g h : G, ogsZ a b g ⬝ᵥ ogsX c d h = if g = h then 1 else 0) ∧
      (∀ α : G → ZMod 2, α ≠ 0 →
        (∑ g, α g • ogsZ a b g) ∉ rowSpace (lpHZ a b c d) ∧
          (∑ g, α g • ogsX c d g) ∉ rowSpace (lpHX a b c d)) := by
  -- ranks of the classical codes
  have hL : (Hleft a b).rank = Fintype.card G := by
    apply rank_of_surj
    intro w
    refine ⟨blockVec ![0, ((b⁻¹ : (GA G)ˣ) : GA G) * ofVec w], ?_⟩
    funext g
    rw [Hleft_mulVec, mul_zero, zero_add, Units.mul_inv_cancel_left, ofVec_coeff]
  have hR : (Hright c d).rank = Fintype.card G := by
    apply rank_of_surj
    intro w
    refine ⟨blockVec ![0, ofVec w * ((d⁻¹ : (GA G)ˣ) : GA G)], ?_⟩
    funext g
    rw [Hright_mulVec, zero_mul, zero_add, Units.inv_mul_cancel_right, ofVec_coeff]
  -- ranks of the quantum check matrices
  have hX : (lpHX a b c d).rank = 2 * Fintype.card G := by
    rw [rank_of_surj]
    · simp
    · intro w
      refine ⟨blockVec ![0, 0, ((b⁻¹ : (GA G)ˣ) : GA G) * ofVec (fun g => w (0, g)),
        ((b⁻¹ : (GA G)ˣ) : GA G) * ofVec (fun g => w (1, g)), 0], ?_⟩
      refine funext_fin2 (fun x => ?_) (fun x => ?_)
      · rw [lpHX_mulVec0, mul_zero, zero_add, Units.mul_inv_cancel_left, ofVec_coeff]
      · rw [lpHX_mulVec1, mul_zero, zero_add, Units.mul_inv_cancel_left, ofVec_coeff]
  have hZr : (lpHZ a b c d).rank = 2 * Fintype.card G := by
    rw [rank_of_surj]
    · simp
    · intro w
      refine ⟨blockVec ![0, ofVec (fun g => w (0, g)) * ((d⁻¹ : (GA G)ˣ) : GA G), 0,
        ofVec (fun g => w (1, g)) * ((d⁻¹ : (GA G)ˣ) : GA G), 0], ?_⟩
      refine funext_fin2 (fun x => ?_) (fun x => ?_)
      · rw [lpHZ_mulVec0, zero_mul, zero_add, Units.inv_mul_cancel_right, ofVec_coeff]
      · rw [lpHZ_mulVec1, zero_mul, zero_add, Units.inv_mul_cancel_right, ofVec_coeff]
  have hcss : cssDim (lpHX a b c d) (lpHZ a b c d) = Fintype.card G := by
    unfold cssDim
    rw [hX, hZr]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  -- the logical operators lie in the kernels
  have hZ : ∀ g : G, lpHX a b c d *ᵥ ogsZ a b g = 0 := by
    intro g
    unfold ogsZ
    refine funext_fin2 (fun x => ?_) (fun x => ?_)
    · rw [lpHX_mulVec0, mul_assoc, Units.mul_inv_cancel_left, MonoidAlgebra.coeff_add,
        Finsupp.add_apply]
      exact zmod2_add_self _
    · rw [lpHX_mulVec1]
      simp
  have hXk : ∀ g : G, lpHZ a b c d *ᵥ ogsX c d g = 0 := by
    intro g
    unfold ogsX
    refine funext_fin2 (fun x => ?_) (fun x => ?_)
    · rw [lpHZ_mulVec0, Units.inv_mul_cancel_right, MonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact zmod2_add_self _
    · rw [lpHZ_mulVec1]
      simp
  -- the pairing
  have hdot : ∀ g h : G, ogsZ a b g ⬝ᵥ ogsX c d h = if g = h then 1 else 0 :=
    fun g h => ogs_dot a c b d g h
  have hdot' : ∀ g h : G, ogsX c d g ⬝ᵥ ogsZ a b h = if h = g then 1 else 0 := by
    intro g h
    rw [dotProduct_comm]
    exact hdot h g
  refine ⟨⟨hL, hR, hX, hZr, hcss⟩, fun g => ⟨hZ g, hXk g⟩, hdot, ?_⟩
  -- independence modulo the row spaces
  intro α hα
  obtain ⟨h₀, hh₀⟩ : ∃ h, α h ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hα (funext hcon)
  have key1 : (∑ g, α g • ogsZ a b g) ⬝ᵥ ogsX c d h₀ = α h₀ := by
    rw [sum_dotProduct, Finset.sum_eq_single h₀]
    · rw [smul_dotProduct, hdot, if_pos rfl, smul_eq_mul, mul_one]
    · intro g _ hg
      rw [smul_dotProduct, hdot, if_neg hg, smul_zero]
    · intro hh; exact absurd (Finset.mem_univ h₀) hh
  have key2 : (∑ g, α g • ogsX c d g) ⬝ᵥ ogsZ a b h₀ = α h₀ := by
    rw [sum_dotProduct, Finset.sum_eq_single h₀]
    · rw [smul_dotProduct, hdot', if_pos rfl, smul_eq_mul, mul_one]
    · intro g _ hg
      rw [smul_dotProduct, hdot', if_neg (Ne.symm hg), smul_zero]
    · intro hh; exact absurd (Finset.mem_univ h₀) hh
  constructor
  · intro hmem
    have h1 := orth_of_mem_rowSpace _ _ _ hmem (hXk h₀)
    rw [key1] at h1
    exact hh₀ h1
  · intro hmem
    have h1 := orth_of_mem_rowSpace _ _ _ hmem (hZ h₀)
    rw [key2] at h1
    exact hh₀ h1
