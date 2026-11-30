-- Prove2me | solution 1 for GlobalTheory.GLq.FrobRecHC.hcT_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:44:05.273103+00:00
-- url     : https://prove2.me/submissions/ba585dcd-4286-4ab4-8af3-ecd7d65f524d

import Theorems.hex_8f.hex_15.Thm_GlobalTheory_GLm_ParBasic_card_par
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocity
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial GlobalTheory.GLm.ParBasic
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.FrobRecHC

section
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}

theorem aux_tl_apply (M : Mt g (a + b)) (i j : Fin a) : tl a M i j = M (Fin.castAdd b i) (Fin.castAdd b j) := by
  unfold tl entN
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl

theorem aux_br_apply (M : Mt g (a + b)) (i j : Fin b) : br a b M i j = M (Fin.natAdd a i) (Fin.natAdd a j) := by
  unfold br entN
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl

theorem aux_inPar_one (n : ℕ) : InPar a (1 : Mt g n) := by
  intro i j hj hi
  rw [Matrix.one_apply, if_neg]
  intro h; rw [h] at hi; omega

theorem aux_toG_val {n : ℕ} {M : Mt g n} (h : IsUnit M) : (toG M).val = M := by
  unfold toG
  rw [dif_pos h, IsUnit.unit_spec]

theorem aux_inPar_mul {x y : Mt g (a + b)} (hx : InPar a x) (hy : InPar a y) : InPar a (x * y) := by
  intro i j hj hi
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : (k : ℕ) < a
  · rw [hx i k hk hi, zero_mul]
  · rw [hy k j hj (not_lt.mp hk), mul_zero]

theorem aux_inPar_pow (x : Gn g (a + b)) (h : InPar a (x : Mt g (a + b))) (n : ℕ) :
    InPar a ((x ^ n : Gn g (a + b)) : Mt g (a + b)) := by
  induction n with
  | zero => rw [pow_zero, Units.val_one]; exact aux_inPar_one _
  | succ n ih => rw [pow_succ, Units.val_mul]; exact aux_inPar_mul ih h

theorem aux_inPar_inv (x : Gn g (a + b)) (h : InPar a (x : Mt g (a + b))) :
    InPar a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) := by
  have : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  have e : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hpos : 0 < orderOf x := orderOf_pos x
    rw [← pow_succ', show orderOf x - 1 + 1 = orderOf x by omega, pow_orderOf_eq_one]
  rw [e]; exact aux_inPar_pow x h _

theorem aux_inPar_iff (x : Gn g (a + b)) :
    InPar a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) ↔ InPar a (x : Mt g (a + b)) := by
  constructor
  · intro h
    have := aux_inPar_inv x⁻¹ h
    rwa [inv_inv] at this
  · exact aux_inPar_inv x

theorem aux_tl_mul {x y : Mt g (a + b)} (hy : InPar a y) : tl a (x * y) = tl a x * tl a y := by
  funext i j
  rw [aux_tl_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have : ∑ k : Fin b, x (Fin.castAdd b i) (Fin.natAdd a k) * y (Fin.natAdd a k) (Fin.castAdd b j) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hy _ _ (by simp) (by simp), mul_zero]
  rw [this, add_zero]
  exact Finset.sum_congr rfl (fun k _ => by rw [aux_tl_apply, aux_tl_apply])

theorem aux_br_mul {x y : Mt g (a + b)} (hx : InPar a x) : br a b (x * y) = br a b x * br a b y := by
  funext i j
  rw [aux_br_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have : ∑ k : Fin a, x (Fin.natAdd a i) (Fin.castAdd b k) * y (Fin.castAdd b k) (Fin.natAdd a j) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hx _ _ (by simp) (by simp), zero_mul]
  rw [this, zero_add]
  exact Finset.sum_congr rfl (fun k _ => by rw [aux_br_apply, aux_br_apply])

theorem aux_tl_one : tl a (1 : Mt g (a + b)) = 1 := by
  funext i j
  rw [aux_tl_apply, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.ext_iff]

theorem aux_br_one : br a b (1 : Mt g (a + b)) = 1 := by
  funext i j
  rw [aux_br_apply, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.ext_iff]

theorem aux_units (x : Gn g (a + b)) (h : InPar a (x : Mt g (a + b))) :
    IsUnit (tl a (x : Mt g (a + b))) ∧ IsUnit (br a b (x : Mt g (a + b))) := by
  have hi := aux_inPar_inv x h
  have e : (x : Mt g (a + b)) * ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := Units.mul_inv x
  have t : tl a (x : Mt g (a + b)) * tl a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := by
    rw [← aux_tl_mul hi, e, aux_tl_one]
  have s : br a b (x : Mt g (a + b)) * br a b ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := by
    rw [← aux_br_mul h, e, aux_br_one]
  exact ⟨⟨⟨_, _, t, mul_eq_one_comm.mp t⟩, rfl⟩, ⟨⟨_, _, s, mul_eq_one_comm.mp s⟩, rfl⟩⟩

theorem aux_toG_inv (x : Gn g (a + b)) (h : InPar a (x : Mt g (a + b))) :
    (toG (tl a (x : Mt g (a + b))))⁻¹ = toG (tl a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b))) ∧
    (toG (br a b (x : Mt g (a + b))))⁻¹ = toG (br a b ((x⁻¹ : Gn g (a + b)) : Mt g (a + b))) := by
  have hi := aux_inPar_inv x h
  have e : (x : Mt g (a + b)) * ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := Units.mul_inv x
  have t : tl a (x : Mt g (a + b)) * tl a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := by
    rw [← aux_tl_mul hi, e, aux_tl_one]
  have s : br a b (x : Mt g (a + b)) * br a b ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := by
    rw [← aux_br_mul h, e, aux_br_one]
  have u1 := aux_units x h
  have ee : ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) * (x : Mt g (a + b)) = 1 := Units.inv_mul x
  have u2 : IsUnit (tl a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b))) ∧ IsUnit (br a b ((x⁻¹ : Gn g (a + b)) : Mt g (a + b))) :=
    aux_units x⁻¹ hi
  constructor
  · refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, aux_toG_val u1.1, aux_toG_val u2.1, Units.val_one, t]
  · refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, aux_toG_val u1.2, aux_toG_val u2.2, Units.val_one, s]

theorem aux_fz_eq (χ : Gn g (a + b) → ℂ) (Φ : Gn g a → Gn g b → ℂ) (x : Gn g (a + b)) :
    fz χ Φ x = if InPar a (x : Mt g (a + b)) then
      χ x * Φ (toG (tl a (x : Mt g (a + b))))⁻¹ (toG (br a b (x : Mt g (a + b))))⁻¹ else 0 := by
  unfold fz
  by_cases h : InPar a (x : Mt g (a + b))
  · rw [if_pos h, if_pos (aux_inPar_inv x h), (aux_toG_inv x h).1, (aux_toG_inv x h).2]
  · rw [if_neg h, if_neg (fun h' => h ((aux_inPar_iff x).mp h')), mul_zero]

theorem aux_fibre (χ : Gn g (a + b) → ℂ) (Φ : Gn g a → Gn g b → ℂ) (x : Gn g (a + b)) :
    (∑ p : Gn g a × Gn g b, if InPar a (x : Mt g (a + b)) ∧ tl a (x : Mt g (a + b)) = (p.1 : Mt g a) ∧
        br a b (x : Mt g (a + b)) = (p.2 : Mt g b) then χ x * Φ p.1⁻¹ p.2⁻¹ else 0) = fz χ Φ x := by
  rw [aux_fz_eq]
  by_cases h : InPar a (x : Mt g (a + b))
  · have u := aux_units x h
    rw [if_pos h, Finset.sum_eq_single (toG (tl a (x : Mt g (a + b))), toG (br a b (x : Mt g (a + b))))]
    · rw [if_pos ⟨h, (aux_toG_val u.1).symm, (aux_toG_val u.2).symm⟩]
    · intro p _ hp
      refine if_neg (fun hc => hp ?_)
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · rw [aux_toG_val u.1]; exact hc.2.1.symm
      · rw [aux_toG_val u.2]; exact hc.2.2.symm
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun p _ => if_neg (fun hc => h hc.1))

theorem aux_rhs (χ : Gn g (a + b) → ℂ) (Φ : Gn g a → Gn g b → ℂ) :
    ip (fun p : Gn g a × Gn g b => res a b χ p.1 p.2) (fun p => Φ p.1 p.2) =
      ((Fintype.card (Gn g a) * Fintype.card (Gn g b) * g ^ (a * b) : ℕ) : ℂ)⁻¹ * ∑ z, fz χ Φ z := by
  have key : ∑ p : Gn g a × Gn g b, res a b χ p.1 p.2 * Φ (p⁻¹).1 (p⁻¹).2
      = ((g : ℂ) ^ (a * b))⁻¹ * ∑ z, fz χ Φ z := by
    have e1 : ∀ p : Gn g a × Gn g b, res a b χ p.1 p.2 * Φ (p⁻¹).1 (p⁻¹).2
        = ((g : ℂ) ^ (a * b))⁻¹ * ∑ x : Gn g (a + b), (if InPar a (x : Mt g (a + b)) ∧
            tl a (x : Mt g (a + b)) = (p.1 : Mt g a) ∧ br a b (x : Mt g (a + b)) = (p.2 : Mt g b)
            then χ x * Φ p.1⁻¹ p.2⁻¹ else 0) := by
      intro p
      unfold res
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [ite_mul, zero_mul]
      rfl
    rw [Finset.sum_congr rfl (fun p _ => e1 p), ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => aux_fibre χ Φ x)
  unfold ip
  rw [key, Fintype.card_prod, ← mul_assoc, ← mul_inv]
  push_cast
  ring
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial GlobalTheory.GLm.ParBasic
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.FrobRecHC
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (a b n : ℕ), n = a + b → ∀ (χ : Gn g n → ℂ) (Φ : Gn g a → Gn g b → ℂ),
    IsClass χ → ip χ (hcT a b Φ n) = ip (fun p : Gn g a × Gn g b => res a b χ p.1 p.2) (fun p => Φ p.1 p.2)  := by
  intro g _ a b n hn χ Φ hχ
  subst hn
  have : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  rw [aux_rhs]
  have hP : (Finset.univ.filter fun p : Gn g (a + b) => InPar a (p : Mt g (a + b))).card
      = Fintype.card (Gn g a) * Fintype.card (Gn g b) * g ^ (a * b) := card_par
  unfold ip hcT
  rw [hP]
  set c : ℂ := ((Fintype.card (Gn g a) * Fintype.card (Gn g b) * g ^ (a * b) : ℕ) : ℂ)⁻¹ with hc
  have step : ∀ y : Gn g (a + b), ∑ x : Gn g (a + b), χ x *
      (if InPar a ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b)) then
        Φ (toG (tl a ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b))))
          (toG (br a b ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b)))) else 0)
      = ∑ z, fz χ Φ z := by
    intro y
    let e : Gn g (a + b) ≃ Gn g (a + b) := (MulAut.conj y).toEquiv
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have h1 : y⁻¹ * (e z)⁻¹ * y = z⁻¹ := by
      show y⁻¹ * (y * z * y⁻¹)⁻¹ * y = z⁻¹
      group
    have h2 : χ (e z) = χ z := hχ z y
    rw [h1, h2]
    rfl
  have swap : ∑ x : Gn g (a + b), χ x * (c * ∑ y : Gn g (a + b),
      (if InPar a ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b)) then
        Φ (toG (tl a ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b))))
          (toG (br a b ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b)))) else 0))
      = c * ((Fintype.card (Gn g (a + b)) : ℂ) * ∑ z, fz χ Φ z) := by
    have e1 : ∀ x : Gn g (a + b), χ x * (c * ∑ y : Gn g (a + b),
        (if InPar a ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b)) then
          Φ (toG (tl a ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b))))
            (toG (br a b ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b)))) else 0))
        = c * ∑ y : Gn g (a + b), χ x *
        (if InPar a ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b)) then
          Φ (toG (tl a ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b))))
            (toG (br a b ((y⁻¹ * x⁻¹ * y : Gn g (a + b)) : Mt g (a + b)))) else 0) := by
      intro x; rw [← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl (fun x _ => e1 x), ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl (fun y _ => step y), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [swap]
  have hG : (Fintype.card (Gn g (a + b)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

