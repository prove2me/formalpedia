-- Prove2me | solution 1 for PeterfalviProblem.exists_masterFormula_of_minus_anchor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:13:52.672249+00:00
-- url     : https://prove2.me/submissions/b122c386-a826-4223-99be-12ff751e2dd3

import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
import Theorems.hex_c1.hex_ed.Thm_PeterfalviProblem_exchange_relation
import Theorems.hex_71.hex_b5.Thm_PeterfalviProblem_sqSelect_of_isSquare
import Theorems.hex_91.hex_f5.Thm_PeterfalviProblem_sqSelect_of_not_isSquare
import Theorems.hex_db.hex_52.Thm_PeterfalviProblem_Paley_pow_injective_of_cube
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_ae.hex_f6.Thm_PeterfalviProblem_isSquare_or_isSquare_neg_galois
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_82.hex_68.Thm_PeterfalviProblem_legWeight_false
import Theorems.hex_01.hex_08.Thm_PeterfalviProblem_legWeight_true
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
import Theorems.hex_8a.hex_65.Thm_PeterfalviProblem_not_isSquare_neg_one_galois
import Theorems.hex_4c.hex_aa.Thm_PeterfalviProblem_not_isSquare_of_isSquare_neg
import Theorems.hex_db.hex_8c.Thm_PeterfalviProblem_skewPair_edge_left_ne_zero
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.legWeight_false
attribute [local simp] PeterfalviProblem.legWeight_true
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow


section
namespace PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open scoped Classical in
/-- Let `A₀ ≠ 0` and `x ≠ 0`, with `x / A₀` a square. Then `x` and `A₀` are both squares or
both non-squares, so the selector returns `vS`. -/
private theorem sqSelect_ite_same {A₀ x vS vO : GaloisField p q} (hA₀ : A₀ ≠ 0)
    (hx0 : x ≠ 0) (hxs : IsSquare (x * A₀⁻¹)) :
    sqSelect x (if IsSquare A₀ then vS else vO) (if IsSquare A₀ then vO else vS) = vS := by
  by_cases hA : IsSquare A₀
  · have hxsq : IsSquare x := by
      rw [show x = x * A₀⁻¹ * A₀ by field_simp]
      exact hxs.mul hA
    rw [sqSelect_of_isSquare hxsq, if_pos hA]
  · have hxsq : ¬IsSquare x := by
      intro hxq
      exact hA (by rw [show A₀ = x * (x * A₀⁻¹)⁻¹ by field_simp]; exact hxq.mul hxs.inv)
    rw [sqSelect_of_not_isSquare hxsq, if_neg hA]
open scoped Classical in
/-- If instead `-(x / A₀)` is a square, then exactly one of `x` and `A₀` is a square, and the
selector returns `vO`. -/
private theorem sqSelect_ite_opp {A₀ x vS vO : GaloisField p q}
    (hneg1 : ¬IsSquare (-1 : GaloisField p q))
    (hdichA : IsSquare A₀ ∨ IsSquare (-A₀)) (hA₀ : A₀ ≠ 0) (hx0 : x ≠ 0)
    (hxs : IsSquare (-(x * A₀⁻¹))) :
    sqSelect x (if IsSquare A₀ then vS else vO) (if IsSquare A₀ then vO else vS) = vO := by
  by_cases hA : IsSquare A₀
  · have hxsq : ¬IsSquare x := by
      refine not_isSquare_of_isSquare_neg hneg1 hx0 ?_
      rw [show -x = -(x * A₀⁻¹) * A₀ by field_simp]
      exact hxs.mul hA
    rw [sqSelect_of_not_isSquare hxsq, if_pos hA]
  · have hAneg : IsSquare (-A₀) := hdichA.resolve_left hA
    have hxsq : IsSquare x := by
      rw [show x = -(x * A₀⁻¹) * -A₀ by field_simp]
      exact hxs.mul hAneg
    rw [sqSelect_of_isSquare hxsq, if_neg hA]
private theorem master_div {K D A B d₀e d₁e : GaloisField p q} (hD : D ≠ 0)
    (h : K * D = A * d₀e - B * d₁e) : K = A * D⁻¹ * d₀e - B * D⁻¹ * d₁e := by
  have hK : K = (A * d₀e - B * d₁e) * D⁻¹ := by
    rw [← h, mul_assoc, mul_inv_cancel₀ hD, mul_one]
  rw [hK]
  ring
private theorem pin2_of_exchange {e : ℕ} {Kp Kr W₂ V₂ W₄ V₄ D₀ D₁ d₀ d₁ : GaloisField p q}
    (hD₀ : D₀ ≠ 0)
    (h1 : Kp + W₂ * (d₁ * D₀⁻¹) ^ e - -Kr * (D₁ * D₀⁻¹) ^ e - W₄ * (d₀ * D₀⁻¹) ^ e = 0)
    (h2 : Kr + V₂ * (d₁ * D₀⁻¹) ^ e - -Kp * (D₁ * D₀⁻¹) ^ e - V₄ * (d₀ * D₀⁻¹) ^ e = 0) :
    Kp * (D₀ ^ e * D₀ ^ e - D₁ ^ e * D₁ ^ e)
      = (W₄ * D₀ ^ e - V₄ * D₁ ^ e) * d₀ ^ e - (W₂ * D₀ ^ e - V₂ * D₁ ^ e) * d₁ ^ e := by
  have hcancel : (D₀⁻¹) ^ e * D₀ ^ e = 1 := by
    rw [inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ hD₀)
  linear_combination (D₀ ^ e * D₀ ^ e) * h1 - (D₁ ^ e * D₀ ^ e) * h2
    - (W₂ * d₁ ^ e * D₀ ^ e + Kr * D₁ ^ e * D₀ ^ e - W₄ * d₀ ^ e * D₀ ^ e
      - V₂ * d₁ ^ e * D₁ ^ e - Kp * (D₁ ^ e * D₁ ^ e) + V₄ * d₀ ^ e * D₁ ^ e) * hcancel
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {a₀ a₁ b₀ b₁ : normOneUnits p q}
    (haa : normOneVal a₀ = normOneVal a₁ + 1) (hbb : normOneVal b₀ = normOneVal b₁ + 1)
    (hneA : normOneVal a₀ ≠ normOneVal b₀)
    (hcollA : normOneVal b₀ ^ e - normOneVal a₀ ^ e
      ≠ normOneVal b₁ ^ e - normOneVal a₁ ^ e)
    (hantiA : normOneVal b₁ ^ e - normOneVal a₁ ^ e
      ≠ -(normOneVal b₀ ^ e - normOneVal a₀ ^ e))
    (hanchor : IsSquare (-((normOneVal b₁ ^ e - normOneVal a₁ ^ e)
      * (normOneVal b₀ ^ e - normOneVal a₀ ^ e)⁻¹))) :
    ∃ lamP lamM : GaloisField p q, MasterFormula e lamP lamM := by
  subst hp
  classical
  have hq0 : q ≠ 0 := hqprime.ne_zero
  have hneg1 := not_isSquare_neg_one_galois rfl hq0 hqodd
  have hDA0 : normOneVal b₀ ^ e - normOneVal a₀ ^ e ≠ 0 :=
    skewPair_edge_left_ne_zero hcube hneA
  have hdichA := isSquare_or_isSquare_neg_galois rfl hq0 hqodd hDA0
  have hD2 : (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
        * (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
      - (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e
        * (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (show
        ((normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
          - (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e)
        * ((normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
          + (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e) = 0 by linear_combination h0)
      with h | h
    · exact hcollA (Paley.pow_injective_of_cube hcube (sub_eq_zero.mp h))
    · have h' : (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
          = (-(normOneVal b₁ ^ e - normOneVal a₁ ^ e)) ^ e := by
        rw [he.neg_pow]
        linear_combination h
      have hba := Paley.pow_injective_of_cube hcube h'
      exact hantiA (by linear_combination hba)
  refine ⟨if IsSquare (normOneVal b₀ ^ e - normOneVal a₀ ^ e) then
      ((normOneVal a₁ ^ (e * e) - normOneVal a₀ ^ (e * e))
          * (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
        - (normOneVal b₁ ^ (e * e) - normOneVal b₀ ^ (e * e))
          * (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e)
        * ((normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
            * (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
          - (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e
            * (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e)⁻¹
    else
      ((normOneVal a₁ ^ (e * e) - normOneVal a₀ ^ (e * e))
          * (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e
        - (normOneVal b₁ ^ (e * e) - normOneVal b₀ ^ (e * e))
          * (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e)
        * ((normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
            * (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
          - (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e
            * (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e)⁻¹,
    if IsSquare (normOneVal b₀ ^ e - normOneVal a₀ ^ e) then
      ((normOneVal a₁ ^ (e * e) - normOneVal a₀ ^ (e * e))
          * (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e
        - (normOneVal b₁ ^ (e * e) - normOneVal b₀ ^ (e * e))
          * (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e)
        * ((normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
            * (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
          - (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e
            * (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e)⁻¹
    else
      ((normOneVal a₁ ^ (e * e) - normOneVal a₀ ^ (e * e))
          * (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
        - (normOneVal b₁ ^ (e * e) - normOneVal b₀ ^ (e * e))
          * (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e)
        * ((normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
            * (normOneVal b₀ ^ e - normOneVal a₀ ^ e) ^ e
          - (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e
            * (normOneVal b₁ ^ e - normOneVal a₁ ^ e) ^ e)⁻¹, ?_⟩
  intro p₀ p₁ r₀ r₁ hpp hrr hne
  have hd0 : normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ 0 :=
    skewPair_edge_left_ne_zero hcube hne
  have hne₁ : normOneVal p₁ ≠ normOneVal r₁ :=
    fun h => hne (by linear_combination hpp - hrr + h)
  have hd1 : normOneVal r₁ ^ e - normOneVal p₁ ^ e ≠ 0 :=
    skewPair_edge_left_ne_zero hcube hne₁
  have hr₂0 : (normOneVal r₁ ^ e - normOneVal p₁ ^ e)
      * (normOneVal b₀ ^ e - normOneVal a₀ ^ e)⁻¹ ≠ 0 :=
    mul_ne_zero hd1 (inv_ne_zero hDA0)
  have hr₄0 : (normOneVal r₀ ^ e - normOneVal p₀ ^ e)
      * (normOneVal b₀ ^ e - normOneVal a₀ ^ e)⁻¹ ≠ 0 :=
    mul_ne_zero hd0 (inv_ne_zero hDA0)
  rcases isSquare_or_isSquare_neg_galois rfl hq0 hqodd hr₂0 with hb₂ | hb₂ <;>
    rcases isSquare_or_isSquare_neg_galois rfl hq0 hqodd hr₄0 with hb₄ | hb₄
  · have hEX := exchange_relation data rfl hqprime hq3 hqodd he hcube hexp
      hpp hrr haa hbb hne hneA true false true hb₂ hanchor hb₄
    simp only [legWeight_true, legWeight_false] at hEX
    have hpin := pin2_of_exchange hDA0 hEX.1 hEX.2
    rw [sqSelect_ite_same hDA0 hd0 hb₄, sqSelect_ite_same hDA0 hd1 hb₂]
    linear_combination master_div hD2 hpin
  · have hEX := exchange_relation data rfl hqprime hq3 hqodd he hcube hexp
      hpp hrr haa hbb hne hneA true false false hb₂ hanchor hb₄
    simp only [legWeight_true, legWeight_false] at hEX
    have hpin := pin2_of_exchange hDA0 hEX.1 hEX.2
    rw [sqSelect_ite_opp hneg1 hdichA hDA0 hd0 hb₄, sqSelect_ite_same hDA0 hd1 hb₂]
    linear_combination master_div hD2 hpin
  · have hEX := exchange_relation data rfl hqprime hq3 hqodd he hcube hexp
      hpp hrr haa hbb hne hneA false false true hb₂ hanchor hb₄
    simp only [legWeight_true, legWeight_false] at hEX
    have hpin := pin2_of_exchange hDA0 hEX.1 hEX.2
    rw [sqSelect_ite_same hDA0 hd0 hb₄, sqSelect_ite_opp hneg1 hdichA hDA0 hd1 hb₂]
    linear_combination master_div hD2 hpin
  · have hEX := exchange_relation data rfl hqprime hq3 hqodd he hcube hexp
      hpp hrr haa hbb hne hneA false false false hb₂ hanchor hb₄
    simp only [legWeight_false] at hEX
    have hpin := pin2_of_exchange hDA0 hEX.1 hEX.2
    rw [sqSelect_ite_opp hneg1 hdichA hDA0 hd0 hb₄,
      sqSelect_ite_opp hneg1 hdichA hDA0 hd1 hb₂]
    linear_combination master_div hD2 hpin
end PeterfalviProblem
