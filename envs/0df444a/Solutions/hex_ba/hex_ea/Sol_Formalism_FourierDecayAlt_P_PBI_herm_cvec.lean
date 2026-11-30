-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.herm_cvec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:51.805215+00:00
-- url     : https://prove2.me/submissions/de8079ab-645f-4331-bd95-a047a7c71a93

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {z' ν' : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (hz' : inWb k r z') (hν : inWb k r ν') (hνz : herm (Hpk k r) ν' z' = 0)
    (hνν : herm (Hpk k r) ν' ν' = 1) (c d : Co r) :
    herm (Hpk k r) (cvec k z' ν' c) (cvec k z' ν' d) = hco (Tz k r z') c d := by
  have hH : ∀ i j, conj (Hpk k r j i) = Hpk k r i j := by
    intro i j
    simp only [Hpk, Matrix.of_apply]
    split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> first | omega | rfl | simp
  have hsym : ∀ v w : Fin (2 * r + k + 1) → ℂ,
      herm (Hpk k r) v w = conj (herm (Hpk k r) w v) := by
    intro v w
    simp only [herm, dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul, Complex.star_def, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hH j i]
    ring
  have a1 : ∀ v v' w : Fin (2 * r + k + 1) → ℂ,
      herm (Hpk k r) (v + v') w = herm (Hpk k r) v w + herm (Hpk k r) v' w := by
    intro v v' w; simp only [herm, Matrix.mulVec_add, dotProduct_add]
  have s1 : ∀ (x : ℂ) (v w : Fin (2 * r + k + 1) → ℂ),
      herm (Hpk k r) (x • v) w = x * herm (Hpk k r) v w := by
    intro x v w; simp only [herm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have a2 : ∀ v w w' : Fin (2 * r + k + 1) → ℂ,
      herm (Hpk k r) v (w + w') = herm (Hpk k r) v w + herm (Hpk k r) v w' := by
    intro v w w'; rw [hsym, a1, map_add, ← hsym, ← hsym]
  have s2 : ∀ (x : ℂ) (v w : Fin (2 * r + k + 1) → ℂ),
      herm (Hpk k r) v (x • w) = conj x * herm (Hpk k r) v w := by
    intro x v w; rw [hsym, s1, map_mul, ← hsym]
  have m1 : ∀ (f : Fin r → Fin (2 * r + k + 1) → ℂ) (w : Fin (2 * r + k + 1) → ℂ),
      herm (Hpk k r) (∑ a, f a) w = ∑ a, herm (Hpk k r) (f a) w := fun f w =>
    map_sum (AddMonoidHom.mk' (fun v => herm (Hpk k r) v w) fun v v' => a1 v v' w) f Finset.univ
  have m2 : ∀ (v : Fin (2 * r + k + 1) → ℂ) (f : Fin r → Fin (2 * r + k + 1) → ℂ),
      herm (Hpk k r) v (∑ a, f a) = ∑ a, herm (Hpk k r) v (f a) := fun v f =>
    map_sum (AddMonoidHom.mk' (fun w => herm (Hpk k r) v w) fun w w' => a2 v w w') f Finset.univ
  have hmv : ∀ p : Fin (2 * r + k + 1), Hpk k r *ᵥ Pi.single p (1 : ℂ) = fun i => Hpk k r i p := by
    intro p; ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hst : ∀ q : Fin (2 * r + k + 1),
      star (Pi.single q (1 : ℂ) : Fin (2 * r + k + 1) → ℂ) = (Pi.single q (1 : ℂ) : Fin (2 * r + k + 1) → ℂ) := by
    intro q; ext i; by_cases h : i = q <;> simp [Pi.single_apply, h]
  have hsing : ∀ p q : Fin (2 * r + k + 1),
      herm (Hpk k r) (Pi.single p 1) (Pi.single q 1) = Hpk k r q p := by
    intro p q; simp only [herm, hmv, hst]; simp [dotProduct, Pi.single_apply]
  have hpw : ∀ (p : Fin (2 * r + k + 1)) (w : Fin (2 * r + k + 1) → ℂ), (p.val < r ∨ r + k < p.val) →
      inWb k r w → herm (Hpk k r) (Pi.single p 1) w = 0 := by
    intro p w hp hw
    simp only [herm, hmv, dotProduct, Pi.star_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < r ∨ r + k < i.val
    · rw [hw i hi]; simp
    · have h0 : Hpk k r i p = 0 := by
        simp only [Hpk, Matrix.of_apply]
        split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> first | omega | rfl | simp
      rw [h0, mul_zero]
  have hpw' : ∀ (p : Fin (2 * r + k + 1)) (w : Fin (2 * r + k + 1) → ℂ), (p.val < r ∨ r + k < p.val) →
      inWb k r w → herm (Hpk k r) w (Pi.single p 1) = 0 := by
    intro p w hp hw; rw [hsym, hpw p w hp hw, map_zero]
  have hEe : ∀ a : Fin r, ee k r a = Pi.single ⟨a.val, by have := a.isLt; omega⟩ 1 := fun a => rfl
  have hEs : ∀ a : Fin r, es k r a = Pi.single ⟨2 * r + k - a.val, by have := a.isLt; omega⟩ 1 :=
    fun a => rfl
  have hee : ∀ a b : Fin r, herm (Hpk k r) (ee k r a) (ee k r b) = 0 := by
    intro a b; rw [hEe, hEe, hsing]; have := a.isLt; have := b.isLt
    simp only [Hpk, Matrix.of_apply]
    split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> first | omega | rfl | simp
  have hss : ∀ a b : Fin r, herm (Hpk k r) (es k r a) (es k r b) = 0 := by
    intro a b; rw [hEs, hEs, hsing]; have := a.isLt; have := b.isLt
    simp only [Hpk, Matrix.of_apply]
    split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> first | omega | rfl | simp
  have hes : ∀ a b : Fin r, herm (Hpk k r) (ee k r a) (es k r b) = if a = b then 1 else 0 := by
    intro a b; rw [hEe, hEs, hsing]; have := a.isLt; have := b.isLt
    simp only [Hpk, Matrix.of_apply]
    split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> first | omega | rfl | simp
  have hse : ∀ a b : Fin r, herm (Hpk k r) (es k r a) (ee k r b) = if a = b then 1 else 0 := by
    intro a b; rw [hEs, hEe, hsing]; have := a.isLt; have := b.isLt
    simp only [Hpk, Matrix.of_apply]
    split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> first | omega | rfl | simp
  have hez : ∀ (a : Fin r) (w : Fin (2 * r + k + 1) → ℂ), inWb k r w →
      herm (Hpk k r) (ee k r a) w = 0 ∧ herm (Hpk k r) w (ee k r a) = 0 ∧
        herm (Hpk k r) (es k r a) w = 0 ∧ herm (Hpk k r) w (es k r a) = 0 := by
    intro a w hw
    have ha := a.isLt
    have hb : r + k < 2 * r + k - a.val := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEe]; exact hpw _ w (Or.inl ha) hw
    · rw [hEe]; exact hpw' _ w (Or.inl ha) hw
    · rw [hEs]; exact hpw _ w (Or.inr hb) hw
    · rw [hEs]; exact hpw' _ w (Or.inr hb) hw
  have hz1 : ∀ a, herm (Hpk k r) (ee k r a) z' = 0 := fun a => (hez a z' hz').1
  have hz2 : ∀ a, herm (Hpk k r) z' (ee k r a) = 0 := fun a => (hez a z' hz').2.1
  have hz3 : ∀ a, herm (Hpk k r) (es k r a) z' = 0 := fun a => (hez a z' hz').2.2.1
  have hz4 : ∀ a, herm (Hpk k r) z' (es k r a) = 0 := fun a => (hez a z' hz').2.2.2
  have hn1 : ∀ a, herm (Hpk k r) (ee k r a) ν' = 0 := fun a => (hez a ν' hν).1
  have hn2 : ∀ a, herm (Hpk k r) ν' (ee k r a) = 0 := fun a => (hez a ν' hν).2.1
  have hn3 : ∀ a, herm (Hpk k r) (es k r a) ν' = 0 := fun a => (hez a ν' hν).2.2.1
  have hn4 : ∀ a, herm (Hpk k r) ν' (es k r a) = 0 := fun a => (hez a ν' hν).2.2.2
  have hzν : herm (Hpk k r) z' ν' = 0 := by rw [hsym, hνz, map_zero]
  obtain ⟨tz, htz⟩ : ∃ t : ℝ, herm (Hpk k r) z' z' = t :=
    ⟨(herm (Hpk k r) z' z').re, (Complex.conj_eq_iff_re.mp (hsym z' z').symm).symm⟩
  simp only [cvec, a1, a2, s1, s2, m1, m2, hee, hss, hes, hse, hz1, hz2, hz3, hz4, hn1, hn2, hn3, hn4,
    hzν, hνz, hνν, htz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_one, mul_ite,
    ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hco, Tz, htz, Complex.ofReal_re, Complex.ofReal_neg]
  ring
end Formalism.FourierDecayAlt.P.PBI
