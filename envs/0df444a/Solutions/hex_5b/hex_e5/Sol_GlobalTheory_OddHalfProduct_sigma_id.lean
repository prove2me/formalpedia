-- Prove2me | solution 1 for GlobalTheory.OddHalfProduct.sigma_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:38.521473+00:00
-- url     : https://prove2.me/submissions/4130a7b8-678d-46fc-9dd0-262b4a925a36

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProduct
import Theorems.hex_b0.hex_19.Thm_GlobalTheory_OddHalfProduct_sg_quasi
import Theorems.hex_fa.hex_13.Thm_GlobalTheory_OddHalfProduct_qf_ne
import Theorems.hex_84.hex_ea.Thm_GlobalTheory_OddHalfProduct_qf_shift
import Theorems.hex_e4.hex_14.Thm_GlobalTheory_OddHalfProduct_sg_ne
import Theorems.hex_d3.hex_0b.Thm_GlobalTheory_OddHalfProduct_sg_neg
import Theorems.hex_1f.hex_50.Thm_GlobalTheory_OddHalfProduct_iso_prod
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.OddHalfProduct
open Formalism.L2.Th1.F
namespace GlobalTheory.OddHalfProduct
theorem _root_.solution (L : PeriodPair) (n m : ℕ) (hnC : (n : ℂ) = 2 * m + 1) (S : Finset ℂ) (t : ℂ)
    (hn : (n : ℂ) ≠ 0) (hst : MulStable L n) (hS : IsKerReps L n S) (hev : Even S.card)
    (hcard : (S.card : ℂ) + 1 = (n : ℂ) ^ 2)
    (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    (∏ P ∈ S, sgStar L (t + P) ^ 2) * (sgStar L (n * z + t) * sgStar L (n * z - t))
      = sgStar L (z + t) * sgStar L (z - t)
        * ∏ P ∈ S, (sgStar L (z + t + P) * sgStar L (z - t - P)) := by
  have h2mt : (m : ℂ) * (2 * t) ∈ L.lattice := by rw [← nsmul_eq_mul]; exact nsmul_mem h2t m
  let Φ₁ : ℂ → ℂ := fun z => qf L (z - t) (2 * t) * ∏ P ∈ S, qf L (z - t - P) (2 * t)
  let Φ₂ : ℂ → ℂ := fun z => qf L (n * z + t) (m * (2 * t)) ^ 2 * qf L (n * z - t) (2 * t)
  let G : ℂ → ℂ := fun z => sgStar L (z + t) * sgStar L (z - t)
    * ∏ P ∈ S, (sgStar L (z + t + P) * sgStar L (z - t - P))
  let F : ℂ → ℂ := fun z => sgStar L (n * z + t) * sgStar L (n * z - t)
  let D : ℂ := ∏ P ∈ S, sgStar L (t + P) ^ 2
  let C : ℂ := ∏ P ∈ S, sgStar L P ^ 2
  have hG : ∀ z, sgStar L (z + t) ^ 2 * ∏ P ∈ S, (sgStar L (z + t + P) * sgStar L (z + t - P))
      = Φ₁ z * G z := by
    intro z
    have e1 : sgStar L (z + t) = qf L (z - t) (2 * t) * sgStar L (z - t) := by
      rw [← sg_quasi L h2t]; congr 1; ring
    have e2 : ∀ P, sgStar L (z + t + P) * sgStar L (z + t - P)
        = qf L (z - t - P) (2 * t) * (sgStar L (z + t + P) * sgStar L (z - t - P)) := by
      intro P; rw [show z + t - P = (z - t - P) + 2 * t by ring, sg_quasi L h2t]; ring
    rw [Finset.prod_congr rfl (fun P _ => e2 P), Finset.prod_mul_distrib]
    show _ = (qf L (z - t) (2 * t) * ∏ P ∈ S, qf L (z - t - P) (2 * t))
      * (sgStar L (z + t) * sgStar L (z - t) * ∏ P ∈ S, (sgStar L (z + t + P) * sgStar L (z - t - P)))
    linear_combination (sgStar L (z + t) * (∏ P ∈ S, qf L (z - t - P) (2 * t))
      * ∏ P ∈ S, (sgStar L (z + t + P) * sgStar L (z - t - P))) * e1
  have hF : ∀ z, sgStar L (n * (z + t)) ^ 2 = Φ₂ z * F z := by
    intro z
    have e1 : sgStar L (n * (z + t)) = qf L (n * z + t) (m * (2 * t)) * sgStar L (n * z + t) := by
      rw [← sg_quasi L h2mt]; congr 1; rw [hnC]; ring
    have e2 : sgStar L (n * z + t) = qf L (n * z - t) (2 * t) * sgStar L (n * z - t) := by
      rw [← sg_quasi L h2t]; congr 1; ring
    rw [e1]
    show _ = (qf L (n * z + t) (m * (2 * t)) ^ 2 * qf L (n * z - t) (2 * t))
      * (sgStar L (n * z + t) * sgStar L (n * z - t))
    linear_combination (qf L (n * z + t) (m * (2 * t)) ^ 2 * sgStar L (n * z + t)) * e2
  have hΦ : ∀ z, Φ₁ z * Φ₂ 0 = Φ₁ 0 * Φ₂ z := by
    intro z
    have a0 : qf L (z - t) (2 * t) = qf L (0 - t) (2 * t) * Complex.exp ((Real.pi : ℂ) * herm L z (2 * t)) := by
      rw [show z - t = (0 - t) + z by ring, qf_shift]
    have a1 : ∀ P, qf L (z - t - P) (2 * t)
        = qf L (0 - t - P) (2 * t) * Complex.exp ((Real.pi : ℂ) * herm L z (2 * t)) := by
      intro P; rw [show z - t - P = (0 - t - P) + z by ring, qf_shift]
    have b0 : qf L (n * z + t) (m * (2 * t))
        = qf L (n * 0 + t) (m * (2 * t)) * Complex.exp ((Real.pi : ℂ) * herm L (n * z) (m * (2 * t))) := by
      rw [show (n : ℂ) * z + t = (n * 0 + t) + n * z by ring, qf_shift]
    have b1 : qf L (n * z - t) (2 * t)
        = qf L (n * 0 - t) (2 * t) * Complex.exp ((Real.pi : ℂ) * herm L (n * z) (2 * t)) := by
      rw [show (n : ℂ) * z - t = (n * 0 - t) + n * z by ring, qf_shift]
    have hE : Complex.exp ((Real.pi : ℂ) * herm L z (2 * t)) ^ (S.card + 1)
        = Complex.exp ((Real.pi : ℂ) * herm L (n * z) (m * (2 * t))) ^ 2
          * Complex.exp ((Real.pi : ℂ) * herm L (n * z) (2 * t)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      rw [hcard, hnC]
      simp only [herm, map_mul, map_natCast, map_ofNat]
      ring
    show (qf L (z - t) (2 * t) * ∏ P ∈ S, qf L (z - t - P) (2 * t)) * Φ₂ 0
      = Φ₁ 0 * (qf L (n * z + t) (m * (2 * t)) ^ 2 * qf L (n * z - t) (2 * t))
    rw [a0, Finset.prod_congr rfl (fun P _ => a1 P), Finset.prod_mul_distrib, Finset.prod_const, b0, b1]
    show _ = (qf L (0 - t) (2 * t) * ∏ P ∈ S, qf L (0 - t - P) (2 * t))
      * ((qf L (n * 0 + t) (m * (2 * t)) * _) ^ 2 * (qf L (n * 0 - t) (2 * t) * _))
    rw [show ∀ a b c d e : ℂ, a * e * (b * e ^ S.card) * (c ^ 2 * d) = a * b * (c ^ 2 * d) * e ^ (S.card + 1)
      from fun a b c d e => by ring, hE]
    ring
  have star : ∀ z, (n : ℂ) ^ 2 * Φ₁ z * G z = C * Φ₂ z * F z := by
    intro z
    have h1 := iso_prod L n S hn hst hS hev (z + t)
    have h2 := hG z
    have h3 := hF z
    linear_combination (-1 : ℂ) * h1 - (n : ℂ) ^ 2 * h2 + C * h3
  have k1 : ∀ z, (n : ℂ) ^ 2 * Φ₁ 0 * G z = C * Φ₂ 0 * F z := by
    intro z
    have hne : Φ₂ z ≠ 0 := mul_ne_zero (pow_ne_zero 2 (qf_ne _ _ _)) (qf_ne _ _ _)
    apply mul_right_cancel₀ hne
    linear_combination Φ₂ 0 * star z - (n : ℂ) ^ 2 * G z * hΦ z
  have hF0 : F 0 = -sgStar L t ^ 2 := by
    show sgStar L (n * 0 + t) * sgStar L (n * 0 - t) = _
    rw [mul_zero, zero_add, zero_sub, sg_neg]; ring
  have hF0ne : F 0 ≠ 0 := by rw [hF0]; exact neg_ne_zero.mpr (pow_ne_zero 2 (sg_ne L ht))
  have hG0 : G 0 = D * F 0 := by
    have e : ∀ P, sgStar L (0 + t + P) * sgStar L (0 - t - P) = (-1) * sgStar L (t + P) ^ 2 := by
      intro P; rw [zero_add, show (0 : ℂ) - t - P = -(t + P) by ring, sg_neg]; ring
    rw [hF0]
    show sgStar L (0 + t) * sgStar L (0 - t) * ∏ P ∈ S, (sgStar L (0 + t + P) * sgStar L (0 - t - P)) = _
    rw [Finset.prod_congr rfl (fun P _ => e P), Finset.prod_mul_distrib, Finset.prod_const,
      hev.neg_one_pow, zero_add, zero_sub, sg_neg]
    ring
  have hC : C * Φ₂ 0 = (n : ℂ) ^ 2 * Φ₁ 0 * D := by
    apply mul_right_cancel₀ hF0ne
    have := k1 0
    rw [hG0] at this
    linear_combination -this
  have hne : (n : ℂ) ^ 2 * Φ₁ 0 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hn)
      (mul_ne_zero (qf_ne _ _ _) (Finset.prod_ne_zero_iff.mpr (fun P _ => qf_ne _ _ _)))
  show D * F z = G z
  apply mul_left_cancel₀ hne
  linear_combination -(k1 z) - F z * hC
end GlobalTheory.OddHalfProduct
