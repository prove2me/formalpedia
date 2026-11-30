-- Prove2me | solution 1 for GlobalTheory.OddHalfProduct.wp_odd_mul_sub_half_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:36.096144+00:00
-- url     : https://prove2.me/submissions/d07b3c15-f27e-4e80-9701-5b886cf70a7f

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProduct
import Theorems.hex_e4.hex_14.Thm_GlobalTheory_OddHalfProduct_sg_ne
import Theorems.hex_5b.hex_e5.Thm_GlobalTheory_OddHalfProduct_sigma_id
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_44.hex_70.Thm_Formalism_L2_Th1_F_isogenySigma
import Theorems.hex_8b.hex_3c.Thm_Formalism_L2_Th1_F_kerRepsCard
import Theorems.hex_8c.hex_2e.Thm_Formalism_L2_Th1_F_sgStarAdd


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
theorem _root_.solution : ∀ (L : PeriodPair) (n : ℕ) (S : Finset ℂ) (t : ℂ), Odd n →
    Formalism.L2.Th1.F.IsKerReps L (n : ℂ) S → t ∉ L.lattice → 2 * t ∈ L.lattice → ∀ z, (n : ℂ) * z ∉ L.lattice →
    (n : ℂ) ^ 2 * (L.weierstrassP (n * z) - L.weierstrassP t) * ∏ P ∈ S, (L.weierstrassP z - L.weierstrassP P)
      = (L.weierstrassP z - L.weierstrassP t) * ∏ P ∈ S, (L.weierstrassP z - L.weierstrassP (t + P)) := by
  intro L n S t hodd hS ht h2t z hnz
  obtain ⟨m, hm⟩ := hodd
  have hnC : (n : ℂ) = 2 * m + 1 := by rw [hm]; push_cast; ring
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hst : MulStable L n := fun ω hω => by rw [← nsmul_eq_mul]; exact nsmul_mem hω n
  have hcardR := kerRepsCard L n S hn hst hS
  have hcardN : S.card + 1 = n ^ 2 := by
    have : Complex.normSq (n : ℂ) = (n : ℝ) ^ 2 := by rw [Complex.normSq_apply]; simp; ring
    rw [this] at hcardR; exact_mod_cast hcardR
  have hcard : (S.card : ℂ) + 1 = (n : ℂ) ^ 2 := by exact_mod_cast hcardN
  have hS4 : S.card = 4 * (m * m + m) :=
    Nat.add_right_cancel (by rw [hcardN, hm]; ring : S.card + 1 = 4 * (m * m + m) + 1)
  have hev : Even S.card := ⟨2 * (m * m + m), by rw [hS4]; ring⟩
  have hzL : z ∉ L.lattice := fun h => hnz (by rw [← nsmul_eq_mul]; exact nsmul_mem h n)
  have htP : ∀ P ∈ S, t + P ∉ L.lattice := by
    intro P hP h
    have hnP := (hS.1 P hP).1
    have h2P : 2 * P ∈ L.lattice := by
      have := sub_mem (nsmul_mem h 2) h2t
      convert this using 1; rw [nsmul_eq_mul]; push_cast; ring
    have hPL : P ∈ L.lattice := by
      have := sub_mem hnP (nsmul_mem h2P m)
      convert this using 1; rw [nsmul_eq_mul, hnC]; ring
    exact (hS.1 P hP).2 hPL
  have hsig := sigma_id L n m hnC S t hn hst hS hev hcard ht h2t z
  have hD : ∏ P ∈ S, sgStar L (t + P) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun P hP => pow_ne_zero 2 (sg_ne L (htP P hP)))
  have hM : sgStar L z ^ (2 * (S.card + 1)) * sgStar L t ^ 2 * ∏ P ∈ S, sgStar L (t + P) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sg_ne L hzL)) (pow_ne_zero 2 (sg_ne L ht))) hD
  apply mul_right_cancel₀ hM
  have hI := isogenySigma L n S hn hst hS z hzL
  have hadd1 := sgStarAdd L (n * z) t hnz ht
  have hadd2 := sgStarAdd L z t hzL ht
  have hprod : ∏ P ∈ S, (sgStar L (z + t + P) * sgStar L (z - t - P))
      = (sgStar L z ^ 2) ^ S.card * (∏ P ∈ S, sgStar L (t + P) ^ 2)
        * ∏ P ∈ S, (L.weierstrassP z - L.weierstrassP (t + P)) := by
    have e : ∀ P ∈ S, sgStar L (z + t + P) * sgStar L (z - t - P)
        = (-1) * (sgStar L z ^ 2 * sgStar L (t + P) ^ 2 * (L.weierstrassP z - L.weierstrassP (t + P))) := by
      intro P hP
      rw [show z + t + P = z + (t + P) by ring, show z - t - P = z - (t + P) by ring,
        sgStarAdd L z (t + P) hzL (htP P hP)]
      ring
    rw [Finset.prod_congr rfl e]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, hev.neg_one_pow]
    ring
  linear_combination (-((L.weierstrassP (n * z) - L.weierstrassP t) * sgStar L t ^ 2
      * ∏ P ∈ S, sgStar L (t + P) ^ 2)) * hI
    + (∏ P ∈ S, sgStar L (t + P) ^ 2) * hadd1 - hsig
    - (∏ P ∈ S, (sgStar L (z + t + P) * sgStar L (z - t - P))) * hadd2
    + (sgStar L z ^ 2 * sgStar L t ^ 2 * (L.weierstrassP z - L.weierstrassP t)) * hprod
end GlobalTheory.OddHalfProduct
