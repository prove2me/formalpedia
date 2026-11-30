-- Prove2me | solution 1 for GlobalTheory.Honda.EvenType.norm_coeff_subst_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:43.655731+00:00
-- url     : https://prove2.me/submissions/778c9a33-80e1-49d7-abd1-e2494dcedfce

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers
import Theorems.hex_73.hex_cc.Thm_GlobalTheory_Honda_EvenType_ord_pow_sub
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b6.hex_96.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_intMv_pow
import Theorems.hex_7f.hex_4d.Thm_Formalism_L2_Th1_C_Pts_hasSubst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda
open GlobalTheory.Honda.EvenType
open Formalism.L2.Th1.C
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type}
namespace GlobalTheory.Honda.EvenType
theorem _root_.solution {r : ℝ} (hr : 0 ≤ r) {A B : MvPowerSeries ι K}
    (hA : MvPowerSeries.constantCoeff A = 0) (hB : MvPowerSeries.constantCoeff B = 0)
    (hAB : (2 : ℕ∞) ≤ (A - B).order) (hI : IntMv (Formalism.G.unitBall K) A) (h : K⟦X⟧) (d : ι →₀ ℕ)
    (hlow : ∀ m < d.degree, ‖coeff m h‖ ≤ r) :
    ‖MvPowerSeries.coeff d (h.subst A) - coeff d.degree h * MvPowerSeries.coeff d (B ^ d.degree)‖ ≤ r := by
  have hAn : MvPowerSeries.coeff d (A ^ d.degree) = MvPowerSeries.coeff d (B ^ d.degree) := by
    rw [← sub_eq_zero, ← map_sub]
    refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ (ord_pow_sub hA hB hAB d.degree))
    exact_mod_cast Nat.lt_succ_self _
  rw [coeff_subst (Pts.hasSubst hA), finsum_eq_sum_of_support_subset (s := Finset.range (d.degree + 1)),
    Finset.sum_range_succ, hAn, smul_eq_mul, add_sub_cancel_right]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun m hm => ?_
    rw [smul_eq_mul, norm_mul]
    have h1 : ‖MvPowerSeries.coeff d (A ^ m)‖ ≤ 1 := IntegralMvPolynomialLemmas.intMv_pow hI m d
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hlow m (Finset.mem_range.1 hm))
  · intro m hm
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hm ?_
    have : MvPowerSeries.coeff d (A ^ m) = 0 :=
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast (by omega : d.degree < m))
        (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero m hA))
    simp [this]
end GlobalTheory.Honda.EvenType
