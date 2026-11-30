-- Prove2me | solution 1 for GlobalTheory.Honda.EvenType.eig_even_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:44:27.48183+00:00
-- url     : https://prove2.me/submissions/00957843-517d-4f6b-9444-09ceae7b2622

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers
import Theorems.hex_a5.hex_b2.Thm_GlobalTheory_Honda_EvenType_subst_comb
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_e4.hex_39.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_mulBy
import Theorems.hex_8f.hex_2e.Thm_Formalism_L2_Th1_C_Pts_subst_l_linv
import Theorems.hex_ba.hex_46.Thm_GlobalTheory_T_hondaFrobeniusTwistLog_eigen_mod_prime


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
namespace GlobalTheory.Honda.EvenType
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (l : ℕ) (σ : K →+* K), Unr K l σ → ∀ (f e : K⟦X⟧), IntLog f e → ∀ w : K, CoefLe 1 (Formalism.L2.Th1.C.mulBy f e w) → σ (σ w) = w → ∀ (s : Finset ℕ) (c : ℕ → K), (∀ k ∈ s, ‖c k‖ ≤ 1) → CoefLe ‖(l : K)‖ ((C (l : K) * f - ∑ k ∈ s, C (c k) * frobOp σ l (2 * k + 2) f).subst (Formalism.L2.Th1.C.mulBy f e w) - C w * (C (l : K) * f - ∑ k ∈ s, C (c k) * frobOp σ l (2 * k + 2) f)) := by
  intro K _ _ _ l σ hU f e hf w hw hσw s c hc m
  have hp := hf.1
  have hσ2 : ∀ t, (σ ^ (2 * t + 2)) w = w := by
    intro t
    induction t with
    | zero => exact hσw
    | succ t ih =>
      rw [show 2 * (t + 1) + 2 = 2 * t + 2 + 1 + 1 by ring, pow_succ', pow_succ', RingHom.mul_def,
        RingHom.mul_def, RingHom.comp_apply, RingHom.comp_apply, ih, hσw]
  have hl : (f.subst (mulBy f e w) : K⟦X⟧) = C w * f :=
    Pts.subst_l_linv hp (show constantCoeff (C w * f) = 0 by rw [map_mul, hp.1, mul_zero])
  have hcomb : ((C (l : K) * f - ∑ k ∈ s, C (c k) * frobOp σ l (2 * k + 2) f).subst (mulBy f e w) : K⟦X⟧) =
      C (l : K) * f.subst (mulBy f e w) -
        ∑ k ∈ s, C (c k) * (frobOp σ l (2 * k + 2) f).subst (mulBy f e w) :=
    subst_comb (Pts.constantCoeff_mulBy hp w) _ _ _ _ _
  have : (C (l : K) * f - ∑ k ∈ s, C (c k) * frobOp σ l (2 * k + 2) f).subst (mulBy f e w) -
      C w * (C (l : K) * f - ∑ k ∈ s, C (c k) * frobOp σ l (2 * k + 2) f) =
      -∑ k ∈ s, C (c k) * ((frobOp σ l (2 * k + 2) f).subst (mulBy f e w) -
        C ((σ ^ (2 * k + 2)) w) * frobOp σ l (2 * k + 2) f) := by
    rw [hcomb, hl]
    simp only [hσ2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (C w)]
    ring
  rw [this, map_neg, norm_neg, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k hk => ?_
  rw [coeff_C_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc k hk)).trans
    (GlobalTheory.T.hondaFrobeniusTwistLog_eigen_mod_prime K l σ hU f e hf w hw _ (by omega) m)
end GlobalTheory.Honda.EvenType
