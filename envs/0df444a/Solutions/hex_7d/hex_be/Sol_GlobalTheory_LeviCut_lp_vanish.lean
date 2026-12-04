-- Prove2me | solution 1 for GlobalTheory.LeviCut.lp_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:28.183415+00:00
-- url     : https://prove2.me/submissions/487075ae-ef71-43c0-9afe-e4ece35fe61d

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_LeviCut_lpBeta_apply
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_LeviCut_lpT_spec
import Theorems.hex_d3.hex_93.Thm_GlobalTheory_LeviCut_eV_val
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
namespace GlobalTheory.LeviCut
theorem _root_.solution (hDer : ResDer) (p q : ℕ) (ν : Fin (p + q) → ℕ) (μ : ℕ → ℤ) (x : dualWeyl ℚ (p + q) (p + q) ν)
    (hx : IsWt (p + q) (eV (p + q) ν) μ x)
    (hlt : ∑ c ∈ Finset.range p, μ c < ∑ c ∈ Finset.range p, wtZ ν c) : lpT p q ν x = 0 := by
  have hres : resT ℚ p q (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) = 0 := by
    refine (hDer p q x).2.2 ν ((∑ c ∈ Finset.range p, μ c : ℤ) : ℚ) ?_ ?_ ?_
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (Submodule.mem_inf.mp x.2).1
    · push_cast
      rw [Finset.sum_smul, ← Fin.sum_univ_eq_sum_range (fun c => (μ c : ℚ) • (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ))]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc : (c : ℕ) < p + q := by omega
      have e := congrArg Subtype.val (hx c hc)
      rw [eV_val ν hc hc] at e
      rw [Submodule.coe_smul_of_tower] at e
      exact e
    · have e : ∑ c : Fin p, (ν (Fin.castAdd q c) : ℚ) = ((∑ c ∈ Finset.range p, wtZ ν c : ℤ) : ℚ) := by
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun c => (wtZ ν c : ℚ))]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc : (c : ℕ) < p + q := by omega
        rw [wtZ, dif_pos hc]
        rfl
      rw [e]
      exact_mod_cast hlt.ne
  apply lpF_eq_zero
  intro y
  rw [lpT_spec, lpBeta_apply, hres, map_zero, mul_zero]
end GlobalTheory.LeviCut
