-- Prove2me | solution 2 for GlobalTheory.LeviCut.lp_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:48:13.562839+00:00
-- url     : https://prove2.me/submissions/eebbdcee-0c19-473c-8e5d-ec21e2ad4e35

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_LeviCut_lpBeta_apply
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_LeviCut_lpT_spec
import Theorems.hex_83.hex_2a.Thm_GlobalTheory_LeviCut_lp_ext
import Theorems.hex_d3.hex_93.Thm_GlobalTheory_LeviCut_eV_val
import Theorems.hex_f3.hex_38.Thm_GlobalTheory_LeviCut_lp_comm_fin
import Theorems.hex_a3.hex_ab.Thm_Formalism_CohomologicalDescent_LR_fock_der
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
theorem _root_.solution (hDer : ResDer) (p q : ℕ) (ν : Fin (p + q) → ℕ) (c d : ℕ) (hc : c < p + q) (hd : d < p + q)
    (hcd : c < p ↔ d < p) : eV (p + q) ν c d * lpT p q ν = lpT p q ν * eV (p + q) ν c d := by
  refine LinearMap.ext fun y => lp_ext fun x => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, eV_val ν hc hd, ← Formalism.CohomologicalDescent.LR.fock_der,
    ← eV_val ν hd hc x, lpT_spec, lpT_spec, lpBeta_apply, lpBeta_apply, eV_val ν hd hc x, eV_val ν hc hd y]
  congr 1
  exact lp_comm_fin hDer p q ⟨c, hc⟩ ⟨d, hd⟩ hcd _ _
end GlobalTheory.LeviCut
