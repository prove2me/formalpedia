-- Prove2me | solution 1 for PositivityTheory.RL.Fock.iota_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:40:35.393553+00:00
-- url     : https://prove2.me/submissions/72691db3-53e8-454b-87fa-214f416a9e52

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_fb.hex_53.Thm_PositivityTheory_RL_Fock_iota_tprod
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open MvPolynomial
open scoped TensorProduct
variable (W N : Type) [Fintype W] [DecidableEq W]
variable {W N}
namespace PositivityTheory.RL.Fock
theorem _root_.solution (P : W → MvPolynomial N ℂ) (w : W) (p : MvPolynomial N ℂ) :
    iota W N (PiTensorProduct.tprod ℂ (Function.update P w p)) =
      rename (Prod.mk w) p * ∏ w' ∈ Finset.univ.erase w, rename (Prod.mk w') (P w') := by
  rw [iota_tprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun w' hw' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw')]
end PositivityTheory.RL.Fock
