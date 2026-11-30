-- Prove2me | solution 1 for GlobalTheory.PsCo.DMComm.dM_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:31:43.978671+00:00
-- url     : https://prove2.me/submissions/0abaa184-4562-4c4f-bc4f-b588a1bec478

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_20.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarMSingle
import Theorems.hex_ca.hex_05.Thm_GlobalTheory_PsCo_DMComm_barM_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.DMComm
variable {n : ℕ}
namespace GlobalTheory.PsCo.DMComm
theorem _root_.solution (ε : Fin n → Bool) (x : Mode ε) (i j : Fin n) :
    dM ε x (X (Sum.inr (i, j))) = (if j = x.1.2 then X (Sum.inr (i, x.1.1)) else 0)
      - (if i = x.1.1 then X (Sum.inr (x.1.2, j)) else 0) := by
  simp only [dM, dZ, mkDerivation_X, Sum.elim_inr, Finset.sum_sub_distrib, barM_single]
  congr 1
  · by_cases h : j = x.1.2
    · subst h
      simp [Matrix.single_apply, apply_ite]
    · simp [Matrix.single_apply, h, Ne.symm h]
  · by_cases h : i = x.1.1
    · subst h
      simp [Matrix.single_apply, apply_ite]
    · simp [Matrix.single_apply, h, Ne.symm h]
end GlobalTheory.PsCo.DMComm
