-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.br_le_vBB_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:47:45.250075+00:00
-- url     : https://prove2.me/submissions/497e1477-fe91-49d0-a0be-b9dcc0889371

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Theorems.hex_5a.hex_d7.Thm_Formalism_MainNotions_PlaneGram_br_vR_mul
import Theorems.hex_42.hex_ab.Thm_Formalism_MainNotions_PlaneGram_br_le_vBB_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution {σ : Type} (c : K) (n : ℚ) (hc : v c = ((n : ℚ) : WithTop ℚ)) (t : ℝ)
    (F : MvPolynomial σ K) (h : ((t : ℝ) : WithTop ℝ) ≤ vBB v F) :
    (((t + n : ℝ)) : WithTop ℝ) ≤ vBB v (c • F) := by
  rw [br_le_vBB_iff] at h ⊢
  intro α
  rw [MvPolynomial.coeff_smul, smul_eq_mul, br_vR_mul]
  have hvc : vR v c = ((n : ℝ) : WithTop ℝ) := by
    unfold vR
    rw [hc]
    rfl
  rw [hvc]
  calc (((t + n : ℝ)) : WithTop ℝ) = ((n : ℝ) : WithTop ℝ) + ((t : ℝ) : WithTop ℝ) := by
        rw [add_comm]
        norm_cast
    _ ≤ ((n : ℝ) : WithTop ℝ) + (vR v (F.coeff α) + ((((v (fact α : K)).untopD 0 : ℚ) : ℝ) / 2 : ℝ)) :=
        add_le_add le_rfl (h α)
    _ = _ := by rw [add_assoc]
end Formalism.MainNotions.PlaneGram
