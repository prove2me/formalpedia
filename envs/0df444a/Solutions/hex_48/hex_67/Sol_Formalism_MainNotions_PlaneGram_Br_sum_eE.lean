-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.sum_eE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:59.527045+00:00
-- url     : https://prove2.me/submissions/eab0455e-842f-4596-925e-f3e2e418194e

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_de.hex_37.Thm_Formalism_MainNotions_PlaneGram_Br_eE_apply
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_93.hex_7e.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_sum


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
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution (m : PlaneGramData.TL J Dt.nL r × Fin r →₀ ℕ) : ∑ x, eE Dt m x = m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact (Fintype.sum_equiv (Equiv.prodCongr (gO Dt) (Equiv.refl (Fin r))) (fun v => m v)
    (fun x => eE Dt m x) (fun v => (eE_apply Dt m v).symm)).symm
end Formalism.MainNotions.PlaneGram.Br
