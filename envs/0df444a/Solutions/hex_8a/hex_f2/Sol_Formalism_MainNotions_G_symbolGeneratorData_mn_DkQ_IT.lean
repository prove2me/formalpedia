-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.mn_DkQ_IT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:50:36.430785+00:00
-- url     : https://prove2.me/submissions/a520d58e-8780-426d-9ecb-5a18417a4f45

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Theorems.hex_3f.hex_30.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_Ds_IT
import Theorems.hex_20.hex_37.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_DkQ_eq
import Theorems.hex_2c.hex_c4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_pow
import Theorems.hex_15.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution : bc_IT X.Fr X.DkQ := by
  rw [mn_DkQ_eq]
  exact bc_IT_prod _ _ fun s _ => bc_IT_pow (mn_Ds_IT X s) _
end Formalism.MainNotions.G.symbolGeneratorData
