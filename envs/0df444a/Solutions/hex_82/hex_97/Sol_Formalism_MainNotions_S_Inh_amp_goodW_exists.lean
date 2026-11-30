-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_goodW_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:51:39.644755+00:00
-- url     : https://prove2.me/submissions/e58c752d-e664-4bef-b794-101074a1cfa8

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_69.hex_c8.Thm_Formalism_MainNotions_S_Inh_amp_goodW_exists_of
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_S_Inh_amp_isHCParam_uS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (hθ : 0 < θ)
    (hT : 0 < Tr D w) (hT' : 0 < Tr D w') (H : amp_HRepD D) (hG : amp_HHaarG D.R.k D.R.rS)
    (hQ : ∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HQuot D.R.k D.R.rS z) :
    ∃ W : LocW D.R.k D.R.rS, GoodW D τ w w' θ W := by
  exact amp_goodW_exists_of D τ w w' θ hθ hT hT'
    (fun z hz hz0 => H.2.1 z _ hz hz0 (amp_isHCParam_uS D w τ))
    (fun z hz hz0 => H.2.1 z _ hz hz0 (amp_isHCParam_uS D w' τ)) H.2.2 hG hQ
end Formalism.MainNotions.S.Inh
