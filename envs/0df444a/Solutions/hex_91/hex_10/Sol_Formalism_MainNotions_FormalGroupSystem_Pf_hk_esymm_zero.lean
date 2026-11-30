-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.hk_esymm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:51.142591+00:00
-- url     : https://prove2.me/submissions/66006a0b-3896-46c8-b9e4-b7c3f4576abd

import Definitions.hex_24.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CoupledSumOfEntries
import Definitions.hex_33.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkEsymmSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {K σ : Type} [Field K] [Fintype σ] (l : ℕ) (h : Fintype.card σ < l) :
    MvPolynomial.esymm σ K l = 0 := by
  rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.2 (by rwa [Finset.card_univ]), Finset.sum_empty]
end Formalism.MainNotions.FormalGroupSystem.Pf
