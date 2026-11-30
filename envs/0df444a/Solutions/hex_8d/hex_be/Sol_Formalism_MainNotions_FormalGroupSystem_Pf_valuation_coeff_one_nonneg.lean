-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.valuation_coeff_one_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:38:32.883698+00:00
-- url     : https://prove2.me/submissions/d0a5f88e-8119-49fc-a939-3301770aa1a4

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_bd.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_JpSubstExpand
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Definitions.hex_6c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnGePProdRat
import Theorems.hex_97.hex_83.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_geC_one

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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {τ : Type} : geP Y (1 : MvPolynomial τ Y.Kc) 0 := by
  classical
  intro n
  rw [MvPolynomial.coeff_one]
  split_ifs
  · exact en_geC_one Y
  · exact geC_zero Y 0
end Formalism.MainNotions.FormalGroupSystem.Pf
