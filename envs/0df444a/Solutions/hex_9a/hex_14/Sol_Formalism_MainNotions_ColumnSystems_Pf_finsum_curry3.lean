-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.finsum_curry3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:26:40.893233+00:00
-- url     : https://prove2.me/submissions/9eb94d59-468e-4298-8c67-55f021b6de60

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {α β γ : Type*} (F : α × β × γ → ℚ) (hfin : (support F).Finite) :
    ∑ᶠ z, F z = ∑ᶠ a, ∑ᶠ b, ∑ᶠ c, F (a, b, c) := by
  rw [finsum_curry F hfin]
  refine finsum_congr fun a => ?_
  exact finsum_curry (fun bc => F (a, bc)) (hfin.preimage (fun x _ y _ hxy => (Prod.mk.inj hxy).2))
end Formalism.MainNotions.ColumnSystems.Pf
