-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kW_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:03.851992+00:00
-- url     : https://prove2.me/submissions/d83c7654-4389-42f2-aef7-b254172d2c63

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Theorems.hex_75.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_Xpow
import Theorems.hex_8b.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_sub
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff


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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) (c : Fin (X.m + 1)) :
    kWkey O X j i c ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (dgKW X j i) := by
  rw [mem_Pol_iff]
  intro l
  unfold kWkey
  exact wh_sub (wh_Xpow (K := KK O) (wL X l) _ _ _) (wh_Xpow (K := KK O) (wL X l) _ _ _)
end Formalism.MainNotions.ColumnSystems.Pf
