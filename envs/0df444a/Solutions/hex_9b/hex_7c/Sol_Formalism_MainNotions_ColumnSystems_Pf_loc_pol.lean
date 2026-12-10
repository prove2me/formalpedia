-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.loc_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:18:59.336581+00:00
-- url     : https://prove2.me/submissions/bfd1043c-75e2-4e1b-99b7-edd80f3941bb

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Theorems.hex_8b.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_sub
import Theorems.hex_62.hex_1a.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_prodStart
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
theorem _root_.solution (c : Fin (X.m + 1)) : locC O X c ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (dgLoc X) := by
  rw [mem_Pol_iff]
  intro l
  unfold locC
  exact wh_sub (wh_prodStart (O := O) (wL X l) 0) (wh_prodStart (O := O) (wL X l) c)
end Formalism.MainNotions.ColumnSystems.Pf
