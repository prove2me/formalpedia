-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.identity_lift_mem_Pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:48:03.025005+00:00
-- url     : https://prove2.me/submissions/f9b7de4a-2b2c-4b86-9fbc-c1dab1401a79

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
import Theorems.hex_2a.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_weighted_homog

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
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (w : O) {d : X.TT × Bool → ℕ} {P : RHH O X}
    (h : P ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) d) :
    lift1 X O w P ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) d :=
  mem_Pol_iff.2 fun l => identity_lift_weighted_homog w (mem_Pol_iff.1 h l)
end Formalism.MainNotions.ColumnSystems.Pf
