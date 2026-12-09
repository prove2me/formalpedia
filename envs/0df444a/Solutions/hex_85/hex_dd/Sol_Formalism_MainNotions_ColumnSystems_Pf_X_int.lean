-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.X_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:42:00.166213+00:00
-- url     : https://prove2.me/submissions/57737e0b-b7f0-4529-b7b4-b12d0aa4d3ec

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_1b.hex_51.Thm_Formalism_MainNotions_LemmaBAlt_X_mem_goodSub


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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (v : σ) : (MvPolynomial.X v : MvPolynomial σ (KK O)) ∈ intSub O σ := X_mem_goodSub v rfl
end Formalism.MainNotions.ColumnSystems.Pf
