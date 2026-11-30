-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.C_mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:06:36.029768+00:00
-- url     : https://prove2.me/submissions/22ac2404-8bfa-4e73-9dba-8acc1dadc639

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (Sg : Subalgebra O (MvPolynomial σ (KK O))) (c : O) :
    (C (algebraMap O (KK O) c) : MvPolynomial σ (KK O)) ∈ Sg := by
  have := Sg.algebraMap_mem c
  rwa [MvPolynomial.algebraMap_apply] at this
end Formalism.MainNotions.LemmaBAlt
