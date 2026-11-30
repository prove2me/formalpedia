-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.Theta_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:12:52.845633+00:00
-- url     : https://prove2.me/submissions/3704e4cc-6d34-4b8c-b137-7678c1c98844

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_89.hex_8e.Thm_Formalism_MainNotions_LemmaBAlt_C_mem_sub
import Theorems.hex_1b.hex_51.Thm_Formalism_MainNotions_LemmaBAlt_X_mem_goodSub
import Theorems.hex_28.hex_f1.Thm_Formalism_MainNotions_LemmaBAlt_aeval_mem_sub
import Theorems.hex_85.hex_72.Thm_Formalism_MainNotions_LemmaBAlt_mem_intSub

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
variable (p f : ℕ) [Fact p.Prime] {k : ℕ}
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {ι : Type} (A : ι → Fin k → Fin k → O) (P : MvPolynomial (ι × Fin k) (KK O)) (hP : InA P) :
    InA (Theta O A P) := by
  rw [← mem_intSub]
  refine aeval_mem_sub (intSub O _) _ (fun v => ?_) P hP
  refine Subalgebra.sum_mem _ (fun c _ => Subalgebra.mul_mem _ ?_ (C_mem_sub _ _))
  exact X_mem_goodSub _ (by rfl)
end Formalism.MainNotions.LemmaBAlt
