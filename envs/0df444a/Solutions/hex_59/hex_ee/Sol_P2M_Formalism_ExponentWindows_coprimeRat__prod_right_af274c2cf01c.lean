-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_coprimeRat__prod_right_af274c2cf01c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:05:56.843014+00:00
-- url     : https://prove2.me/submissions/4c96bf8e-7fe6-488c-b9bb-baa01eae1271

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_77.hex_28.Thm_P2M_Formalism_ExponentWindows_coprimeRat__one_right_70ffcdb367df
import Theorems.hex_53.hex_71.Thm_P2M_Formalism_ExponentWindows_coprimeRat__mul_right_96476ee376b5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (P : PowerSeries O) (S : Finset ℕ) (Q : ℕ → PowerSeries O)
    (h : ∀ s ∈ S, CoprimeRat ϖ P (Q s)) : CoprimeRat ϖ P (∏ s ∈ S, Q s) := by
  classical
  revert h
  refine Finset.induction_on S ?_ ?_
  · intro _; simpa using coprimeRat₂_one_right ϖ P
  · intro a S ha ih h
    rw [Finset.prod_insert ha]
    exact coprimeRat₂_mul_right ϖ P _ _ (h a (Finset.mem_insert_self a S))
      (ih fun s hs => h s (Finset.mem_insert_of_mem hs))
end Formalism.ExponentWindows
