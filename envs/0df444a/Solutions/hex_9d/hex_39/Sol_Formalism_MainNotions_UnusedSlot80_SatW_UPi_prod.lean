-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SatW.UPi.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:20:53.084197+00:00
-- url     : https://prove2.me/submissions/75946a0b-d514-4d0c-9e9f-b32234018a24

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_dc.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] {n : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.SatW
namespace UPi
theorem _root_.solution {p : ℕ} {ι : Type} (s : Finset ι) (g : ι → LetA O n) (hg : ∀ i ∈ s, UPi p (g i)) :
    UPi p (∏ i ∈ s, g i) := by
  exact Finset.prod_induction g (UPi p) (fun a b ha hb => ha.mul hb) (UPi.one p) hg
end UPi
end Formalism.MainNotions.UnusedSlot80.SatW
