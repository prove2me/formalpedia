-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:54:31.04514+00:00
-- url     : https://prove2.me/submissions/d7f64644-adb5-4610-87fe-29b9e1b39c3f

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_86.hex_42.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_toLL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
variable {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
variable (LL : Type*) [Field LL] [Algebra O LL] [IsFractionRing O LL]
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (d : ℕ) (y : Fin d → LL) : ∃ (a : O) (z : Fin d → O), a ≠ 0 ∧ toLL (O := O) LL d z = a • y := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O) (Finset.univ) y
  choose z hz using fun j => hb j (Finset.mem_univ j)
  refine ⟨b, z, nonZeroDivisors.ne_zero b.2, funext fun j => ?_⟩
  rw [toLL_apply, hz j]
  rfl
end Formalism.MainNotions.UnusedSlot80.UnivF
