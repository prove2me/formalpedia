-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.toLL_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:47:12.856729+00:00
-- url     : https://prove2.me/submissions/eb542cee-c27b-4018-9ae9-5b91c5c151cf

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction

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
variable {LL}
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution {d : ℕ} {T : Set (Fin d → O)} {z : Fin d → O} (hz : z ∈ span O T) :
    toLL LL d z ∈ span LL (toLL LL d '' T) := by
  have h1 : toLL LL d z ∈ span O (toLL LL d '' T) := by
    rw [← Submodule.map_span]
    exact Submodule.mem_map_of_mem hz
  exact Submodule.span_le_restrictScalars O LL _ h1
end Formalism.MainNotions.UnusedSlot80.UnivF
