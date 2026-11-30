-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.finrank_comap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:50:36.300291+00:00
-- url     : https://prove2.me/submissions/98dc2a4c-bbec-477b-9253-3452adfe8a9b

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
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Submodule Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution {LL X Y : Type} [Field LL] [AddCommGroup X] [Module LL X]
    [AddCommGroup Y] [Module LL Y] (Φ : X →ₗ[LL] Y) (hΦ : Function.Injective Φ)
    (Z : Submodule LL Y) (hZ : Z ≤ LinearMap.range Φ) :
    finrank LL ↥(Z.comap Φ) = finrank LL ↥Z := by
  have h1 : (Z.comap Φ).map Φ = Z := Submodule.map_comap_eq_of_le hZ
  calc finrank LL ↥(Z.comap Φ) = finrank LL ↥((Z.comap Φ).map Φ) :=
        (Submodule.equivMapOfInjective Φ hΦ _).finrank_eq
    _ = finrank LL ↥Z := by rw [h1]
end Formalism.MainNotions.UnusedSlot80.UnivF
