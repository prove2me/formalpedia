-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.sUnits_sIdeles_placesAbove_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:37:08.484126+00:00
-- url     : https://prove2.me/submissions/fe20432c-efce-49b1-b049-d1e8aaef8b38

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Theorems.hex_4f.hex_7f.Thm_GroundTheory_Global_IdeleGroup_sUnits_sIdeles_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (S : Set (HeightOneSpectrum (𝓞 K)))
omit [NumberField K]
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution
    (h : (diagonal L).range ⊔ sIdeles (placesAbove L S) = ⊤) :
    Function.Injective (sUnitsToSIdeles (placesAbove L S)) ∧
      (sUnitsToSIdeles (placesAbove L S)).range =
        (sIdelesToIdeleClassGroup (placesAbove L S)).ker ∧
      Function.Surjective (sIdelesToIdeleClassGroup (placesAbove L S)) :=
  sUnits_sIdeles_exact _ h
end GroundTheory.Global.IdeleGroup
