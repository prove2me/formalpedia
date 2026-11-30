-- Prove2me | solution 1 for GroundTheory.Global.KummerIndex.unitsPowIn_kummerExtension_radicalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:21:32.773077+00:00
-- url     : https://prove2.me/submissions/866a970b-6362-456c-b7d7-b141591ac197

import Mathlib
import Definitions.hex_f4.hex_f0.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_HasEnoughRootsOfUnityOfRingHom
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_ec.hex_32.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNorms
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
import Theorems.hex_49.hex_d8.Thm_GroundTheory_Global_KummerIndex_unitsPow_le_radicalGroup
import Theorems.hex_b4.hex_e0.Thm_GroundTheory_Global_unitsPowIn_kummerExtension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh Module
  Filter IntermediateField AdeleBaseChange
open GroundTheory.Global.KummerIndex
variable (K : Type*) [Field K] (p : ℕ)
variable {K p}
variable [Fact p.Prime] [HasEnoughRootsOfUnity K p] (Ω : Type*) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω]
namespace GroundTheory.Global.KummerIndex
theorem _root_.solution (y : Kˣ) :
    unitsPowIn K p (kummerExtension K p Ω (radicalGroup K p y)) = radicalGroup K p y :=
  unitsPowIn_kummerExtension K p Ω _ (unitsPow_le_radicalGroup y)
end GroundTheory.Global.KummerIndex
