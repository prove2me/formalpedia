-- Prove2me | solution 1 for GroundTheory.Global.KummerIndex.exists_pow_eq_kummerExtension_radicalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:34:02.988875+00:00
-- url     : https://prove2.me/submissions/3731f99b-3787-413f-b34f-4d741206ce2c

import Mathlib
import Definitions.hex_f4.hex_f0.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_HasEnoughRootsOfUnityOfRingHom
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_ec.hex_32.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNorms
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
import Theorems.hex_c1.hex_66.Thm_GroundTheory_Global_KummerIndex_mem_radicalGroup_self
import Theorems.hex_78.hex_0b.Thm_GroundTheory_Global_KummerIndex_unitsPowIn_kummerExtension_radicalGroup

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
    ∃ α : kummerExtension K p Ω (radicalGroup K p y), α ^ p = algebraMap K _ (y : K) := by
  have h := mem_radicalGroup_self (p := p) y
  rw [← unitsPowIn_kummerExtension_radicalGroup Ω y] at h
  exact mem_unitsPowIn.1 h
end GroundTheory.Global.KummerIndex
