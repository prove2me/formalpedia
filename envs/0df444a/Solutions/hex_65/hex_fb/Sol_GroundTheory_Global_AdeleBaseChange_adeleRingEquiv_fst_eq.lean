-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_fst_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:53:40.748255+00:00
-- url     : https://prove2.me/submissions/e8519e2a-6cf5-4138-9e11-18b27aeac34a

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Theorems.hex_50.hex_5a.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_fst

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
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
open GroundTheory.Global.AdeleBaseChange
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
variable {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']
namespace GroundTheory.Global.AdeleBaseChange
theorem _root_.solution (τ : M ≃+* M') (x : 𝔸[M]) (w' : InfinitePlace M') :
    (adeleRingEquiv τ x).1 w' = infiniteCompletionMap τ w' (x.1 (w'.comap (τ : M →+* M'))) :=
  letI : Algebra M M' := (τ : M →+* M').toAlgebra
  adeleRingEquiv_fst τ (fun _ ↦ rfl) x w'
end GroundTheory.Global.AdeleBaseChange
