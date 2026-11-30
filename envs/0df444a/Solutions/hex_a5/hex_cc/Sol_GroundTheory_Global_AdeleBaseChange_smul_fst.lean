-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.smul_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:02:40.977921+00:00
-- url     : https://prove2.me/submissions/73f596a7-cd54-4703-bb4d-f17e1f52aed9

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Theorems.hex_65.hex_fb.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_fst_eq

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
variable {K : Type*} [Field K] [NumberField K] [Algebra K M]
omit [NumberField K]
namespace GroundTheory.Global.AdeleBaseChange
theorem _root_.solution (σ : M ≃ₐ[K] M) (x : 𝔸[M]) (w' : InfinitePlace M) :
    (σ • x).1 w' = infiniteCompletionMap (σ : M ≃+* M) w' (x.1 (w'.comap ((σ : M ≃+* M) : M →+* M))) :=
  adeleRingEquiv_fst_eq _ x w'
end GroundTheory.Global.AdeleBaseChange
