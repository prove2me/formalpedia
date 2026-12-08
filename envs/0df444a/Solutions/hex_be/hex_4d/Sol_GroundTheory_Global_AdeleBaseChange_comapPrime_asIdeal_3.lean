-- Prove2me | solution 3 for GroundTheory.Global.AdeleBaseChange.comapPrime_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:09:37.468394+00:00
-- url     : https://prove2.me/submissions/67af1932-19e1-45e5-ac49-87ec0ed6f955

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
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
omit [NumberField M] [NumberField M']
theorem solution (τ : M ≃+* M') (w' : HeightOneSpectrum (𝓞 M')) :
    (comapPrime τ w').asIdeal = w'.asIdeal.comap (RingOfIntegers.mapRingHom (τ : M →+* M')) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
