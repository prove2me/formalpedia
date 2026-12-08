-- Prove2me | solution 2 for GroundTheory.Global.IdeleGroup.placesAbove_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:15:18.297329+00:00
-- url     : https://prove2.me/submissions/672e3697-c84e-4a3e-b521-a03a53b913d6

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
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
omit [NumberField K] [NumberField L]
theorem solution {S T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    placesAbove L S ⊆ placesAbove L T := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold placesAbove; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
