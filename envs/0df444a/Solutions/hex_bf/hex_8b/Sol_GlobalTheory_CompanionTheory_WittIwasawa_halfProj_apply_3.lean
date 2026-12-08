-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.WittIwasawa.halfProj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:35:57.023492+00:00
-- url     : https://prove2.me/submissions/3ba9f162-e815-47f1-9efa-0204241577d9

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittIwasawa
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem solution (T : V →ₗ[ℂ] V) (s : ℂ) (x : V) :
    halfProj T s x = (1 / 2 : ℂ) • (x + s • T x) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
