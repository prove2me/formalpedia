-- Prove2me | solution 3 for GroundTheory.ProfCoh.unitsInvariantOpen_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:53:29.403802+00:00
-- url     : https://prove2.me/submissions/e45f4638-cc2a-4c02-aec7-e11ccdf20e04

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
omit [IsSepClosure K Ksep]
theorem solution (W : Subgroup Gal(Ksep/K)) (a : (fixedField W)ˣ) (m : ℕ) :
    unitsInvariantOpen W (a ^ m) = m • unitsInvariantOpen W a := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold unitsInvariantOpen; first | rfl | omega | ring | norm_num | simp_all | grind)
