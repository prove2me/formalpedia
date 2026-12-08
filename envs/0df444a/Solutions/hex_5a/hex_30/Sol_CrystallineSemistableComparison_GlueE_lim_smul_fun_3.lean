-- Prove2me | solution 3 for CrystallineSemistableComparison.GlueE.lim_smul_fun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:24.988297+00:00
-- url     : https://prove2.me/submissions/b4707baf-d033-4014-8993-c3bb68624c2e

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueE
theorem solution {R : Type} [CommRing R] (S : Sys.{w} R) (c : R) (x : S.lim) : (c • x).1 = fun n => c • x.1 n := by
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
