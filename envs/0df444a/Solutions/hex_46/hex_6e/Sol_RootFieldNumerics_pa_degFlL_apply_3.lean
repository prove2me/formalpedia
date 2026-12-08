-- Prove2me | solution 3 for RootFieldNumerics.pa_degFlL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:10.883496+00:00
-- url     : https://prove2.me/submissions/0daff4d2-4dbb-4e74-9ef4-331b9a9c243d

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_b1.hex_72.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
theorem solution {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (F : RP Ψ N) :
    pa_degFlL Ψ N F = degFl F := by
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
  | (try unfold pa_degFlL; try unfold degFl; first | rfl | simp_all | ring | omega | grind | aesop)
