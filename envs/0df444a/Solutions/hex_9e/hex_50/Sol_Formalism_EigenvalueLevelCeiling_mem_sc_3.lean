-- Prove2me | solution 3 for Formalism.EigenvalueLevelCeiling.mem_sc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:45.2778+00:00
-- url     : https://prove2.me/submissions/8b717965-acca-4f53-ba3c-b3a0aa3a2378

import Mathlib
import Definitions.hex_2b.hex_64.Def_Formalism_MirabolicMackeyTheory_StatementL
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_94.hex_fe.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxPsiGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism Formalism.EigenvalueLevelCeiling
open Formalism.DivisionValues
theorem solution {K : Type} [Field K] {Z : Type} [AddCommGroup Z] [Module K Z]
    [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z] (a : K) (A : Submodule (𝓞 K) Z) (x : Z) :
    x ∈ sc a A ↔ ∃ y ∈ A, a • y = x := by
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
