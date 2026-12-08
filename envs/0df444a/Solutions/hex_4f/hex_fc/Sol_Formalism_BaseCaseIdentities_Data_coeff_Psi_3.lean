-- Prove2me | solution 3 for Formalism.BaseCaseIdentities.Data.coeff_Psi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:08:08.648354+00:00
-- url     : https://prove2.me/submissions/62311a63-5228-4a77-a36f-41b2c305f7a8

import Definitions.hex_87.hex_95.Def_Formalism_FrobeniusBaseCase_Statement
import Definitions.hex_ed.hex_99.Def_Formalism_FrobeniusBaseCase_FrobeniusBaseCaseProofs_HasUniqueFixedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open Formalism Formalism.BaseCaseIdentities
noncomputable section
open Classical
variable {k : Type*} [Field k] {Z : Type*} {C : Type*}
open Formalism.BaseCaseIdentities.Data
variable [Fintype Z] [Fintype C] (D : Data k Z C)
theorem solution (t : C → MvPowerSeries Z k) (b : C) (A : Z →₀ ℕ) :
    coeff A (D.Psi t b) = coeff A (D.zvec b) -
      ∑ c, ∑ j ∈ Finset.Icc 1 A.degree, D.al c j b * coeff A (t c ^ (D.l ^ j)) := by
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
  | (try unfold coeff; try unfold D.Psi; try unfold D.zvec; first | rfl | omega | ring | norm_num | simp_all | grind)
