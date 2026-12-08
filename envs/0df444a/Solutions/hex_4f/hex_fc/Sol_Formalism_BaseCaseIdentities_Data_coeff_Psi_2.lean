-- Prove2me | solution 2 for Formalism.BaseCaseIdentities.Data.coeff_Psi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:52:27.2865+00:00
-- url     : https://prove2.me/submissions/8fc710f2-521b-45f4-bfce-d5ff243f4b8c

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
  first | rfl | exact Iff.rfl | (ext; rfl)
