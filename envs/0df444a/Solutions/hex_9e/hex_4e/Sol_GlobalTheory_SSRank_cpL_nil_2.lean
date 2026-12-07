-- Prove2me | solution 2 for GlobalTheory.SSRank.cpL_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:44:35.678252+00:00
-- url     : https://prove2.me/submissions/6bb1a749-8a6b-43ec-9f39-185bea31baf3

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]
theorem solution (g : Γ) : cpL ([] : List (Σ m : ℕ, Γ →* GL (Fin m) K)) g = 1 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
