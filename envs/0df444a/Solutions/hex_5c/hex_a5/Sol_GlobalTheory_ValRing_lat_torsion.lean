-- Prove2me | solution 1 for GlobalTheory.ValRing.lat_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:21:01.361558+00:00
-- url     : https://prove2.me/submissions/5f23ea22-5265-4c50-bfe9-914477fb4f68

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
variable {K : Type} [Field K] (O : ValuationSubring K) {Γ : Type} [Group Γ] {n : ℕ}
namespace GlobalTheory.ValRing
theorem _root_.solution (ρ : Γ →* GL (Fin n) K) (S : Finset Γ) : Submodule.torsion O (lat O ρ S) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  obtain ⟨a, hax⟩ := (Submodule.mem_torsion_iff x).1 hx
  have ha : ((a : O) : K) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero a (Subtype.ext h)
  have h2 : ((a : O) : K) • (x : Fin n → K) = 0 := congrArg Subtype.val hax
  exact Subtype.ext ((smul_eq_zero.mp h2).resolve_left ha)
end GlobalTheory.ValRing
