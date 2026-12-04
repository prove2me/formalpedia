-- Prove2me | solution 1 for GlobalTheory.Hk3.ResWitt.sigK_invol
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:04:32.887627+00:00
-- url     : https://prove2.me/submissions/c801d16e-6d3e-42ae-9037-46e0019088d2

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_0a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallDvdPow
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_b2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittFreeTuplesFin
import Definitions.hex_e1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianIntegralVectorsPairing
import Theorems.hex_cd.hex_be.Thm_GlobalTheory_Hk3_ResWitt_sigK_residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.ResWitt
open Formalism.UG GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution (σ : L →+* L) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) (hσσ : ∀ x, σ (σ x) = x) (a : Res L) :
    sigK σ hσv (sigK σ hσv a) = a := by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective a
  rw [sigK_residue, sigK_residue]; congr 1; exact Subtype.ext (hσσ _)
