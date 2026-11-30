-- Prove2me | solution 1 for Reformulated.AutPerF.Bst.monodromy_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:30:56.579265+00:00
-- url     : https://prove2.me/submissions/cfaa2cb6-524b-4e17-85c4-7eb319e9869b

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_4f.hex_5e.Thm_Reformulated_AutPerF_derivative_surjective
import Theorems.hex_53.hex_81.Thm_Reformulated_AutPerF_Bcris_isUnit_natCast_add_one
import Theorems.hex_c6.hex_03.Thm_Reformulated_AutPerF_Bst_monodromy_polynomialEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
open Reformulated.AutPerF.Bst
open Polynomial
variable [IsDomain R] [CharZero R] [ValuationRing R]
variable [IsAlgClosed (FractionRing R)]
variable (p R)
namespace Reformulated.AutPerF.Bst
theorem _root_.solution : Function.Surjective (monodromy p R) := by
  intro x
  obtain ⟨f, rfl⟩ := (polynomialEquiv (pflat p R)).surjective x
  obtain ⟨g, rfl⟩ := derivative_surjective Bcris.isUnit_natCast_add_one f
  exact ⟨polynomialEquiv _ (-g), by rw [monodromy_polynomialEquiv, map_neg, map_neg, neg_neg]⟩
end Reformulated.AutPerF.Bst
