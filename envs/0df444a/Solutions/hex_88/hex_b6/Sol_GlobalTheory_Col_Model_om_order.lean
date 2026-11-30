-- Prove2me | solution 1 for GlobalTheory.Col.Model.om_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:41:31.139125+00:00
-- url     : https://prove2.me/submissions/8713a101-b95c-4f35-8cd4-cf6664dd17ed

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
namespace GlobalTheory.Col.Model
theorem _root_.solution (hu : (p : R) ∈ nonunits R) :
    ((om p : PowerSeries R).map (Ideal.Quotient.mk (Ideal.span {(p : R)}))).order.toNat = p := by
  haveI : CharP (R ⧸ Ideal.span {(p : R)}) p := CharP.quotient R p hu
  haveI : Nontrivial (R ⧸ Ideal.span {(p : R)}) := CharP.nontrivial_of_char_ne_one (R := R ⧸ Ideal.span {(p : R)}) hp.out.ne_one
  haveI : CharP (PowerSeries (R ⧸ Ideal.span {(p : R)})) p :=
    charP_of_injective_ringHom (f := PowerSeries.C) PowerSeries.C_injective p
  have : (om p : PowerSeries R).map (Ideal.Quotient.mk (Ideal.span {(p : R)})) = X ^ p := by
    simp only [om, map_sub, map_pow, map_add, map_one, PowerSeries.map_X]
    rw [add_pow_char]; simp
  rw [this, order_X_pow]; simp
end GlobalTheory.Col.Model
