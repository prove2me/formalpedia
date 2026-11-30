-- Prove2me | solution 1 for GlobalTheory.Col.Model.lev_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:18.617508+00:00
-- url     : https://prove2.me/submissions/cbcb91eb-c4e9-41e0-9b43-2a454640678e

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
namespace GlobalTheory.Col.Model
theorem _root_.solution {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (hu : (p : R) ∈ nonunits R) (m : ℕ) :
    Nontrivial (lev R p (m + 1)) := by
  refine Ideal.Quotient.nontrivial_iff.2 ?_
  rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_constantCoeff]
  have : constantCoeff (cyc R p (m + 1)) = (p : R) := by
    unfold cyc
    rw [Polynomial.hom_eval₂]
    have : (constantCoeff : PowerSeries R →+* R).comp C = RingHom.id R := by ext; simp
    rw [this]
    simp [Polynomial.eval₂_id, Polynomial.eval_one_cyclotomic_prime_pow]
  rw [this]; exact hu
end GlobalTheory.Col.Model
