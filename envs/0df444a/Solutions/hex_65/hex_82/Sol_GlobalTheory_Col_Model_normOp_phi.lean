-- Prove2me | solution 1 for GlobalTheory.Col.Model.normOp_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:41:26.853817+00:00
-- url     : https://prove2.me/submissions/2ddeebe2-1edf-4e21-a46b-5e0842a10c1b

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
variable [IsAdicComplete (Ideal.span {(p : R)}) R]
namespace GlobalTheory.Col.Model
theorem _root_.solution (hu : (p : R) ∈ nonunits R) (g : PowerSeries R) : normOp p (phi p hp.out.pos g) = g ^ p := by
  have := Algebra.norm_algebraMap_of_basis (basis p hu) g
  rw [Fintype.card_fin] at this
  exact this
end GlobalTheory.Col.Model
