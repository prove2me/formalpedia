-- Prove2me | solution 1 for GlobalTheory.Col.Model.phi_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:22.213516+00:00
-- url     : https://prove2.me/submissions/239e1c2c-e9fb-4624-aee9-74d896d767df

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
theorem _root_.solution (c : R) (g : PowerSeries R) : phi p hp.out.pos (C c + X * g) = C c + om p * phi p hp.out.pos g := by
  rw [map_add, map_mul, phi_X]
  congr 1
  exact (phi (R := R) p hp.out.pos).commutes c
end GlobalTheory.Col.Model
