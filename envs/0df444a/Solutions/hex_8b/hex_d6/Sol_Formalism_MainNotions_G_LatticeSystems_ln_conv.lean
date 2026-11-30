-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ln_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:22.973338+00:00
-- url     : https://prove2.me/submissions/219fae37-bb3d-40a1-941b-899817562423

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.G0
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] (u : Rˣ) (ϖ a : R) (e : ℕ)
    (ha : a = ↑u * ϖ ^ e) (k : ℕ) (x : X) (P : Submodule R X) (h : a ^ k • x ∈ P) :
    ϖ ^ (e * k) • x ∈ P := by
  have : ϖ ^ (e * k) • x = (((u⁻¹ : Rˣ) : R) ^ k) • (a ^ k • x) := by
    rw [smul_smul, ha, mul_pow, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul, pow_mul]
  rw [this]
  exact P.smul_mem _ h
end Formalism.MainNotions.G.LatticeSystems
