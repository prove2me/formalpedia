-- Prove2me | solution 1 for UpperTheory.V.Ws.rank_le_of_card_le_pow_card_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:46:34.669225+00:00
-- url     : https://prove2.me/submissions/6759b84d-5cc5-4f1a-851f-4310a62a6cfb

import Definitions.hex_56.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RbUVal
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_53.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_RankCard
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Two
open scoped Classical
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ (k W : Type) [Field k] [Finite k] [AddCommGroup W] [Module k W] (n : ℕ), CardLe W (Nat.card k ^ n) → Module.rank k W ≤ n := by
  intro k W _ _ _ _ n hW
  obtain ⟨hfin, hle⟩ := hW
  haveI := hfin
  haveI : Module.Finite k W := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := k)] at hle
  have hk : 1 < Nat.card k := Finite.one_lt_card
  have hr : Module.finrank k W ≤ n := (Nat.pow_le_pow_iff_right hk).1 hle
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hr
end UpperTheory.V.Ws
