-- Prove2me | solution 1 for Formalism.L2.G.exists_ringAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:03:16.550285+00:00
-- url     : https://prove2.me/submissions/b0973142-5da7-4bcb-9cab-3f61e06d78a2

import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_b2.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWEx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_1c.Thm_Formalism_L2_G_induces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G IsLocalRing IntermediateField NumberField IsDedekindDomain
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {LL : Type} [Field LL] [NumberField LL]
namespace Formalism.L2.G
theorem _root_.solution (w : HeightOneSpectrum (𝓞 LL)) (hw : (p : 𝓞 LL) ∈ w.asIdeal) :
    ∃ τ : LL →+* Om p n, ∀ x : LL,
      w.valuation LL x ≤ 1 ↔ embL τ x ∈ Set.range (algebraMap (Ot τ) (Lt τ)) := by
  obtain ⟨τ, hτ⟩ := exists_emb (p := p) (n := n) w hw
  refine ⟨τ, fun x => ?_⟩
  have := induces (τ := τ) x
  rwa [hτ] at this
end Formalism.L2.G
