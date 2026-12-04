-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.pushRestrict_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:37:34.270694+00:00
-- url     : https://prove2.me/submissions/df436f32-5d70-474a-8a8f-29f6ebecdaf2

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {k : Type} [CommRing k] {X X' : Scheme.{0}} (s' : X' ⟶ Sp k)
    (f : X' ⟶ X) (V : X.Opens) (j : ℕ) (U : X.Opens)
    (hle : (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ U))
    (w : Γ((Scheme.Modules.pushforward f).obj (Omega s' j), U)) :
    (pushRestrict s' f V j).app U w = (Omega ((f ⁻¹ᵁ V).ι ≫ s') j).presheaf.map (homOfLE hle).op
      ((omegaPull (f := (f ⁻¹ᵁ V).ι) (s' := (f ⁻¹ᵁ V).ι ≫ s') rfl j).app (f ⁻¹ᵁ U) w) := by
  rfl
end GlobalTheory.HodgeCoh
