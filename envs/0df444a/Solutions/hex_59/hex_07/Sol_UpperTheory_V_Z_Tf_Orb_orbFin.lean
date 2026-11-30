-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.Orb.orbFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:30:44.73887+00:00
-- url     : https://prove2.me/submissions/cc856038-fc5b-4216-bf81-bd85ea341420

import Definitions.hex_4b.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubini
import Definitions.hex_ec.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_OrbFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology PositivityTheory.Rg.Tf.Loc UpperTheory.V.Z.Tf.Orb
namespace UpperTheory.V.Z.Tf.Orb
theorem _root_.solution :
    UpperTheory.V.Z.Tf.Orb.TwOrbFin → UpperTheory.V.Z.Tf.Orb.Untwist → UpperTheory.V.Z.Tf.Orb.OrbFin := by
  intro hT hU k _ _ _ _ _ n _ _ μk hμk f hf hc γ hγ μ hμ
  haveI : ValuativeExtension k k := ⟨fun _ _ => Iff.rfl⟩
  obtain ⟨h0, h1, h2, h3⟩ := hU k n μk γ
  obtain ⟨μ', a, b, c⟩ := h3 μ hμ
  obtain ⟨⟨ρ, hρ⟩, t2, t3⟩ := hT k k 1 h0 n μk hμk f hf hc γ (h2 hγ) μ' a
  simp only [twConj, h1] at t2 t3
  exact ⟨⟨ρ, (b ρ).1 hρ⟩, fun ρ h => t2 ρ ((b ρ).2 h), fun p q => c f ▸ t3 p q⟩
end UpperTheory.V.Z.Tf.Orb
