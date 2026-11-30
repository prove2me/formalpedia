-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.rowDiv_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:30:14.929857+00:00
-- url     : https://prove2.me/submissions/94875971-8dc5-448e-983e-07c5c1cea76b

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type*} [CommRing R]
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution {n : ℕ} (a b : Fin n) (k : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) R))
    (hS : ∀ f ∈ S, rowDiv R a b k f ∈ Submodule.span R S) :
    ∀ f ∈ Submodule.span R S, rowDiv R a b k f ∈ Submodule.span R S := by
  have : Submodule.span R S ≤ (Submodule.span R S).comap (rowDivL a b k) :=
    Submodule.span_le.mpr fun f hf => hS f hf
  exact fun f hf => this hf
end Formalism.L2.PairingIndexBounds.Ent
