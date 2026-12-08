-- Prove2me | solution 2 for Formalism.HermitianLatticesTheory.unimodUnramUnique_mem_J
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:56:00.996576+00:00
-- url     : https://prove2.me/submissions/4bbf88e9-86e0-4ce1-9375-6f36657a2040

import Mathlib
import Definitions.hex_ae.hex_94.Def_Formalism_HermitianLattices_StatementJac
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
open Polynomial IsLocalRing Matrix
variable {R : Type} [CommRing R] [StarRing R] {R₀ : Subring R}
theorem solution [IsLocalRing R₀] (hR₀ : ∀ x, x ∈ R₀ ↔ star x = x) (r : R) :
    r ∈ unimodUnramUnique_J hR₀ ↔ ∀ c : R, ¬ IsUnit (c * r + star (c * r)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
