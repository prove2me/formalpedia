-- Prove2me | solution 1 for GlobalTheory.TypePlacesExhaust.conjPl_mem_placesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:27.973548+00:00
-- url     : https://prove2.me/submissions/9bdf52f4-ddcd-46dc-a04d-1f7ab384e952

import Mathlib
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_5e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqPlGwOrIsConjPl
import Theorems.hex_32.hex_d2.Thm_GlobalTheory_TypePlacesExhaust_mem_conjPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TypePlacesExhaust
variable {R : Ranks} (H : Host R)
variable {H}
namespace GlobalTheory.TypePlacesExhaust
theorem _root_.solution {p : ℕ} {w : HeightOneSpectrum (𝓞 H.E)} (hw : w ∈ placesOver H.E p) :
    conjPl H w ∈ placesOver H.E p := by
  show ((p : ℕ) : 𝓞 H.E) ∈ (conjPl H w).asIdeal
  rw [mem_conjPl, map_natCast]
  exact hw
end GlobalTheory.TypePlacesExhaust
