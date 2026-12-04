-- Prove2me | solution 1 for GlobalTheory.DetSelfDual.star_mem_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:01.656548+00:00
-- url     : https://prove2.me/submissions/57d297be-64f7-46a6-b9ee-aa70187ed458

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetSelfDual
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.DetSelfDual
theorem _root_.solution {a : E} (ha : a ∈ (1 : Submodule (𝓞 E) E)) : star a ∈ (1 : Submodule (𝓞 E) E) := by
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 ha
  exact Submodule.mem_one.2 (star_range r)
end GlobalTheory.DetSelfDual
