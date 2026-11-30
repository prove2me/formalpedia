-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Comp.mem_companion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:44:33.045702+00:00
-- url     : https://prove2.me/submissions/de7b0fef-c378-49fa-a2d1-d2c3325a1c88

import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E} {N : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Comp
theorem _root_.solution (L D : Submodule (𝓞 E) S.V) (a : 𝓞 E) (y : S.V) :
    y ∈ L ⊔ Ideal.span {a} • D ↔ ∃ x ∈ L, ∃ b ∈ D, y = x + (a : E) • b := by
  rw [Submodule.mem_sup, Submodule.ideal_span_singleton_smul]
  constructor
  · rintro ⟨x, hx, z, hz, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    exact ⟨x, hx, b, hb, by rw [← algebraMap_smul E a b]⟩
  · rintro ⟨x, hx, b, hb, rfl⟩
    exact ⟨x, hx, a • b, Submodule.smul_mem_pointwise_smul b a D hb, by rw [← algebraMap_smul E a b]⟩
end Formalism.L2.GlobalTheoryTheory.Comp
