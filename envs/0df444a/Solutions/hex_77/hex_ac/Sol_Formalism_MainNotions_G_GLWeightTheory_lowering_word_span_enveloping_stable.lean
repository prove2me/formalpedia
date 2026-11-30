-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.lowering_word_span_enveloping_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:56:25.725983+00:00
-- url     : https://prove2.me/submissions/8aaae8d5-0231-4432-9f39-8b11f1ec396a

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
import Theorems.hex_04.hex_a2.Thm_Formalism_MainNotions_G_GLWeightTheory_lowering_word_span_gl_stable
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) {mu : Fin n → ℤ} {v : V} (hv : IsHWV E mu v)
    {u : Module.End K V} (hu : u ∈ Umon E) : ∀ y ∈ loweringWordSpan E v, u y ∈ loweringWordSpan E v := by
  have hu' : u ∈ Submonoid.closure (Set.range fun ab : Fin n × Fin n => E ab.1 ab.2) := hu
  clear hu
  induction hu' using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    intro y hy
    exact lowering_word_span_gl_stable hE hv a b y hy
  | one => intro y hy; exact hy
  | mul x z _ _ ihx ihz => intro y hy; exact ihx _ (ihz y hy)
end Formalism.MainNotions.G.GLWeightTheory
