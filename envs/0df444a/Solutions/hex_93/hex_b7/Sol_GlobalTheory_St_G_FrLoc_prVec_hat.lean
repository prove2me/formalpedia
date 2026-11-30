-- Prove2me | solution 1 for GlobalTheory.St.G.FrLoc.prVec_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:28:10.131464+00:00
-- url     : https://prove2.me/submissions/872b0acc-b359-411d-ae04-0dbbcf23b3c7

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_71.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameComponentLocalFrame
import Theorems.hex_ea.hex_bb.Thm_GlobalTheory_St_G_FrLoc_prVec_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FrLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.St.G.FrLoc
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (L : Submodule (𝓞 E) (Fin n → E))
    {x : Fin n → E ⊗[F] Ad F} (hx : x ∈ hat F L) : prVec v x ∈ loc v L := by
  have h := prVec_span v _ hx
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact ⟨l, hl, rfl⟩
end GlobalTheory.St.G.FrLoc
