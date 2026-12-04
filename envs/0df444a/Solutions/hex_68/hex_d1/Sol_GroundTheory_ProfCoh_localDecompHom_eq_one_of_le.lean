-- Prove2me | solution 1 for GroundTheory.ProfCoh.localDecompHom_eq_one_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:08.925962+00:00
-- url     : https://prove2.me/submissions/1a0c9636-a228-43e8-a024-5163d15dddeb

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
import Theorems.hex_12.hex_e8.Thm_GroundTheory_ProfCoh_coe_localDecompHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
namespace GroundTheory.ProfCoh
theorem _root_.solution {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)]
    [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal] (h : F.1 ≤ E.1)
    {σ : Gal(AlgebraicClosure (v.adicCompletion K.1)/v.adicCompletion K.1)}
    (hσ : localDecompHom ι E σ = 1) : localDecompHom ι F σ = 1 := by
  have hE : ∀ y : E.1, σ (ι y) = ι y := fun y ↦ by
    have := ι_localDecompHom_apply ι E σ y
    rw [hσ] at this
    exact this.symm
  apply Subtype.ext
  rw [coe_localDecompHom, OneMemClass.coe_one]
  refine (decompHom_eq_iff (embedLevel ι F) σ 1).2 fun x ↦ ?_
  rw [embedLevel_apply, embedLevel_apply, AlgEquiv.one_apply]
  exact (hE ⟨x, h x.2⟩).symm
end GroundTheory.ProfCoh
