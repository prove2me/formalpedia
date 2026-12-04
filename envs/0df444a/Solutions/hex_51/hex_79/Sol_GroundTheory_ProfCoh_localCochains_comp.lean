-- Prove2me | solution 1 for GroundTheory.ProfCoh.localCochains_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:02.323602+00:00
-- url     : https://prove2.me/submissions/fb6c744a-5a3b-4ada-8c1b-9f9b47076252

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
import Theorems.hex_68.hex_80.Thm_GroundTheory_ProfCoh_decompRestrict_localDecompHom
import Theorems.hex_8d.hex_60.Thm_GroundTheory_ProfCoh_localUnitsMor_completionUnitsRep
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_c1.hex_aa.Thm_GroundTheory_ProfCoh_cochainsMapAlong_comp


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
variable {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    cochainsMapAlong (decompRestrict (w := placeOfEmbedding ι F) (w' := placeOfEmbedding ι E))
      continuous_of_discreteTopology completionUnitsRep ≫ localCochainsInfl ι E =
      localCochainsInfl ι F := by
  rw [← cochainsMapAlong_comp]
  ext m x : 3
  apply Subtype.ext
  funext g
  have hfun : (fun i ↦ decompRestrict (w := placeOfEmbedding ι F) (w' := placeOfEmbedding ι E)
      (localDecompHom ι E (g i))) = fun i ↦ localDecompHom ι F (g i) :=
    funext fun i ↦ decompRestrict_localDecompHom ι (g i)
  exact (localUnitsMor_completionUnitsRep ι _).trans
    (congrArg (fun τ ↦ (localUnitsMor ι F).hom
      (((cochainsComplexι (localLevelRep ι F)).f m).hom x τ)) hfun)
end GroundTheory.ProfCoh
