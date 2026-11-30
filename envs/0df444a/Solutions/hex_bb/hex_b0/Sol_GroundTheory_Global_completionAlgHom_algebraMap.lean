-- Prove2me | solution 1 for GroundTheory.Global.completionAlgHom_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:50:31.017155+00:00
-- url     : https://prove2.me/submissions/995bb383-f2ca-441c-99d2-a8f51ccfb0a6

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
  SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global
theorem _root_.solution (u : PlacesOver M v) (l : L) :
    completionAlgHom L M v u (algebraMap L ((belowPlace L M v u).1.adicCompletion L) l) =
      algebraMap M (u.1.adicCompletion M) (algebraMap L M l) := by
  change completionMap _ u.1 _ = _
  rw [completionMap_algebraMap, IsScalarTower.algebraMap_apply L M (u.1.adicCompletion M)]
end GroundTheory.Global
