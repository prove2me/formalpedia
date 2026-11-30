-- Prove2me | solution 1 for GroundTheory.Global.algebraMap_symbolAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:27:26.826003+00:00
-- url     : https://prove2.me/submissions/6a45ee0b-52e9-45b0-9053-9fcb6f6486be

import Mathlib
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol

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
open IsDedekindDomain NumberField SemiLocal
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
variable [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.Global
theorem _root_.solution (w : PlacesOver L v) (x : (v.adicCompletion K)ˣ) (l : L) :
    algebraMap L (w.1.adicCompletion L) (symbolAt L v w x l) =
      normResidueSymbol (v.adicCompletion K) (w.1.adicCompletion L) x
        (algebraMap L (w.1.adicCompletion L) l) := by
  have h : decompositionToLocal v w.1 ((decompositionMulEquiv v w.1).symm
      (normResidueSymbol (v.adicCompletion K) (w.1.adicCompletion L) x)) =
        normResidueSymbol (v.adicCompletion K) (w.1.adicCompletion L) x :=
    (decompositionMulEquiv v w.1).apply_symm_apply _
  conv_rhs => rw [← h]
  rw [decompositionToLocal_algebraMap]
  rfl
end GroundTheory.Global
