-- Prove2me | solution 1 for GroundTheory.Global.artinMap_finiteEmbedding_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:47:59.806488+00:00
-- url     : https://prove2.me/submissions/fadc4983-ed85-4e25-be60-b85254b517fd

import Mathlib
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Theorems.hex_e4.hex_81.Thm_GroundTheory_Global_restrictAb_artinMap_finiteEmbedding
import Theorems.hex_d1.hex_c0.Thm_GroundTheory_Global_algebraMap_localSymbol_apply
import Theorems.hex_d3.hex_60.Thm_GroundTheory_Global_normResidueSymbol_apply_eq_localArtinMap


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
open IsDedekindDomain NumberField IntermediateField IdeleGroup GroundTheory.LocalField SemiLocal
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (w : PlacesOver L v)
    {Ωv : Type*} [Field Ωv] [Algebra (v.adicCompletion K) Ωv] [IsSepClosure (v.adicCompletion K) Ωv]
    (ι : w.1.adicCompletion L →ₐ[v.adicCompletion K] Ωv) (a : (v.adicCompletion K)ˣ) (l : L) :
    ι (algebraMap L (w.1.adicCompletion L)
        (restrictAb L (le_maximalAbelianExtension L)
          (artinMap K Ω (IdeleClassGroup.mk K (finiteEmbedding v a))) l)) =
      ((localArtinMap (v.adicCompletion K) Ωv a
        ⟨ι (algebraMap L (w.1.adicCompletion L) l), apply_mem_maximalAbelianExtension ι _⟩ :
          maximalAbelianExtension (v.adicCompletion K) Ωv) : Ωv) := by
  rw [restrictAb_artinMap_finiteEmbedding, algebraMap_localSymbol_apply,
    normResidueSymbol_apply_eq_localArtinMap]
end GroundTheory.Global
