-- Prove2me | solution 1 for GlobalTheory.Mem.BaseExt.extend_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:54:34.065395+00:00
-- url     : https://prove2.me/submissions/37161866-ccc9-45d6-ab0c-f4213b14c0fd

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_12.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisSubfieldConjStable
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.BaseExt
variable {K K' : Type} [Field K] [Field K'] (f : K →+* K')
namespace GlobalTheory.Mem.BaseExt
theorem _root_.solution (s : Set K) :
    extend f (Submodule.span (𝓞 K) s) = Submodule.span (𝓞 K') (f '' s) := span_image_span f s
end GlobalTheory.Mem.BaseExt
