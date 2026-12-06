-- Prove2me | solution 1 for GlobalTheory.MixedLagrX.incM_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:52:03.610125+00:00
-- url     : https://prove2.me/submissions/03026073-8565-46d5-88c8-9b28b1eb1f18

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
import Definitions.hex_b8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlane
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExists
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDescendsAlongAdaptedPlane
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.MixedLagr GlobalTheory.MixedLagrGram
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.MixedLagrX
theorem _root_.solution {α β : Type} : Function.Injective (incM F : Matrix α β E → _) := by
  intro x y h
  ext i j
  exact Algebra.TensorProduct.includeRight_injective (AdeleRing.algebraMap_injective (𝓞 F) F) (congrFun (congrFun h i) j)
end GlobalTheory.MixedLagrX
