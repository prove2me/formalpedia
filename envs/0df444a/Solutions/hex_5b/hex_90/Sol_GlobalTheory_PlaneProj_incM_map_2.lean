-- Prove2me | solution 2 for GlobalTheory.PlaneProj.incM_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:43:45.824805+00:00
-- url     : https://prove2.me/submissions/fc1e9f14-5f92-48ed-9e3d-4e32c2091829

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerLeviDecomposition
import Theorems.hex_70.hex_47.Thm_P2M_GlobalTheory_PlaneProj_cA_inclR__72d9915c1fc5
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
open GlobalTheory GlobalTheory.PlaneProj
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaneProj
theorem _root_.solution (σ : E →ₐ[F] E) {m n : Type} (M : Matrix m n E) :
    (incM F M).map ⇑((cA σ : AE F E →ₐ[AF F] AE F E) : AE F E →+* AE F E) = incM F (M.map σ) := by
  ext i j; exact cA_inclR' σ (M i j)
end GlobalTheory.PlaneProj
