-- Prove2me | solution 1 for GlobalTheory.ThKCtFin.LeftInvLevi.incV_planeMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:41.084015+00:00
-- url     : https://prove2.me/submissions/d282407f-5764-41f6-9a86-ad73133da3d2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_bc.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralStatement
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_dc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAutomorphicFunctionTwist
import Theorems.hex_fc.hex_af.Thm_GlobalTheory_ThKCtFin_LeftInvLevi_planeMap_apply
import Theorems.hex_d6.hex_9d.Thm_GlobalTheory_ThKCtFin_LeftInvLevi_incV_add
import Theorems.hex_a0.hex_bd.Thm_GlobalTheory_ThKCtFin_LeftInvLevi_incV_smul
import Theorems.hex_b3.hex_87.Thm_GlobalTheory_ThKCtFin_LeftInvLevi_incV_mulVec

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
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
noncomputable section
open GlobalTheory GlobalTheory.ThKCtFin GlobalTheory.ThKCtFin.LeftInvLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKCtFin.LeftInvLevi
theorem _root_.solution {n n₁ : ℕ} (H : Plane E n n₁) (s t : E) (u : Fin n₁ → E) :
    incV F (planeMap H (s, t, u)) = inclR (F := F) (AF F) s • incV F H.x + incM F H.ι *ᵥ incV F u +
      inclR (F := F) (AF F) t • incV F H.y := by
  rw [planeMap_apply, incV_add, incV_add, incV_smul, incV_smul, incV_mulVec]
end GlobalTheory.ThKCtFin.LeftInvLevi
