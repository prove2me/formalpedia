-- Prove2me | solution 1 for GlobalTheory.ThK.PlaneCo.incM_mulVec_incV_x_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:52:31.66463+00:00
-- url     : https://prove2.me/submissions/0959c2b1-911c-4493-939c-1270c8b59f32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRingEmbeddingRows
import Theorems.hex_b4.hex_7a.Thm_GlobalTheory_ThK_PlaneCo_planeCoef_mulVec_x_ne
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.PlaneCo
theorem _root_.solution {n n₁ : ℕ} (H : Plane E n n₁) {k : Fin n₁ ⊕ Fin 2} (hk : k ≠ .inr 0) :
    (incM F (planeCoef H) *ᵥ incV F H.x) k = 0 := by
  have h := planeCoef_mulVec_x_ne H hk
  have := RingHom.map_mulVec (inclR (F := F) (AF F)) (planeCoef H) H.x k
  rw [h, map_zero] at this
  rw [this]; rfl
end GlobalTheory.ThK.PlaneCo
