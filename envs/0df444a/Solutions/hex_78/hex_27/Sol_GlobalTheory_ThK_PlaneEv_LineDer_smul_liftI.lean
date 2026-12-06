-- Prove2me | solution 1 for GlobalTheory.ThK.PlaneEv.LineDer.smul_liftI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:32:18.330739+00:00
-- url     : https://prove2.me/submissions/ace3e2f4-5ca1-4cdc-aac0-a6fc01c4c238

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDerivativeExistence
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.LineDer
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThK.PlaneEv.LineDer
theorem _root_.solution {κ : Type} (t : AF F) (ht : evI F t = 0) (x : κ → mixedEmbedding.mixedSpace F) : t • liftI x = 0 := by
  have h1 : t.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (by rw [map_zero]; exact ht)
  funext i
  show t * liftI x i = 0
  refine Prod.ext ?_ ?_
  · show t.1 * _ = 0
    rw [h1, zero_mul]
  · show t.2 * 0 = 0
    exact mul_zero _
end GlobalTheory.ThK.PlaneEv.LineDer
