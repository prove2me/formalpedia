-- Prove2me | solution 1 for GlobalTheory.ThKUTrUnit.mat_ext_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:12:28.995886+00:00
-- url     : https://prove2.me/submissions/8a26e51f-7ffe-480c-a547-b04280a1dac4

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_a4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitary
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKUTrUnit
open Matrix
namespace GlobalTheory.ThKUTrUnit
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {R : Type} [CommRing R]
    (Φ : AE F E ≃+* (InfinitePlace F → ℂ) × R) {n : ℕ} (M N : Matrix (Fin n) (Fin n) (AE F E))
    (hre : ∀ w, M.map (fun z => (Φ z).1 w) = N.map (fun z => (Φ z).1 w))
    (hfi : M.map (fun z => (Φ z).2) = N.map (fun z => (Φ z).2)) : M = N := by
  ext i j
  apply Φ.injective
  refine Prod.ext ?_ ?_
  · funext w
    exact congrFun (congrFun (hre w) i) j
  · exact congrFun (congrFun hfi i) j
end GlobalTheory.ThKUTrUnit
