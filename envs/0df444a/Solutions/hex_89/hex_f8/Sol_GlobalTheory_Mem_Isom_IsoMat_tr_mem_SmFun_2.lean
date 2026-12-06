-- Prove2me | solution 2 for GlobalTheory.Mem.Isom.IsoMat.tr_mem_SmFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:42.14417+00:00
-- url     : https://prove2.me/submissions/5e28c866-de30-47f9-9496-031588770168

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Theorems.hex_fd.hex_93.Thm_GlobalTheory_Mem_Isom_IsoMat_adP_mem
import Theorems.hex_e9.hex_71.Thm_GlobalTheory_Mem_Isom_IsoMat_kap_oneP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
open GlobalTheory.Mem.Isom.IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}
namespace GlobalTheory.Mem.Isom.IsoMat
theorem _root_.solution (hθ : IsInfFam θ) {φ : GA D V → ℂ} (hφ : φ ∈ GlobalTheory.Mem.AutSpace.SmFun θ V) :
    I.tr φ ∈ GlobalTheory.Mem.AutSpace.SmFun θ V' := by
  intro k τs Xs hX g
  have := hφ k τs (fun i => I.symm.adP (τs i) (Xs i)) (fun i => I.symm.adP_mem (hX i)) (I.kap.symm g)
  convert this using 2 with t
  unfold tr
  rw [map_mul, map_list_prod, List.map_ofFn]
  congr 3
  exact congrArg List.ofFn (funext fun i => I.symm.kap_oneP hθ (hX i) (t i))
end GlobalTheory.Mem.Isom.IsoMat
