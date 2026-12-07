-- Prove2me | solution 1 for GlobalTheory.ThK.DescB.PrimeSplit.lawFn_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:56.344528+00:00
-- url     : https://prove2.me/submissions/9eb86e55-efc3-49d2-a3c7-12e9232a4054

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAbsGtOne
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Theorems.hex_a7.hex_ac.Thm_GlobalTheory_ThK_DescB_PrimeSplit_norm_lawFn
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.PrimeSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.DescB.PrimeSplit
theorem _root_.solution (α β : Chr F E) {z z' : ℝ} (hz : z < z') {t : (AE F E)ˣ} (ht : 1 < (absE F E t : ℝ)) :
    lawFn α z t ≠ lawFn β z' t := fun e => by
  have h := congrArg norm e
  rw [norm_lawFn, norm_lawFn] at h
  exact (Real.rpow_lt_rpow_of_exponent_lt ht hz).ne h
end GlobalTheory.ThK.DescB.PrimeSplit
