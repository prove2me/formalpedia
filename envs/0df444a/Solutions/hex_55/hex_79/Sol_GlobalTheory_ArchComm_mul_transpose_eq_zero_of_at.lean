-- Prove2me | solution 1 for GlobalTheory.ArchComm.mul_transpose_eq_zero_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:38.780825+00:00
-- url     : https://prove2.me/submissions/34a7e77f-69f8-4e53-b5c9-c108a69de356

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPreservingOperatorLocalStructureStatement
import Definitions.hex_cb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoTypeStableArchimedean
import Theorems.hex_62.hex_b5.Thm_GlobalTheory_ArchComm_evI_finOne
import Theorems.hex_98.hex_82.Thm_GlobalTheory_ArchComm_evFin_one_sub_finOne
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ArchComm
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {m n k : ℕ}
namespace GlobalTheory.ArchComm
theorem _root_.solution {z : Matrix (Fin k) (Fin n) (AE F E)} (hz : At (evI F) z) {v : Pl F}
    {w : Matrix (Fin m) (Fin n) (AE F E)} (hw : At (evFin F v) w) : w * zᵀ = 0 := by
  have h1 : w = (finOne (F := F)) • w := by
    have := hw (1 - finOne (F := F)) (evFin_one_sub_finOne v)
    rwa [sub_smul, one_smul, sub_eq_zero] at this
  have h2 : (finOne (F := F)) • z = 0 := hz finOne evI_finOne
  rw [h1, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.transpose_smul, h2, Matrix.transpose_zero, Matrix.mul_zero]
end GlobalTheory.ArchComm
