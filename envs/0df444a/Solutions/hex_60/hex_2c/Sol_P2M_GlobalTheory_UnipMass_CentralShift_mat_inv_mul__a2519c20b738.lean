-- Prove2me | solution 1 for P2M_GlobalTheory_UnipMass_CentralShift_mat_inv_mul__a2519c20b738
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:23.789361+00:00
-- url     : https://prove2.me/submissions/87ff8291-e5ae-41ea-9fdb-6ec6f617e5fb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_1e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralUnipotentTranslate
import Theorems.hex_57.hex_54.Thm_P2M_GlobalTheory_UnipMass_CentralShift_mat_mul__161498087f47
import Theorems.hex_d0.hex_e8.Thm_P2M_GlobalTheory_UnipMass_CentralShift_mat_one__105fb09faadb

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
noncomputable section
open GlobalTheory GlobalTheory.UnipMass GlobalTheory.UnipMass.CentralShift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnipMass.CentralShift
theorem _root_.solution {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) :
    mat g⁻¹ * mat g = 1 := by
  rw [← mat_mul', inv_mul_cancel, mat_one']
end GlobalTheory.UnipMass.CentralShift
