-- Prove2me | solution 1 for GlobalTheory.MajTransport.map_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:46:33.487298+00:00
-- url     : https://prove2.me/submissions/0e094fcf-39a0-4435-86f8-ab64ccd3da3c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryEquivStatement
import Definitions.hex_f9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanWeilOperatorTransportsHeisenbergLineDStatement
import Definitions.hex_11.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryUniqueStatement
import Definitions.hex_98.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryCompatStatement
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapsRelevantSpace
import Theorems.hex_5e.hex_9f.Thm_GlobalTheory_MajTransport_mat_mul_inv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
open GlobalTheory GlobalTheory.MajTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {X : Spc F E n}
namespace GlobalTheory.MajTransport
theorem _root_.solution (π : AE F E →+* ℂ) (a : UA σ X.J) : (mat a).map π * (mat a⁻¹).map π = 1 := by
  rw [← Matrix.map_mul, mat_mul_inv, Matrix.map_one _ (map_zero π) (map_one π)]
end GlobalTheory.MajTransport
