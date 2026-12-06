-- Prove2me | solution 2 for GlobalTheory.Mem.ReadEx.finF_mem_congN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:43:44.192381+00:00
-- url     : https://prove2.me/submissions/0c8a3785-f6ed-4c3c-96a2-63ac935e0ad0

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_5f.hex_38.Thm_GlobalTheory_Mem_ReadEx_mem_congN_iff
import Theorems.hex_03.hex_c6.Thm_GlobalTheory_Mem_ReadEx_inv_mul_mul_nat
import Theorems.hex_ca.hex_bd.Thm_GlobalTheory_Mem_ReadEx_coe_finF
import Theorems.hex_e7.hex_64.Thm_GlobalTheory_Mem_ReadEx_one_tmul_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.L2.DIV (AfE RInt congN congU intU suppAt inertAt wildAt ratId idF GoodPl)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.ReadEx
theorem _root_.solution {N : ℕ} (hN : 0 < N) {a : Ideles F} (ha : a ∈ congSet F N) : finF F E a ∈ congN F E N := by
  rw [mem_congN_iff]
  refine ⟨⟨one_tmul_mem fun v => (ha.1 v).le, one_tmul_mem fun v => ((unitIdl F).inv_mem ha.1 v).le⟩, _,
    one_tmul_mem ha.2, ?_⟩
  rw [coe_finF, ← map_natCast (Algebra.TensorProduct.includeRight : FiniteAdeleRing (𝓞 F) F →ₐ[F] AfE F E),
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_mul_nat hN, one_mul,
    TensorProduct.tmul_sub, Algebra.TensorProduct.one_def]
end GlobalTheory.Mem.ReadEx
