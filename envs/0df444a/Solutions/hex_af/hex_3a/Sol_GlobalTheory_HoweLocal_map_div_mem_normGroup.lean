-- Prove2me | solution 1 for GlobalTheory.HoweLocal.map_div_mem_normGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:17.938575+00:00
-- url     : https://prove2.me/submissions/457f4966-adce-4f72-bdac-ea30d194ab78

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_20.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalNormsOfLiftUFEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_6f.hex_b1.Thm_GlobalTheory_HoweLocal_norm_map_tensor
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HoweLocal
namespace GlobalTheory.HoweLocal
theorem _root_.solution {F E A B : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [CommRing A] [CommRing B] [Algebra F A] [Algebra F B] (f : A →ₐ[F] B) (x : Aˣ) (t : Fˣ) (z : (A ⊗[F] E)ˣ)
    (h : x = Units.map (algebraMap F A).toMonoidHom t * Units.map (Algebra.norm A : A ⊗[F] E →* A) z)
    (y : Bˣ) (hy : f (x : A) = y) :
    (GlobalTheory.QuadSymbol.toUnits F B t)⁻¹ * y ∈ GlobalTheory.QuadSymbol.normGroup F E B := by
  refine ⟨Units.map (Algebra.TensorProduct.map f (AlgHom.id F E) : A ⊗[F] E →* B ⊗[F] E) z, ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  ext
  rw [← hy, h]
  change algebraMap F B t * Algebra.norm B (Algebra.TensorProduct.map f (AlgHom.id F E) (z : A ⊗[F] E)) =
    f (algebraMap F A t * Algebra.norm A (z : A ⊗[F] E))
  rw [norm_map_tensor, map_mul, AlgHom.commutes]
end GlobalTheory.HoweLocal
