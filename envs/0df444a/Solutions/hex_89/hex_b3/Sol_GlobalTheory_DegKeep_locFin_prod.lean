-- Prove2me | solution 1 for GlobalTheory.DegKeep.locFin_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:43:43.730361+00:00
-- url     : https://prove2.me/submissions/7a15e52b-7274-4572-b229-64fbda3a2025

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_38.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanPolynomialTensorWeight
import Definitions.hex_ae.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaPolynomialLiftExistsStatement
import Definitions.hex_61.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensSpanOfKilled
import Definitions.hex_50.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartKEquivariantExtension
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
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory.RealLift GlobalTheory.RealLift.Main Formalism.BasicNotions.TH GlobalTheory.KFixIrr
open GlobalTheory GlobalTheory.DegKeep
namespace GlobalTheory.DegKeep
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {L : Module.End ℂ V} (h : LocFin L) :
    LocFin (L.prodMap L : Module.End ℂ (V × V)) := by
  rintro ⟨x, y⟩
  obtain ⟨N, fN, hx, sN⟩ := h x
  obtain ⟨N', fN', hy, sN'⟩ := h y
  refine ⟨N.map (LinearMap.inl ℂ V V) ⊔ N'.map (LinearMap.inr ℂ V V), inferInstance, ?_, ?_⟩
  · rw [← LinearMap.prod_eq_sup_map]; exact ⟨hx, hy⟩
  · rw [← LinearMap.prod_eq_sup_map]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨sN a ha, sN' b hb⟩
end GlobalTheory.DegKeep
