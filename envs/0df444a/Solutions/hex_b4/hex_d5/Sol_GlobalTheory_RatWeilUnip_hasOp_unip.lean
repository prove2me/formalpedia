-- Prove2me | solution 1 for GlobalTheory.RatWeilUnip.hasOp_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:31.649481+00:00
-- url     : https://prove2.me/submissions/1f52cb33-8a80-4a43-a7ea-652b3d9f0c41

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocalStatement
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentHasRationalWeilOperatorQuadraticCh
import Theorems.hex_aa.hex_60.Thm_GlobalTheory_RatWeilUnip_mulQ_schr
import Theorems.hex_75.hex_26.Thm_GlobalTheory_RatWeilUnip_act_unip
import Theorems.hex_5a.hex_8d.Thm_GlobalTheory_RatWeilUnip_mulQ_bijOn
import Theorems.hex_4d.hex_27.Thm_GlobalTheory_RatWeilUnip_eventually_mulQ_ind
import Theorems.hex_f0.hex_28.Thm_GlobalTheory_RatWeilUnip_thetaSum_mulQ
import Theorems.hex_8d.hex_e8.Thm_GlobalTheory_RatWeilUnip_surjective_arch
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_RatWeilUnip_mulQ_pure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d5.hex_ee.Thm_GlobalTheory_AdelicSvNQuad_act_unip
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_16.hex_1d.Thm_GlobalTheory_VacAny_continuous_psiV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
open GlobalTheory GlobalTheory.RatWeilUnip
open GlobalTheory.AdelicSvNQuad (quad archMul)
open scoped Classical
namespace GlobalTheory.RatWeilUnip
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (κ : Type) [Fintype κ]
    [DecidableEq κ] (b : Matrix κ κ F), bᵀ = b → HasOp ψ (Matrix.fromBlocks 1 0 b 1) := by
  intro F _ _ ψ hψ κ _ _ b hb
  have hB : ∀ (R : Type) [CommRing R] [Algebra F R], (b.map (algebraMap F R))ᵀ = b.map (algebraMap F R) :=
    fun R _ _ => by rw [← Matrix.transpose_map, hb]
  refine ⟨mulQ ψ (⅟2) (-(b.map (algebraMap F (AF F)))), 1,
    SchwartzMap.smulLeftCLM ℂ (archMul (qI F (⅟2)) ((-(b.map (algebraMap F (AF F)))).map (qI F))),
    fun v => mulQ (GlobalTheory.LatVac.psiAt ψ v) (⅟2) (-(b.map (algebraMap F (Fv F v)))), one_ne_zero,
    surjective_arch _ _, fun v => mulQ_bijOn _ (GlobalTheory.VacAny.continuous_psiV hψ.1 v) _ _, fun v w φ _ => ?_,
    eventually_mulQ_ind ψ hψ.1 b, fun f φ hφ => ⟨mulQ_pure ψ hψ b f hφ, fun w => ?_, ?_⟩⟩
  · rw [act_unip, mulQ_schr _ _ (hB _)]
  · rw [act_unip, mulQ_schr _ _ (hB _)]
  · rw [thetaSum_mulQ ψ hψ b, one_mul]
end GlobalTheory.RatWeilUnip
