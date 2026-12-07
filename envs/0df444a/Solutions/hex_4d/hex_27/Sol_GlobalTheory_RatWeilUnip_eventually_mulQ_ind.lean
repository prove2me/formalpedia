-- Prove2me | solution 1 for GlobalTheory.RatWeilUnip.eventually_mulQ_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:02:07.993485+00:00
-- url     : https://prove2.me/submissions/ea28f7ee-49d9-498d-8bff-eb099c289b17

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocalStatement
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentHasRationalWeilOperatorQuadraticCh
import Theorems.hex_1c.hex_10.Thm_GlobalTheory_RatWeilUnip_mulQ_apply
import Theorems.hex_61.hex_a5.Thm_GlobalTheory_RatWeilUnip_quad_mem
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_RatWeilUnip_invOf_two_eq
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6f.hex_7c.Thm_GlobalTheory_AdelicSvNQuad_archMul_temperate
import Theorems.hex_7c.hex_21.Thm_GlobalTheory_AdelicSvNQuad_continuous_quad
import Theorems.hex_ff.hex_d9.Thm_GlobalTheory_AdelicSvNQuad_map_quad
import Theorems.hex_51.hex_c6.Thm_GlobalTheory_AdelicSvNQuad_mulQ_apply
import Theorems.hex_b0.hex_bf.Thm_GlobalTheory_AdelicSvNQuad_quad_add
import Theorems.hex_b6.hex_11.Thm_GlobalTheory_AdelicSvNQuad_quad_neg
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_5a.hex_6d.Thm_GlobalTheory_LatVac_psiAt_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_62.hex_24.Thm_GlobalTheory_psiLoc_eventually_trivial_integers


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
open GlobalTheory.AdelicSvNQuad (quad map_quad quad_neg quad_add continuous_quad archMul archMul_temperate)
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.RatWeilUnip
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) (b : Matrix κ κ F) :
    ∀ᶠ v : Pl F in cofinite, mulQ (GlobalTheory.LatVac.psiAt ψ v) (⅟2) (-(b.map (algebraMap F (Fv F v)))) (ind κ v) = ind κ v := by
  filter_upwards [GlobalTheory.psiLoc_eventually_trivial_integers ψ hψ, eventually_algebraMap_mem_integers (2⁻¹ : F),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_algebraMap_mem_integers (b i j)] with v h1 h2 h3
  funext x
  rw [mulQ_apply]
  by_cases hx : ∀ i, x i ∈ v.adicCompletionIntegers F
  · have hq : quad (⅟2) (-(b.map (algebraMap F (Fv F v)))) x ∈ v.adicCompletionIntegers F :=
      quad_mem (show ⅟(2 : Fv F v) ∈ v.adicCompletionIntegers F by rw [invOf_two_eq]; exact h2) (fun i j => neg_mem (h3 i j)) hx
    rw [GlobalTheory.LatVac.psiAt_apply, h1 _ hq, one_mul]
  · rw [ind, Set.indicator_of_notMem (show x ∉ {x | ∀ i, x i ∈ v.adicCompletionIntegers F} from hx), mul_zero]
end GlobalTheory.RatWeilUnip
