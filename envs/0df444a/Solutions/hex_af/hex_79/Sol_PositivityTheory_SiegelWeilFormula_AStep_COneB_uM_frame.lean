-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.COneB.uM_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:17:20.452116+00:00
-- url     : https://prove2.me/submissions/6a9ee237-eee2-4d02-ac99-e99eb417fe8f

import Definitions.hex_37.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_FcCont
import Definitions.hex_cb.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_RatVCocompact
import Theorems.hex_b3.hex_5d.Thm_PositivityTheory_SiegelWeilFormula_AStep_COneB_Nu_mul
import Theorems.hex_a7.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_AStep_COneB_blk_unit
import Theorems.hex_83.hex_3e.Thm_PositivityTheory_SiegelWeilFormula_AStep_COneB_cA_cA_mat
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.AStep.COneB
variable {d : SD σ} (L : LD d)
namespace PositivityTheory.SiegelWeilFormula.AStep.COneB
theorem _root_.solution {uM ν 𝓤} (hu : L.UData uM ν 𝓤) (u : Fin L.n → AE F E) :
    inFrame d.b (uM u) = Matrix.fromBlocks (1 + Nu L u) 0 0 (((1 - Nu L u)ᵀ).map (cA σ)) := by
  obtain ⟨a', ha'⟩ := hu.1 u
  have ha : inFrame d.b (uM u) = Matrix.fromBlocks (1 + Nu L u) 0 0 a' := ha'
  rw [ha]
  have h1 := blk_unit d _ _ _ ha
  have h2 : (1 - Nu L u)ᵀ * (1 + Nu L u)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Nu_mul, sub_zero,
      sub_add_cancel, Matrix.transpose_one]
  have h3 : a'.map (cA σ) = (1 - Nu L u)ᵀ := by
    calc a'.map (cA σ) = ((1 - Nu L u)ᵀ * (1 + Nu L u)ᵀ) * a'.map (cA σ) := by rw [h2, Matrix.one_mul]
      _ = (1 - Nu L u)ᵀ * ((1 + Nu L u)ᵀ * a'.map (cA σ)) := by rw [Matrix.mul_assoc]
      _ = (1 - Nu L u)ᵀ := by rw [h1, Matrix.mul_one]
  have h4 : a' = ((1 - Nu L u)ᵀ).map (cA σ) := by rw [← h3, cA_cA_mat d]
  rw [h4]
end PositivityTheory.SiegelWeilFormula.AStep.COneB
