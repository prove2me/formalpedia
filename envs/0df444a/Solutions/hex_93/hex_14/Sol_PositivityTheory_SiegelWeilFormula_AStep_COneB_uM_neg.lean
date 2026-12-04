-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.COneB.uM_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:26:16.416047+00:00
-- url     : https://prove2.me/submissions/dc8b32bc-7664-4d69-8266-679f45496bea

import Definitions.hex_37.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_FcCont
import Definitions.hex_cb.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_RatVCocompact
import Theorems.hex_b9.hex_63.Thm_PositivityTheory_SiegelWeilFormula_AStep_COneB_uM_add
import Theorems.hex_09.hex_97.Thm_PositivityTheory_SiegelWeilFormula_AStep_COneB_uM_zero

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
theorem _root_.solution {uM ν 𝓤} (hu : L.UData uM ν 𝓤) (u : Fin L.n → AE F E) : (uM u)⁻¹ = uM (-u) := by
  have h := uM_add L hu (-u) u
  rw [neg_add_cancel, uM_zero L hu] at h
  exact (eq_inv_of_mul_eq_one_left h.symm).symm
end PositivityTheory.SiegelWeilFormula.AStep.COneB
