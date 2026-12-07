-- Prove2me | solution 1 for GlobalTheory.MixPer.Check.psiBes_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:57:08.645082+00:00
-- url     : https://prove2.me/submissions/a5cbf007-349f-47ac-8714-cfd3ff4dcf30

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_3a.hex_af.Thm_GlobalTheory_MixPer_Check_psiE_half
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_MixModel_HypDec_nB_mem_NFlag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
namespace GlobalTheory.MixPer.Check
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (t : AF D.host.F) :
    ∃ n ∈ flagN (hypDecThree D), psiBes ψ (hypDecThree D) 1 (fun _ => 1) n = ψ t := by
  refine ⟨(hypDecThree D).nB (Matrix.of fun _ _ => t • half D), (hypDecThree D).nB_mem_NFlag _, ?_⟩
  rw [psiBes_nB, map_one, one_mul, ← psiE_half]
  congr 1
  change ∑ i : Fin 1, ell D 1 i * ∑ j : Fin 1, t • half D * incA D 1 = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one, show ell D 1 0 = 1 from rfl, one_mul, map_one, mul_one]
end GlobalTheory.MixPer.Check
