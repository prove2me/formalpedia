-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.CoefPolyPf.continuous_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:18:48.807482+00:00
-- url     : https://prove2.me/submissions/37a646f8-3628-4871-8dff-b5a852b4c85f

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcEF.CoefPolyPf
theorem _root_.solution (P : Poly n) : Continuous (fun g : Mat n => ev g P) := by
  have h : Continuous (fun g : Mat n =>
      (Sum.elim (fun x : Fin n × Fin n => g x.1 x.2) (fun x : Fin n × Fin n => star (g x.1 x.2)))) := by
    refine continuous_pi fun i => ?_
    rcases i with x | x
    · exact (continuous_apply x.2).comp (continuous_apply x.1)
    · exact continuous_star.comp ((continuous_apply x.2).comp (continuous_apply x.1))
  exact (MvPolynomial.continuous_eval P).comp h
end GlobalTheory.PsCo.PcEF.CoefPolyPf
