-- Prove2me | solution 1 for P2M_GlobalTheory_WedgeDen_alternatingMap_sum_smul_eq_det_smul__82313561ff79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:54:31.182528+00:00
-- url     : https://prove2.me/submissions/acb2c8c4-e881-42c9-b562-b75b8f7ab29e

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_ff.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingMapLinearCombination
import Definitions.hex_cc.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorWedgeEqOfLocalizedSpan
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_AlternatingLinearCombination_alternating_map_linear_combination


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.WedgeDen
namespace GlobalTheory.WedgeDen
theorem _root_.solution {L M N : Type} [Field L] [AddCommGroup M] [Module L M]
    [AddCommGroup N] [Module L N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[L] N) (g : Fin n → M)
    (a : Fin n → Fin n → L) :
    f (fun i => ∑ l, a i l • g l) = (Matrix.of a).det • f g := by
  first
  | exact @_root_.GlobalTheory.AlternatingLinearCombination.alternating_map_linear_combination
  | exact _root_.GlobalTheory.AlternatingLinearCombination.alternating_map_linear_combination
  | (apply _root_.GlobalTheory.AlternatingLinearCombination.alternating_map_linear_combination <;> assumption)
  | (intros; apply _root_.GlobalTheory.AlternatingLinearCombination.alternating_map_linear_combination <;> assumption)
  | (intros; apply @_root_.GlobalTheory.AlternatingLinearCombination.alternating_map_linear_combination <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.AlternatingLinearCombination.alternating_map_linear_combination ..)
end GlobalTheory.WedgeDen
