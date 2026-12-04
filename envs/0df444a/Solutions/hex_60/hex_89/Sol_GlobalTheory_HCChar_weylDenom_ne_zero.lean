-- Prove2me | solution 1 for GlobalTheory.HCChar.weylDenom_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:18:17.377862+00:00
-- url     : https://prove2.me/submissions/f9fab695-1b3f-4ec3-9393-dc354f0ccd21

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Theorems.hex_8c.hex_fb.Thm_GlobalTheory_HCChar_weylDenom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace
open GlobalTheory.AutomorphicL2Unitary (descend LeftInv mk measurable_mk)
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.RealInd (IsIrrAdm IsIndModel IndModule Flag groupRep indFun leviOne mats)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar
variable {n : ℕ}
namespace GlobalTheory.HCChar
theorem _root_.solution {ε : Fin n → Bool} {θ : Fin n → ℝ} (h : IsRegSS (ujMat ε (torusPt ε θ))) :
    weylDenom θ ≠ 0 := by
  rw [IsRegSS, ujMat_torusPt, charpoly_diagonal, separable_prod_X_sub_C_iff] at h
  refine left_ne_zero_of_mul (weylDenom_mul θ ▸ Finset.prod_ne_zero_iff.2 fun a _ =>
    Finset.prod_ne_zero_iff.2 fun b hb => sub_ne_zero.2 fun e => (Finset.mem_Ioi.1 hb).ne (h e))
end GlobalTheory.HCChar
