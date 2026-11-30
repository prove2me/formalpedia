-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_comp_a6c1c994f831
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:44.90366+00:00
-- url     : https://prove2.me/submissions/f7e42f8e-3cbe-472c-9be3-54f3f9f7f03c

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_d5.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mk_8366d4b2abcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] {A F I : ∀ k, Finset (ι k)}
    (h₁ : KH.cellMon S A ≤ KH.cellMon S F) (h₂ : KH.cellMon S F ≤ KH.cellMon S I)
    (x : LocalizedModule (KH.cellMon S A) M) :
    KH.cellRes S M F I (KH.cellRes S M A F x) = KH.cellRes S M A I x := by
  induction x using LocalizedModule.induction_on with
  | h m t => rw [cellRes_mk h₁, cellRes_mk h₂, cellRes_mk (h₁.trans h₂)]
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
