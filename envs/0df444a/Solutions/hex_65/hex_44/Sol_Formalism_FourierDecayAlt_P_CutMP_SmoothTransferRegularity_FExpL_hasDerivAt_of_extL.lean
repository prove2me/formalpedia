-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL.hasDerivAt_of_extL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:13.365751+00:00
-- url     : https://prove2.me/submissions/4f6687c4-fc07-429c-8a82-08b09f3c58ea

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_41.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftGeneratorWordEvaluation
import Theorems.hex_7f.hex_db.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpL_curveL_hasDerivAt
import Theorems.hex_9e.hex_59.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpL_curveL_zero
import Theorems.hex_01.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpL_curveL_mem
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
theorem _root_.solution {φ F : B.Mat k r → E} {U : Set (B.Mat k r)} (hU : IsOpen U) {g X : B.Mat k r}
    (hg : g ∈ U) (hgG : g ∈ B.GV k r) (hX : B.inLie k r X) (hF : DifferentiableAt ℝ F g)
    (he : ∀ x ∈ U, x ∈ B.GV k r → φ x = F x) :
    HasDerivAt (fun t : ℝ => φ (NormedSpace.exp ((t : ℂ) • X) * g)) (fderiv ℝ F g (X * g)) 0 := by
  have hγ := curveL_hasDerivAt g X
  have hγ0 := curveL_zero g X
  have hcomp : HasDerivAt (fun t : ℝ => F (NormedSpace.exp ((t : ℂ) • X) * g)) (fderiv ℝ F g (X * g)) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
  refine hcomp.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, NormedSpace.exp ((t : ℂ) • X) * g ∈ U :=
    hγ.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hU.mem_nhds hg)
  filter_upwards [hmem] with t ht
  exact he _ ht (curveL_mem hgG hX t)
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
