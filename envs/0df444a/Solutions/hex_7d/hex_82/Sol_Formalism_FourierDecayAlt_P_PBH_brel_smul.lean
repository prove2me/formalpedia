-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.brel_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:24:04.705734+00:00
-- url     : https://prove2.me/submissions/4a8dfec5-51ee-43f0-8ed3-9bcf46035ede

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Theorems.hex_d8.hex_b8.Thm_Formalism_FourierDecayAlt_P_PBH_arel_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (s : ℂ) {M : Wd.M2 (Wd.SlopeTestRemainingChoices S (Pr V))} {M' : Wd.M2 (Wd.SlopeTestRemainingChoices S (Pr V'))} (hM : BRel T M M') :
    BRel T (s • M) (s • M') := by
  intro i j
  exact arel_smul s (hM i j)
end Formalism.FourierDecayAlt.P.PBH
