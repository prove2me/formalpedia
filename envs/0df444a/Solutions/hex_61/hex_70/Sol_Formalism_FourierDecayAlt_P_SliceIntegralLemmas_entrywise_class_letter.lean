-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceIntegralLemmas.entrywise_class_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:44:31.529045+00:00
-- url     : https://prove2.me/submissions/6e390aa2-70cb-4a0e-844e-a181091708e8

import Definitions.hex_02.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodCongr
import Definitions.hex_26.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntrywiseClassWordTransfer
import Theorems.hex_70.hex_e8.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_pg_star
import Theorems.hex_0c.hex_8b.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_entrywise_class_scalar
import Theorems.hex_2d.hex_70.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_entrywise_class_insert
import Theorems.hex_54.hex_02.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_pg_Ts
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ℓ : X → E →L[ℂ] E)
variable {μ ℓ}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
theorem _root_.solution (hℓ : Continuous ℓ) (σ : Wd.Site (Q.Pr (V1 E))) (hp : PG μ ℓ σ.p) (hc : PG μ ℓ σ.c)
    (hci : PG μ ℓ σ.ci) (l : Wd.Letter ℂ S) : EntrywiseClass μ ℓ (Wd.vlet σ l) := by
  unfold Wd.vlet
  refine entrywise_class_insert hℓ _ fun i j => ?_
  unfold Wd.lift0
  rw [Matrix.map_apply]
  refine entrywise_class_scalar ?_
  split_ifs
  · exact pg_Ts hℓ σ hp hc hci _ i j
  · rw [Matrix.map_apply]
    exact pg_star (pg_Ts hℓ σ hp hc hci _ i j)
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas
