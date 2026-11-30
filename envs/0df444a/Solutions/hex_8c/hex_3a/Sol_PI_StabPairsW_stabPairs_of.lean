-- Prove2me | solution 1 for PI.StabPairsW.stabPairs_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T10:34:30.302268+00:00
-- url     : https://prove2.me/submissions/2c913f68-4f4a-4fc0-babe-80f2e98ea849

import Definitions.hex_e8.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_ConverseStep
import Definitions.hex_83.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_StabPairsOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.StabPairsW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
namespace PI.StabPairsW
theorem _root_.solution (h1 : MapsStep) (h2 : PairFormula) (h3 : ConverseStep) (h4 : CompDet) :
    Formalism.FourierDecayAlt.C2.CurvatureConditionOneClauseThree := by
  intro k r z z' γ hs hp
  have hinj : ∀ ρ1 ∈ Rst k r z z' γ, ∀ ρ2 ∈ Rst k r z z' γ,
      pairMap k r z z' γ ρ1 = pairMap k r z z' γ ρ2 → ρ1 = ρ2 := by
    intro ρ1 h1' ρ2 h2' heq
    calc ρ1 = rhoOf k r z z' γ (pairMap k r z z' γ ρ1).1 (pairMap k r z z' γ ρ1).2 :=
          h2 k r z z' γ hs hp ρ1 h1'
      _ = rhoOf k r z z' γ (pairMap k r z z' γ ρ2).1 (pairMap k r z z' γ ρ2).2 := by rw [heq]
      _ = ρ2 := (h2 k r z z' γ hs hp ρ2 h2').symm
  refine ⟨⟨fun ρ hρ => h1 k r z z' γ hs hp ρ hρ, fun ρ1 h1' ρ2 h2' heq => hinj ρ1 h1' ρ2 h2' heq,
    fun p hp' => ⟨rhoOf k r z z' γ p.1 p.2, (h3 k r z z' γ hs hp p hp').1,
      (h3 k r z z' γ hs hp p hp').2⟩⟩, ?_, ?_⟩
  · intro ρ1 h1' ρ2 h2' heq
    apply hinj ρ1 h1' ρ2 h2'
    exact ((h4 k r z z' γ hs hp _ (h1 k r z z' γ hs hp ρ1 h1') _
      (h1 k r z z' γ hs hp ρ2 h2')).1 heq)
  · intro ρ1 h1' ρ2 h2' heq
    apply hinj ρ1 h1' ρ2 h2'
    exact ((h4 k r z z' γ hs hp _ (h1 k r z z' γ hs hp ρ1 h1') _
      (h1 k r z z' γ hs hp ρ2 h2')).2 heq)
end PI.StabPairsW
