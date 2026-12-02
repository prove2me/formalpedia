-- Prove2me | solution 1 for SheetDecomposition.Moeb.moeb_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:23:51.619431+00:00
-- url     : https://prove2.me/submissions/eddb92ec-77b2-4c4a-b7ea-bd41240b38c9

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Definitions.hex_46.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChangeStatement
import Definitions.hex_cc.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusMulStatement
import Definitions.hex_14.hex_46.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolMoeb
import Theorems.hex_8b.hex_42.Thm_GlobalTheory_T_ball_mobius_holomorphic_potential_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
  GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas PositivityTheory.EqVol
open SheetDecomposition.Moeb
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
namespace SheetDecomposition.Moeb
theorem _root_.solution (q : Ψ × Fin j × Fin j' ≃ Fin n) {u : Ψ → Matrix (Sg j j') (Sg j j') ℂ} (hu : ∀ τ, IsSgU (u τ))
    {t : Fin n → ℂ} (ht : t ∈ ballDom q) : moebBall q u t ∈ ballDom q :=
  (GlobalTheory.T.ball_mobius_holomorphic_potential_change Ψ j j' n q u hu).2.1 ht
end SheetDecomposition.Moeb
