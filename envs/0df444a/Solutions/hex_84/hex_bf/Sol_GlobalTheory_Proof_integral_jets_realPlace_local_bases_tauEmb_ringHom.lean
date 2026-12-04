-- Prove2me | solution 1 for GlobalTheory.Proof.integral_jets_realPlace_local_bases.tauEmb_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:25.378994+00:00
-- url     : https://prove2.me/submissions/de34805c-fb85-46a0-90c0-26a170ff8970

import Mathlib
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_dd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeJetsIntegralIffIntegralFrames
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralEigenCombination
import Definitions.hex_25.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixUnitIntegralCombEmbeddedHomsStatement
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsRealPlaceLocalBases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.integral_jets_realPlace_local_bases
namespace GlobalTheory.Proof.integral_jets_realPlace_local_bases
theorem _root_.solution (D : D7) {p : ℕ} [Fact p.Prime] (lm : Qbar →+* ℂ_[p]) (τ : D.what₂.Tau) :
    ∃ g : D.host.E →+* ℂ_[p], ∀ x, tauEmb D lm τ x = g x := by
  have hm : ∀ x, embT D τ x ∈ Qbar := fun x =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom (embT D τ).toRatAlgHom)
  exact ⟨lm.comp ((embT D τ).codRestrict Qbar hm), fun x => dif_pos (hm x)⟩
end GlobalTheory.Proof.integral_jets_realPlace_local_bases
