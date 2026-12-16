-- Prove2me | solution 1 for GlobalTheory.JR.OrbLC.eta_eventually
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T02:01:28.507661+00:00
-- url     : https://prove2.me/submissions/397c4233-9427-46d9-937e-1f06870ea16f

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_65.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitInvariantMapProperStatement
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryActionHermitianInvariantsTransitiveStatement
import Definitions.hex_0d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantImageOpenClosedLocalSectionsStatement
import Definitions.hex_51.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisTransferFactorKrylovDetStatement
import Definitions.hex_c6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodulaStatement
import Definitions.hex_af.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeneralLinearHaarIsMulRightInvariantUnramifiedStatement
import Definitions.hex_59.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitalIntegralsInvariantLocallyCon
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.OrbLC
theorem solution {F : Type} [NormedField F] [IsUltrametricDist F] (x : F) (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, eta y = eta x := by
  filter_upwards [Metric.ball_mem_nhds x (norm_pos_iff.mpr hx)] with y hy
  have hn : ‖y‖ = ‖x‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have : y = x + (y - x) := by abel
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hy)]
    exact max_eq_left hy.le
  unfold eta
  by_cases h : ∃ z : F, ‖x‖ = ‖z‖ ^ 2 <;> simp [h, hn]
