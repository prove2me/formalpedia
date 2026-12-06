-- Prove2me | solution 1 for GlobalTheory.T.span_eq_ker_theta_of_distinguished_ainf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:15:02.250265+00:00
-- url     : https://prove2.me/submissions/240bba93-c513-4b22-a852-40f92b346908

import Mathlib
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanEqKerThetaOfDistinguishedAinf
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_97.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanEqKerThetaOfDistinguishedAinfStatement
import Theorems.hex_81.hex_bc.Thm_GlobalTheory_BSP_span_eq_ker_theta_of_distinguished


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (x : Ainf l), Per.θ l x = 0 → IsUnit ((ainfDelta l).δ x) → Ideal.span {x} = RingHom.ker (Per.θ l) := by
  first | exact @GlobalTheory.BSP.span_eq_ker_theta_of_distinguished | exact GlobalTheory.BSP.span_eq_ker_theta_of_distinguished | (intros; apply GlobalTheory.BSP.span_eq_ker_theta_of_distinguished <;> assumption)
end _root_.GlobalTheory.T
