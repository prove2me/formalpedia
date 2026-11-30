-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_distribHaarChar_linearEquiv_e542fde8ac05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:51:17.642264+00:00
-- url     : https://prove2.me/submissions/b6729014-fadb-4806-bdf2-e1606c54acd4

import Mathlib
import Definitions.hex_23.hex_a3.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarch
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Theorems.hex_ad.hex_3e.Thm_GroundTheory_Automorphic_Measures_distribHaarChar_pi_eq
import Theorems.hex_02.hex_dd.Thm_GroundTheory_LocalField_distribHaarChar_eq_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise ComplexConjugate
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F Circle}
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (L : (ι → F) ≃ₗ[F] (ι → F)) :
    distribHaarChar (ι → F) L = modulus (LinearEquiv.det L : F) := by
  rw [GroundTheory.Automorphic.Measures.distribHaarChar_pi_eq, distribHaarChar_eq_modulus]
end GroundTheory.Heights₂.Theta
