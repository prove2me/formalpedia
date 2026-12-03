-- Prove2me | solution 1 for CompanionTheory.RgExh.Hk.UnitPf.omega_projection_scalar_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:24.400264+00:00
-- url     : https://prove2.me/submissions/a2c12cbe-b390-4779-8977-e732896d703a

import Definitions.hex_e0.hex_52.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnitTensors_RightCasimirMemSubmodule
import Definitions.hex_5f.hex_2b.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnitTensors_OmegaProjectionScalarCharacter
import Theorems.hex_f6.hex_4c.Thm_CompanionTheory_RgExh_Hk_UnitPf_coeY_injective
import Theorems.hex_85.hex_f5.Thm_CompanionTheory_RgExh_Hk_UnitPf_coeY_smul
import Theorems.hex_53.hex_f2.Thm_CompanionTheory_RgExh_Hk_UnitPf_coe_omD
import Theorems.hex_20.hex_12.Thm_CompanionTheory_RgExh_Hk_UnitPf_coe_projection_scalar_character
import Theorems.hex_2b.hex_7b.Thm_CompanionTheory_RgExh_Hk_UnitPf_Pr_om
import Theorems.hex_1a.hex_07.Thm_CompanionTheory_RgExh_Hk_UnitPf_Pr_tensE
import Theorems.hex_d8.hex_00.Thm_CompanionTheory_RgExh_Hk_UnitPf_om_Pr
import Theorems.hex_54.hex_86.Thm_CompanionTheory_RgExh_Hk_UnitPf_right_casimir_apply
import Theorems.hex_40.hex_bd.Thm_CompanionTheory_RgExh_Hk_UnitPf_sum_tensE_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk CompanionTheory.RgExh.Hk.UnitPf
open Formalism.REAL (qdet GlRel)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh
variable {m : ℕ} {X : GMod (m + 1)} {χ : Fin (m + 1) → ℂ} {s : Fin (m + 1)}
namespace CompanionTheory.RgExh.Hk.UnitPf
theorem _root_.solution (hS : ScalChar X χ) (v : X.V) :
    omD (step X (χ s)) (phi0 χ s hS v) = (-(χ s + 1) - cn (m + 1)) • phi0 χ s hS v := by
  apply coeY_injective
  rw [coe_omD, coeY_smul, coe_projection_scalar_character]
  funext a
  rw [right_casimir_apply]
  simp only [← Pr_tensE]
  rw [← map_sum, sum_tensE_single, map_add, map_smul, Pr_om, om_Pr hS, ← add_smul, ← neg_smul, Pi.smul_apply]
  congr 1
  unfold cn; push_cast; ring
end CompanionTheory.RgExh.Hk.UnitPf
