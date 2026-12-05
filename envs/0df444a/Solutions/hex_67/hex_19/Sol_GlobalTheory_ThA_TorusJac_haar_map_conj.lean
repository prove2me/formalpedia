-- Prove2me | solution 1 for GlobalTheory.ThA.TorusJac.haar_map_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:06.775365+00:00
-- url     : https://prove2.me/submissions/9cf3e1fd-5e28-4567-9324-d20fb3d2240d

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
import Theorems.hex_3d.hex_83.Thm_Formalism_FourierDecayAlt_Final_closed_subgroup_unipotent_radical
import Theorems.hex_1a.hex_15.Thm_Formalism_FourierDecayAlt_Final_compact_conjugation
import Theorems.hex_3d.hex_39.Thm_Formalism_FourierDecayAlt_Final_dilation_jacobian_formula
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_ThA_TorusJac_aT_mul
import Theorems.hex_e8.hex_a7.Thm_GlobalTheory_ThA_TorusJac_aT_real
import Theorems.hex_09.hex_3d.Thm_GlobalTheory_ThA_TorusJac_circle_compact
import Theorems.hex_c8.hex_3d.Thm_GlobalTheory_ThA_TorusJac_circle_subgroup
import Theorems.hex_95.hex_56.Thm_GlobalTheory_ThA_TorusJac_conj_conj
import Theorems.hex_9c.hex_6e.Thm_GlobalTheory_ThA_TorusJac_conj_cont
import Theorems.hex_a6.hex_97.Thm_GlobalTheory_ThA_TorusJac_conj_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem solution (μ : Measure (Mt k r)) (hμ : B.IsHaarOn (Nset k r) μ) (α : ℂ) (h : α ≠ 0) :
    μ.map (conjM (aT k r α)) = ENNReal.ofReal ((‖α‖ ^ B.kap k r)⁻¹) • μ := by
  have hp : 0 < ‖α‖ := norm_pos_iff.2 h
  have hc : (‖α‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hu : α / (‖α‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self hp.ne']
  have e : aT k r α = B.aDil k r ‖α‖ * aT k r (α / (‖α‖ : ℂ)) := by
    rw [← aT_real, aT_mul, mul_div_cancel₀ _ hc]
  have h1 : μ.map (conjM (aT k r (α / (‖α‖ : ℂ)))) = μ := by
    refine Formalism.FourierDecayAlt.Final.compact_conjugation k r _ _ μ (Formalism.FourierDecayAlt.Final.closed_subgroup_unipotent_radical k r) circle_subgroup circle_compact
      ?_ hμ _ ⟨_, hu, rfl⟩
    rintro _ ⟨a, ha, rfl⟩ u hu
    exact conj_mem (ne_zero_of_mem_unit_sphere ⟨a, ha⟩) hu
  rw [e, ← conj_conj, ← Measure.map_map (conj_cont _).measurable (conj_cont _).measurable, h1]
  exact Formalism.FourierDecayAlt.Final.dilation_jacobian_formula k r μ hμ _ hp
