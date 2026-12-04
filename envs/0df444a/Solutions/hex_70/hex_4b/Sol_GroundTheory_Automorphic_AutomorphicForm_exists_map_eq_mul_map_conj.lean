-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.exists_map_eq_mul_map_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:35.688045+00:00
-- url     : https://prove2.me/submissions/ca4220ac-4130-4c1e-a89a-90385d9a7a29

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (P : ℂ[X]) :
    ∃ p : ℝ[X], p.map (algebraMap ℝ ℂ) = P * P.map (starRingEnd ℂ) := by
  have hmem : P * P.map (starRingEnd ℂ) ∈ Polynomial.lifts (algebraMap ℝ ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    have hc : starRingEnd ℂ ((P * P.map (starRingEnd ℂ)).coeff k) = (P * P.map (starRingEnd ℂ)).coeff k := by
      rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_map,
        show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from RingHom.ext Complex.conj_conj,
        Polynomial.map_id, mul_comm]
    exact ⟨((P * P.map (starRingEnd ℂ)).coeff k).re, Complex.conj_eq_iff_re.1 hc⟩
  exact Polynomial.mem_lifts _ |>.1 hmem
end GroundTheory.Automorphic.AutomorphicForm
