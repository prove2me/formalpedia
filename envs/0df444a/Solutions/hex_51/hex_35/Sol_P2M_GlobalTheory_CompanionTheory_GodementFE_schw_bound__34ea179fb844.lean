-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_GodementFE_schw_bound__34ea179fb844
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:25:54.050171+00:00
-- url     : https://prove2.me/submissions/f7c98413-0201-45be-a8f4-bf089637890e

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
import Theorems.hex_49.hex_72.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_pos
import Theorems.hex_9a.hex_22.Thm_GlobalTheory_CompanionTheory_GodementFE_schw_bound
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (f : SchwartzMap (Fin 2 → ℂ) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x u : ℂ, ‖f ![x, u]‖ ≤ C * (dd x * dd u) := by
  obtain ⟨C, hC, hb⟩ := schw_bound f
  refine ⟨C, hC, fun x u => (hb x u).trans ?_⟩
  have h1 : dd u ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg u])
  have hu := dd_pos u
  have hx := dd_pos x
  have : dd u ^ 2 ≤ dd u := by nlinarith
  gcongr
end GlobalTheory.CompanionTheory.GodementFE
