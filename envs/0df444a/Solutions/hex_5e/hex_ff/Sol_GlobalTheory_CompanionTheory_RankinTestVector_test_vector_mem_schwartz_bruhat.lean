-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinTestVector.test_vector_mem_schwartz_bruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:16.513488+00:00
-- url     : https://prove2.me/submissions/773aa555-2097-44de-a9ce-975b82f9116e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
import Theorems.hex_7a.hex_cb.Thm_GlobalTheory_CompanionTheory_RankinTestVector_gU_mem
import Theorems.hex_d0.hex_48.Thm_GlobalTheory_CompanionTheory_RankinTestVector_fB_mem
import Theorems.hex_d0.hex_65.Thm_GlobalTheory_CompanionTheory_RankinTestVector_fB_ne
import Theorems.hex_3c.hex_5e.Thm_GlobalTheory_CompanionTheory_RankinTestVector_gU_ne
import Theorems.hex_1b.hex_07.Thm_GroundTheory_Automorphic_GodementSectionLocal_isCompact_box
import Theorems.hex_43.hex_2e.Thm_GroundTheory_Automorphic_GodementSectionLocal_mem_box
import Theorems.hex_65.hex_5c.Thm_GroundTheory_Automorphic_Measures_isCompact_box
import Theorems.hex_54.hex_e2.Thm_GroundTheory_Automorphic_Measures_mem_box
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinTestVector
theorem _root_.solution {μ : Fˣ →* ℂˣ} {n : ℕ} (hn : 1 ≤ n) (hk : unitFiltrationUnits F n ≤ μ.ker) :
    phi0 n μ ∈ GodementSectionLocal.schwartzBruhat2 F := by
  have h1 := (fB_mem (F := F) n).1
  have h2 := (gU_mem hn hk).1
  refine ⟨(h1.comp_continuous (continuous_apply 0)).mul (h2.comp_continuous (continuous_apply 1)), ?_⟩
  refine HasCompactSupport.intro (GodementSectionLocal.isCompact_box 0) fun r hr => ?_
  by_contra hne
  apply hr
  have h3 : fB n (r 0) ≠ 0 := left_ne_zero_of_mul hne
  have h4 : gU μ (r 1) ≠ 0 := right_ne_zero_of_mul hne
  refine GodementSectionLocal.mem_box.2 fun i => ?_
  fin_cases i
  · exact valBall_antitone (by omega) (fB_ne h3)
  · have h5 := gU_ne h4
    show r 1 ∈ valBall F 0
    rw [mem_valBall_iff_le_ord h5.1, h5.2]
end GlobalTheory.CompanionTheory.RankinTestVector
