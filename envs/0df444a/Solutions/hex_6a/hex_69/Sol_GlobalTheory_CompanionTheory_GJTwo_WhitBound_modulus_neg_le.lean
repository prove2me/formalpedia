-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJTwo.WhitBound.modulus_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:31.844695+00:00
-- url     : https://prove2.me/submissions/f7a54df3-b8e7-45bf-b361-82f94412b207

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.WhitBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.GJTwo.WhitBound
theorem _root_.solution (x : F) : modulus (-x) ≤ modulus x := by
  have h : modulus (-1 : F) ≤ 1 := (modulus_le_one_iff).2 (neg_mem (one_mem _))
  have e : -x = (-1) * x := by ring
  rw [e, modulus_mul]
  exact mul_le_of_le_one_left zero_le h
end GlobalTheory.CompanionTheory.GJTwo.WhitBound
