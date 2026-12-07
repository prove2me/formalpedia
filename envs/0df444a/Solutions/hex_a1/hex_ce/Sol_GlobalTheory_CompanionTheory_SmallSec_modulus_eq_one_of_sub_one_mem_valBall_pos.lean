-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallSec.modulus_eq_one_of_sub_one_mem_valBall_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:05.777482+00:00
-- url     : https://prove2.me/submissions/73843dd2-9b16-4c93-8d1b-4244aad44316

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_7a.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEqOneOfSubOneMemValBallPos
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
import Theorems.hex_66.hex_b1.Thm_GroundTheory_LocalField_modulus_eq_one_iff
import Theorems.hex_fe.hex_c2.Thm_GroundTheory_LocalField_ord_add_eq
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSec
namespace GlobalTheory.CompanionTheory.SmallSec
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (hn : 1 ≤ n) (a : Fˣ)
    (ha : (a : F) - 1 ∈ valBall F (n : ℤ)) : modulus (a : F) = 1 := by
  have hd : (a : F) - 1 ∈ valBall F (ord (1 : F) + 1) := by
    rw [ord_one, zero_add]
    exact valBall_antitone (by exact_mod_cast hn) ha
  have h := ord_add_eq (one_ne_zero : (1 : F) ≠ 0) hd
  rw [add_sub_cancel, ord_one] at h
  exact GroundTheory.LocalField.modulus_eq_one_iff.2 h
end GlobalTheory.CompanionTheory.SmallSec
