-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KirTorus.inv_sub_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:10.1333+00:00
-- url     : https://prove2.me/submissions/9495e4fd-9d4c-4d71-95a9-58fa5ff3f476

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_0a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneSubInvMemIff
import Theorems.hex_eb.hex_2b.Thm_GlobalTheory_CompanionTheory_KirTorus_val_eq_one
import Theorems.hex_61.hex_96.Thm_GroundTheory_LocalField_mem_valBall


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KirTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.KirTorus
theorem _root_.solution {x : F} {n : ℕ} (hn : 1 ≤ n) (hx0 : x ≠ 0)
    (hx : x - 1 ∈ valBall F (n : ℤ)) : x⁻¹ - 1 ∈ valBall F (n : ℤ) := by
  have hv := val_eq_one hn hx
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, mem_valBall, map_mul, Valuation.map_neg, map_inv₀, hv, inv_one, mul_one]
  exact mem_valBall.mp hx
end GlobalTheory.CompanionTheory.KirTorus
