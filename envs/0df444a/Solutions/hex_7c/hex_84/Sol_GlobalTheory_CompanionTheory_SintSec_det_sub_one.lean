-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SintSec.det_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:02.256424+00:00
-- url     : https://prove2.me/submissions/3de3b554-dce0-4a44-ab7c-4ec1d3da5736

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_c5.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusOfSubOne
import Theorems.hex_d5.hex_a8.Thm_GlobalTheory_CompanionTheory_SintSec_mem_zero_of_mem
import Theorems.hex_78.hex_f0.Thm_GlobalTheory_CompanionTheory_SintSec_mem_zero_of_sub
import Theorems.hex_8c.hex_51.Thm_GlobalTheory_CompanionTheory_SintSec_mul_zero_mem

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SintSec
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SintSec
theorem _root_.solution {m : ℕ} {A : Matrix (Fin 2) (Fin 2) F}
    (h00 : A 0 0 - 1 ∈ valBall F (m : ℤ)) (h01 : A 0 1 ∈ valBall F (m : ℤ))
    (h10 : A 1 0 ∈ valBall F (m : ℤ)) (h11 : A 1 1 - 1 ∈ valBall F (m : ℤ)) :
    A.det - 1 ∈ valBall F (m : ℤ) := by
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := by omega
  have e : A.det - 1 = (A 0 0 - 1) * A 1 1 + (A 1 1 - 1) - A 0 1 * A 1 0 := by
    rw [Matrix.det_fin_two]; ring
  rw [e]
  exact sub_mem (add_mem (mul_zero_mem h00 (mem_zero_of_sub hm0 h11)) h11)
    (mul_zero_mem h01 (mem_zero_of_mem hm0 h10))
end GlobalTheory.CompanionTheory.SintSec
