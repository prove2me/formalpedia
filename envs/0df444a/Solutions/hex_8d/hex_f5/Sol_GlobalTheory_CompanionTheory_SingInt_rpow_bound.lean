-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SingInt.rpow_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:49:14.36401+00:00
-- url     : https://prove2.me/submissions/d00738e8-afff-4e8f-851e-372050637b34

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Definitions.hex_80.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnModulusPowBall
import Definitions.hex_22.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedRegionDetPowLtTop
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_9f.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFinite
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
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SingInt
namespace GlobalTheory.CompanionTheory.SingInt
theorem _root_.solution {u v m R e α : ℝ} (hα1 : α ≤ 1) (he : 2 * α - 2 ≤ e) (hu : 0 < u) (hv : 0 < v)
    (hum : u ≤ m) (hvm : v ≤ m) (hmR : m ≤ R) :
    m ^ e ≤ |R| ^ (e + 2 - 2 * α) * (u ^ (α - 1) * v ^ (α - 1)) := by
  have hm : 0 < m := hu.trans_le hum
  have hsplit : m ^ e = m ^ (e + 2 - 2 * α) * (m ^ (α - 1) * m ^ (α - 1)) := by
    rw [← Real.rpow_add hm, ← Real.rpow_add hm]
    congr 1
    ring
  rw [hsplit]
  have h1 : m ^ (e + 2 - 2 * α) ≤ |R| ^ (e + 2 - 2 * α) :=
    Real.rpow_le_rpow hm.le (hmR.trans (le_abs_self R)) (by linarith)
  have h2 : m ^ (α - 1) ≤ u ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hu hum (by linarith)
  have h3 : m ^ (α - 1) ≤ v ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hv hvm (by linarith)
  have hp : 0 ≤ m ^ (α - 1) := Real.rpow_nonneg hm.le _
  exact mul_le_mul h1 (mul_le_mul h2 h3 hp (hp.trans h2)) (mul_nonneg hp hp)
    (Real.rpow_nonneg (abs_nonneg R) _)
end GlobalTheory.CompanionTheory.SingInt
