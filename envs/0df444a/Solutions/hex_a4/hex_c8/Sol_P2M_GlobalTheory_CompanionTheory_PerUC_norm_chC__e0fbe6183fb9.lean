-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_PerUC_norm_chC__e0fbe6183fb9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:47:04.974312+00:00
-- url     : https://prove2.me/submissions/92b3024b-c0d0-4559-993a-6301cbb66291

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitPowDecayLeStatement
import Definitions.hex_2f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableWhittakerInnerQuotientInvStatement
import Definitions.hex_c5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantTorusLtTopStatement
import Definitions.hex_8d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorusStatement
import Definitions.hex_44.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentSecond
import Theorems.hex_65.hex_31.Thm_GroundTheory_LocalField_Abstract_norm_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC
namespace GlobalTheory.CompanionTheory.PerUC
theorem _root_.solution (n : ℤ) (s : ℂ) (t : ℂˣ) : ‖chC n s t‖ = ‖(t : ℂ)‖ ^ (2 * s.re) := by
  have ht : 0 < ‖(t : ℂ)‖ := norm_pos_iff.2 t.ne_zero
  have h1 : ‖((t : ℂ) / ‖(t : ℂ)‖)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self ht.ne']
  unfold chC
  rw [norm_mul, norm_zpow, h1, _root_.one_zpow, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  norm_num
end GlobalTheory.CompanionTheory.PerUC
