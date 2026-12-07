-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSGlobal.setup_of_ideleDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:33.580202+00:00
-- url     : https://prove2.me/submissions/c4602de6-9be2-48f5-bb07-a5587e789b64

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_01.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainInvarianceOfDescription
import Theorems.hex_4f.hex_3b.Thm_GlobalTheory_CompanionTheory_RSGlobal_exists_isHaarMeasure_isMulRightInvariant
import Theorems.hex_37.hex_65.Thm_GlobalTheory_CompanionTheory_RSGlobal_measure_inter_band_lt_top
import Theorems.hex_89.hex_08.Thm_GlobalTheory_CompanionTheory_RSGlobal_exists_probability_haar
import Theorems.hex_2f.hex_6b.Thm_GroundTheory_Automorphic_AdelicGLn_discreteTopology_rationalGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology Set
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSGlobal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.RSGlobal
theorem _root_.solution : Ad3.R.D0 → Ad3.R.G0 := by
  rintro ⟨𝓓, h1, h2, h3⟩
  obtain ⟨μ, hμ, hr⟩ := exists_isHaarMeasure_isMulRightInvariant (K := ℚ) (n := 2) (by norm_num)
  obtain ⟨mK, hK, hP⟩ := exists_probability_haar
  haveI : DiscreteTopology (AdelicGLn.rationalGL ℚ 2) := AdelicGLn.discreteTopology_rationalGL ℚ 2
  have hF : IsFundamentalDomain (AdelicGLn.diagonal ℚ 2).range
      (RightCosetSpace.fundamentalDomain (AdelicGLn.rationalGL ℚ 2)) μ :=
    RightCosetSpace.isFundamentalDomain_fundamentalDomain (AdelicGLn.rationalGL ℚ 2) μ
  exact ⟨μ, _, mK, 𝓓, ⟨hμ, hr, hF, RightCosetSpace.measurableSet_fundamentalDomain _,
    measure_inter_band_lt_top μ hF, hK, hP, h1, h2, h3⟩⟩
end GlobalTheory.CompanionTheory.RSGlobal
