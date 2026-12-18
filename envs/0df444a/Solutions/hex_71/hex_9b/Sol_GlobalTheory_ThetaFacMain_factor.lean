-- Prove2me | solution 1 for GlobalTheory.ThetaFacMain.factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T05:55:39.691796+00:00
-- url     : https://prove2.me/submissions/c66960aa-531e-4655-8c76-28ed90cbf181

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedRestrictionStatement
import Definitions.hex_35.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedIntegralStatement
import Definitions.hex_3e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedConstantStatement
import Definitions.hex_06.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleAdaptedEigenStatement
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorization
import Theorems.hex_62.hex_04.Thm_GlobalTheory_ThetaFacMain_mem_polData_left
import Theorems.hex_ef.hex_20.Thm_GlobalTheory_ThetaFacMain_mem_polData_right
import Theorems.hex_fa.hex_3b.Thm_GlobalTheory_T_matched_triple_adapted_constant
import Theorems.hex_c9.hex_6a.Thm_GlobalTheory_T_matched_triple_adapted_eigen
import Theorems.hex_62.hex_19.Thm_GlobalTheory_T_matched_triple_adapted_integral
import Theorems.hex_ce.hex_67.Thm_GlobalTheory_T_matched_triple_adapted_restriction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaFacMain
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.ThK.Factor := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' R Rf hM
  refine ⟨fun Φ hΦ => ?_, fun Φ' hSo hΦ' => ?_⟩
  · by_contra hne
    obtain ⟨N, hN, hker, hnot⟩ := GlobalTheory.T.matched_triple_adapted_restriction hK F E σ B a a' G X om om' R Rf hM Φ (GlobalTheory.ThetaFacMain.mem_polData_left hΦ) hne
    exact hnot (GlobalTheory.T.matched_triple_adapted_integral hK F E σ B a a' G X om om' R Rf hM N hN hker Φ hΦ)
  · by_contra hne
    obtain ⟨N, hN, hker, hnot⟩ :=
      GlobalTheory.T.matched_triple_adapted_constant hK F E σ B a a' G X om om' R Rf hM Φ' ⟨GlobalTheory.ThetaFacMain.mem_polData_right hΦ', hSo⟩ hne
    exact hnot (GlobalTheory.T.matched_triple_adapted_eigen hK F E σ B a a' G X om om' R Rf hM N hN hker Φ' hSo hΦ')
end GlobalTheory.ThetaFacMain
