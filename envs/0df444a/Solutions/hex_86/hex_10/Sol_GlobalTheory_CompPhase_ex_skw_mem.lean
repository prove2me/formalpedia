-- Prove2me | solution 1 for GlobalTheory.CompPhase.ex_skw_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:12:15.833316+00:00
-- url     : https://prove2.me/submissions/0be79803-80a7-4df7-8257-7faa4453f8e4

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatiblePhaseExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompPhase
variable {R S : Type} [CommRing R] [Ring S] [Algebra R S] {st : S →+ S} {e : S} {h : R}
namespace GlobalTheory.CompPhase
theorem _root_.solution (S₀ : Subring S) (h0 : ∀ x ∈ S₀, st x ∈ S₀) (he : e ∈ S₀) (hh : algebraMap R S h ∈ S₀) {a : S} (ha : a ∈ S₀) :
    ex h (skw st e h a) ∈ S₀ := by
  have q : e * a * (1 - e - h • st e) ∈ S₀ := by
    rw [Algebra.smul_def]
    exact mul_mem (mul_mem he ha) (sub_mem (sub_mem (one_mem _) he) (mul_mem hh (h0 _ he)))
  have q' : skw st e h a ∈ S₀ := sub_mem q (h0 _ q)
  rw [ex, Algebra.smul_def]
  exact add_mem (add_mem (one_mem _) q') (mul_mem hh (mul_mem q' q'))
end GlobalTheory.CompPhase
