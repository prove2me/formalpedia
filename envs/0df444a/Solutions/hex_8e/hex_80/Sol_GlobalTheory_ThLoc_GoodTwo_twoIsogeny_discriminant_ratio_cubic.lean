-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.twoIsogeny_discriminant_ratio_cubic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:40:08.302765+00:00
-- url     : https://prove2.me/submissions/2dd0e51f-628c-45e9-b28e-1b2fe8a577bb

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_a7.hex_03.Thm_GlobalTheory_ThLoc_GoodTwo_IsogenyReduction_G_split
import Theorems.hex_10.hex_56.Thm_GlobalTheory_ThLoc_GoodTwo_IsogenyReduction_sumInvPow_four
import Theorems.hex_25.hex_87.Thm_GlobalTheory_ThLoc_GoodTwo_IsogenyReduction_sumInvPow_six
import Theorems.hex_18.hex_a3.Thm_GlobalTheory_ThLoc_GoodTwo_IsogenyReduction_alg
import Theorems.hex_f0.hex_96.Thm_Formalism_L2_Th1_F_discNeZero
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO



set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open IsogenyReduction
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution : TwoIsog := by
  rintro L L' ⟨t, ht, h2t, hL'⟩
  have hG4 := G_split L L' t h2t hL' ht 4 (by norm_num)
  have hG6 := G_split L L' t h2t hL' ht 6 (by norm_num)
  have hp' : L.derivWeierstrassP t = 0 := by
    have h1 : L.derivWeierstrassP (t - 2 * t) = L.derivWeierstrassP t :=
      L.derivWeierstrassP_sub_coe t ⟨2 * t, h2t⟩
    rw [show t - 2 * t = -t by ring, L.derivWeierstrassP_neg] at h1
    linear_combination (-1 / 2 : ℂ) * h1
  have hrel := L.derivWeierstrassP_sq t ht
  rw [hp'] at hrel
  have hS4 := sumInvPow_four L ht
  have hS6 := sumInvPow_six L ht
  rw [hp'] at hS6
  set e := L.weierstrassP t with he
  have hg2 : L.g₂ = 60 * L.G 4 := rfl
  have hg3 : L.g₃ = 140 * L.G 6 := rfl
  have hg2' : L'.g₂ = 60 * e ^ 2 - 4 * L.g₂ := by
    show 60 * L'.G 4 = _
    rw [hG4, hS4, hg2]; ring
  have hg3' : L'.g₃ = L.g₃ + 84 * e ^ 3 - 7 * L.g₂ * e := by
    show 140 * L'.G 6 = _
    rw [hG6, hS6, hg3, hg2]; ring
  have hd := Formalism.L2.Th1.F.discNeZero L
  simp only [disc, Formalism.L2.Th1.CM.jInv]
  rw [hg2', hg3']
  exact alg e L.g₂ L.g₃ (by linear_combination hrel) hd
end GlobalTheory.ThLoc.GoodTwo
