-- Prove2me | solution 1 for GlobalTheory.SW.Step.swd_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:12.722633+00:00
-- url     : https://prove2.me/submissions/042a9442-58a0-4122-9352-ce7a73cd2039

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_b4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionSiegelParabolicExplicit
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionCommPositiveUnitaryGroupStatement
import Definitions.hex_25.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionLevelSupNormUniformInLatticeStatement
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceAutomorphyLinearityStatement
import Definitions.hex_e7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsGoodSplitPrimeCmFieldStatement
import Definitions.hex_83.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NeBotOfNorm
import Definitions.hex_7e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ClassSumNbStatement
import Definitions.hex_4e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistAdmissible
import Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistedSiegelWeilDifferenceBoundedStatement
import Definitions.hex_9b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeckeRelationAdmissibleFamilyPointwiseStatement
import Definitions.hex_e5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilFormulaDegreeSucc
import Theorems.hex_a1.hex_11.Thm_GlobalTheory_SW_isSB_zero
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_66.hex_28.Thm_GlobalTheory_T_rationalSchwartzBruhat_algebra_integral_linear
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_T_siegelWeilDifference_automorphy_linearity
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.spanCovol_bot



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Step
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Finset (E →+* ℂ)} {n N : ℕ}
namespace GlobalTheory.SW.Step
theorem _root_.solution (hΨ : IsType Ψ) (hn : Even n) (hN : 4 * N < n) {M : ℕ} (hM : 0 < M)
    {Z : CM Ψ N N} (hZ : Z ∈ Hn Ψ N) {ι : Type} (s : Finset ι) (ψ : ι → Fam E n N)
    (h : ∀ i, ∀ Λ ∈ Vset E n M, IsSB (ψ i Λ)) :
    (∀ Λ ∈ Vset E n M, IsSB ((∑ i ∈ s, ψ i) Λ)) ∧
      swd Ψ M (∑ i ∈ s, ψ i) Z 0 0 = ∑ i ∈ s, swd Ψ M (ψ i) Z 0 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => isSB_zero, ?_⟩
    have := (GlobalTheory.T.siegelWeilDifference_automorphy_linearity E Ψ hΨ n N hn hN M 0 hM (fun _ _ => isSB_zero) Z hZ).2.2.2.1 0
    simpa using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih.2]
    exact ⟨fun Λ hΛ => (GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear E _ _ _ _ (h a Λ hΛ) (ih.1 Λ hΛ)).1,
      (GlobalTheory.T.siegelWeilDifference_automorphy_linearity E Ψ hΨ n N hn hN M (ψ a) hM (h a) Z hZ).2.2.1 _ ih.1⟩
end GlobalTheory.SW.Step
