-- Prove2me | solution 1 for GlobalTheory.SW.Step.swd_nb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:32:37.784261+00:00
-- url     : https://prove2.me/submissions/f92e1bd4-7925-4f20-b152-89fc8827c87b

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
import Theorems.hex_8c.hex_99.Thm_GlobalTheory_SW_Step_isSB_of_adm
import Theorems.hex_b0.hex_24.Thm_GlobalTheory_SW_Step_swd_sum
import Theorems.hex_8a.hex_64.Thm_GlobalTheory_SW_Step_classSum_sum
import Theorems.hex_aa.hex_b3.Thm_GlobalTheory_SW_Step_exists_enum
import Theorems.hex_33.hex_8e.Thm_GlobalTheory_SW_Base_classSum_congr
import Theorems.hex_ef.hex_6c.Thm_GlobalTheory_SW_Cusp_isSB_of_adm
import Theorems.hex_57.hex_e6.Thm_GlobalTheory_SW_TwistBound_isSB_of_adm
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_f7.hex_fc.Thm_GlobalTheory_T_classSum_sum_nb_eq_of_moves_invariant
import Theorems.hex_ff.hex_01.Thm_GlobalTheory_T_hermitianWeilAction_comm_positiveUnitaryGroup
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_T_siegelWeilDifference_automorphy_linearity
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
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
theorem _root_.solution (hΨ : IsType Ψ) (hn : Even n) (hN : 4 * N < n) {M R q : ℕ} {P : Ideal (𝓞 E)}
    {ψ : Fam E n N} (h : admitted M R ψ) (hP : GoodPrime M q P) {Z : CM Ψ N N} (hZ : Z ∈ Hn Ψ N) :
    (∀ Λ ∈ Vset E n M, IsSB fun x => ∑ᶠ Λ' ∈ Nb M P Λ, ψ Λ' x) ∧
      ((q : ℂ) - 1) * swd Ψ M (fun Λ x => ∑ᶠ Λ' ∈ Nb M P Λ, ψ Λ' x) Z 0 0 =
        ((q : ℂ) ^ n - 1) * swd Ψ M ψ Z 0 0 := by
  have hM := h.pos.1
  obtain ⟨B, e, he⟩ := exists_enum (n := n) hM hP
  obtain ⟨h1, h2⟩ := swd_sum hΨ hn hN hM hZ Finset.univ (fun j Λ => ψ (e j Λ))
    (fun j Λ hΛ => isSB_of_adm hΨ hn h ((he Λ hΛ).1 j))
  have eq : ∀ Λ ∈ Vset E n M, (fun x => ∑ᶠ Λ' ∈ Nb M P Λ, ψ Λ' x) =
      (∑ j, fun Λ => ψ (e j Λ)) Λ := fun Λ hΛ => by
    funext x
    rw [(he Λ hΛ).2 fun Λ' => ψ Λ' x]
    simp only [Finset.sum_apply]
  refine ⟨fun Λ hΛ => (eq Λ hΛ) ▸ h1 Λ hΛ, ?_⟩
  rw [(GlobalTheory.T.siegelWeilDifference_automorphy_linearity E Ψ hΨ n N hn hN M _ hM h1 Z hZ).2.2.2.2 _ eq, h2]
  have H := GlobalTheory.T.classSum_sum_nb_eq_of_moves_invariant E n M q P hM hP (fun Λ => thH Ψ (ψ Λ) Z 0 0 - eis Ψ (ψ Λ) Z 0 0) (by
    intro g hg Λ hΛ Λ' hΛ' m
    have e1 : (fun x : Matrix (Fin n) (Fin N) E => ψ Λ' (g * x)) = ψ Λ :=
      funext (h.equiv g hg Λ hΛ Λ' hΛ' m)
    have := (GlobalTheory.T.hermitianWeilAction_comm_positiveUnitaryGroup E Ψ hΨ n N hn g hg.1 (ψ Λ') (isSB_of_adm hΨ hn h hΛ')).2.2 Z hZ
    exact congrArg₂ (· - ·) (this.1.symm.trans (congrArg (thH Ψ · Z 0 0) e1))
      (this.2.symm.trans (congrArg (eis Ψ · Z 0 0) e1)))
  refine Eq.trans ?_ H
  congr 1
  unfold swd
  rw [← classSum_sum hM]
  exact Base.classSum_congr fun Λ hΛ =>
    ((he Λ hΛ).2 fun Λ => thH Ψ (ψ Λ) Z 0 0 - eis Ψ (ψ Λ) Z 0 0).symm
end GlobalTheory.SW.Step
