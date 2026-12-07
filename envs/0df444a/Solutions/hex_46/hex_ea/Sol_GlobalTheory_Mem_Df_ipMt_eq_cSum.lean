-- Prove2me | solution 1 for GlobalTheory.Mem.Df.ipMt_eq_cSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:21:12.423625+00:00
-- url     : https://prove2.me/submissions/9988d61c-2953-4a42-b8cd-f9080173e72c

import Mathlib
import Definitions.hex_66.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerEqOfNormSq
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IpMtTie
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_4d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PairingComplexFormsConstOnRowClassesStatement
import Definitions.hex_e8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormMetricEqClassSumMetric
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_Mem_Df_card_stabilizer_eq_of_smul
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fc.hex_6d.Thm_Formalism_L2_Col_GSD_Iso_card_stab
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_a1.hex_28.Thm_Formalism_L2_Herm_ClassTie_card_stab
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_LastSteps_Good_sum
import Theorems.hex_52.hex_8b.Thm_GlobalTheory_Mem_Col2_IpMt_ipMt_sum
import Theorems.hex_11.hex_55.Thm_GlobalTheory_Mem_Df_cSum_apply
import Theorems.hex_65.hex_e8.Thm_GlobalTheory_PeriodOnStep_card_stab
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_3d.hex_09.Thm_GlobalTheory_T_pairing_complexForms_const_on_row_classes
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_TopStep_tilOk_of_avoid
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
noncomputable section
namespace GlobalTheory.Mem.Df
set_option maxHeartbeats 1000000
private theorem finset_sum_univ_eq_of_equiv {α β M : Type*} [AddCommMonoid M] (i1 : Fintype α) (i2 : Fintype β) (e : α ≃ β)
    (f : α → M) (g : β → M) (h : ∀ x, f x = g (e x)) :
    @Finset.sum α M _ (@Finset.univ α i1) f = @Finset.sum β M _ (@Finset.univ β i2) g :=
  @Fintype.sum_equiv α β M i1 i2 _ e f g h
end GlobalTheory.Mem.Df
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Df
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (hX : B.fields.Ok) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) (F G : (I.per l u a).Mt) (F' G' : MtCx I a), SameForm I l u a F' F → SameForm I l u a G' G → I.ipMt l u a F G = cSum I hX a F' G' := by
  intro B X I hOk hP l hX Z u a F G F' G' hF hG
  rw [GlobalTheory.Mem.Col2.IpMt.ipMt_sum I hOk hP l Z u a F G]
  have hd : Disjoint (B.primes X).vGs (QE I.sel (I.tup a : Chr B.fields.F B.fields.E B.fields.K)) :=
    (GlobalTheory.TopStep.tilOk_of_avoid (mu := I.tup a) l.pr hOk.sel_ok u ⟨hOk.T_mem u, hOk.g_mem⟩).2.2
  have hs : (I.perIn u a).sgT = B.wts.sgTrue := by
    funext τ
    rfl
  rw [hs, GlobalTheory.Mem.Df.cSum_apply]
  refine finset_sum_univ_eq_of_equiv _ _ (GlobalTheory.PeriodOnStep.clEquiv (X := B.fields) (Pr := B.primes X) (R := B.R) B.wts I.Ch I.sel (I.tup a) I.Ps hd) _ _ (fun c => ?_)
  have hFc := hF ((stepX I.Ch I.sel (I.tup a) I.Ps).rep c)
  have hGc := hG ((stepX I.Ch I.sel (I.tup a) I.Ps).rep c)
  have hcls : (rowS I a).cls ((rowS I a).outSec.rep ((GlobalTheory.PeriodOnStep.clEquiv (X := B.fields) (Pr := B.primes X) (R := B.R) B.wts I.Ch I.sel (I.tup a) I.Ps hd) c)) =
      (rowS I a).cls (GlobalTheory.PeriodOnStep.rowPt (X := B.fields) (Pr := B.primes X) (R := B.R) I.Ch I.sel (I.tup a) I.Ps c) :=
    (rowS I a).outSec.spec _
  obtain ⟨g, hg⟩ := ((rowS I a).cls_eq_iff _ _).1 hcls
  have hcard := GlobalTheory.PeriodOnStep.card_stab (X := B.fields) (Pr := B.primes X) (R := B.R) B.wts I.Ch I.sel (I.tup a) I.Ps hd c
  have hpair := GlobalTheory.T.pairing_complexForms_const_on_row_classes I hX a F' G' _ _ hcls
  unfold cTerm
  rw [hpair, ← hg, @card_stabilizer_eq_of_smul (rowS I a).G (rowS I a).D _ (rowS I a).actD g _, ← hcard]
  exact congrArg₂ (fun x y => (((Nat.card ((stepX I.Ch I.sel (I.tup a) I.Ps).Stab c) : ℕ) : ℂ))⁻¹ *
    pairB B.wts.sgTrue (MvPolynomial.map (starRingEnd ℂ) x) y) hFc hGc
end GlobalTheory.Mem.Df
