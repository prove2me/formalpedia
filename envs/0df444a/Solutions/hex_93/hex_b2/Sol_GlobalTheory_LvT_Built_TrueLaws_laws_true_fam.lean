-- Prove2me | solution 1 for GlobalTheory.LvT.Built.TrueLaws.laws_true_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:34:18.66158+00:00
-- url     : https://prove2.me/submissions/6e376715-d2f0-4208-8ddd-8d534219d864

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_74.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStepOfFamily
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLawsStatement
import Definitions.hex_5d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedThetaFamilyVectorsLatticesThetaZeroStatement
import Definitions.hex_e4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KernelJetsLevelPlaceIntegralMomentsStatement
import Definitions.hex_a8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylModuleSimpleClosedLowestAlcoveStatement
import Definitions.hex_f1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundConjugatePrimePlacesStatement
import Definitions.hex_2a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundLevelPrimePlacesStatement
import Definitions.hex_46.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelEqPointKernelAtRepresentativesStatement
import Definitions.hex_67.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChains
import Theorems.hex_f9.hex_13.Thm_GlobalTheory_LvT_Built_TrueLaws_kernelCondition_at_row_family
import Theorems.hex_a5.hex_a7.Thm_Formalism_L2_Th1_F_Hk4_split
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_a4.hex_e9.Thm_GlobalTheory_KerT_hyp_of_colIn
import Theorems.hex_90.hex_77.Thm_GlobalTheory_LvT_Built_TrueLaws_dat_ch
import Theorems.hex_ba.hex_cd.Thm_GlobalTheory_LvT_Built_TrueLaws_kerDil
import Theorems.hex_c0.hex_0b.Thm_GlobalTheory_LvT_Built_TrueLaws_kerEq
import Theorems.hex_b8.hex_24.Thm_GlobalTheory_LvT_Built_TrueLaws_sees
import Theorems.hex_e2.hex_99.Thm_GlobalTheory_LvT_Built_TrueLaws_split
import Theorems.hex_99.hex_62.Thm_GlobalTheory_T_kernelJets_levelPlace_integralMoments
import Theorems.hex_91.hex_32.Thm_GlobalTheory_T_normalisedFamily_satisfies_equivarianceLaws
import Theorems.hex_36.hex_84.Thm_GlobalTheory_T_normalisedThetaFamily_vectors_lattices_thetaZero
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_T_trueChainKernel_eq_pointKernel_at_representatives
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_T_trueChainKernels_bound_conjugatePrimePlaces
import Theorems.hex_e3.hex_86.Thm_GlobalTheory_T_trueChainKernels_bound_levelPrimePlaces
import Theorems.hex_b4.hex_3d.Thm_GlobalTheory_T_weylModule_simple_closedLowestAlcove
import Theorems.hex_54.hex_68.Thm_P2M_GlobalTheory_ChainTheta_chTh_ok_of_colIn__7894ae06d6bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.LvT.Built.TrueLaws
theorem _root_.solution : ∀ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : TC B X), I.Ok → I.JetsIn → ∀ (l : I.Laws) (l0 : I.Law0 l)
    (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι), ∃ Bd : Built.Dat (I.rec7 l Z) u, Bd.ch = tw (I.tw l l0 Z) u a ∧
      (∀ i, i ≤ (I.rec7 l Z).R.m → Nonempty (Split (Bd.J.A i) Bd.J.T)) ∧ Bd.Sees ∧
      (∀ i, i < (I.rec7 l Z).R.m → ∃ k : Bd.Ker i, Dat.KerEq k ∧ Dat.KerDil k ∧ Dat.KerUK k ∧ Dat.KerBar k ∧ Dat.KerP k) ∧
      Bd = dat I l Z u a := by
  intro B X I h hJ l l0 Z u a
  have hH := GlobalTheory.KerT.hyp_of_colIn B (I.cols l) Z.W Z.V Z.S Z.N Z.G I h a u
  obtain ⟨-, -, hcc, hδ, hχ, -⟩ := hH.ana
  have hE := GlobalTheory.T.normalisedFamily_satisfies_equivarianceLaws _ _ _ (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G) I.chi hcc hδ hχ
  have hV := (GlobalTheory.T.normalisedThetaFamily_vectors_lattices_thetaZero _ _ _ (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G) I.chi hcc hδ hχ).1
  have hth : ∀ (a : I.ι) (u : B.Word), _root_.Formalism.L2.Col.ChTh.Ok (Ch := I.Ch) (I.cst a)
      (chTh (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) I.A u (B.R.m - 2)) := fun a u =>
    GlobalTheory.ChainTheta.chTh_ok_of_colIn' B (I.cols l) Z.W Z.V Z.S Z.N Z.G I h hJ hE hV a u
  refine ⟨dat I l Z u a, dat_ch I l l0 Z u a, fun i _ => split u a h i, sees l Z u a, fun i hi => ?_, rfl⟩
  exact ⟨_, kerEq h l Z u a (hth a u) hi (GlobalTheory.T.trueChainKernel_eq_pointKernel_at_representatives B X I h hJ l Z hV u a i hi), kerDil h l Z u a hi,
    kernelCondition_at_row_family h hJ l Z u a hi, GlobalTheory.T.trueChainKernels_bound_conjugatePrimePlaces GlobalTheory.T.kernelJets_levelPlace_integralMoments GlobalTheory.T.weylModule_simple_closedLowestAlcove B X I h hJ l Z u a (hth a u) i hi,
    GlobalTheory.T.trueChainKernels_bound_levelPrimePlaces GlobalTheory.T.kernelJets_levelPlace_integralMoments GlobalTheory.T.weylModule_simple_closedLowestAlcove B X I h hJ l Z u a (hth a u) i hi⟩
end GlobalTheory.LvT.Built.TrueLaws
