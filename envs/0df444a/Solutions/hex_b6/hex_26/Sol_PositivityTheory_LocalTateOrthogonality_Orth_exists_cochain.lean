-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Orth.exists_cochain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:20.092175+00:00
-- url     : https://prove2.me/submissions/63410816-8475-4891-ba63-51b88a60bc27

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_d9.hex_01.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsCochain
import Theorems.hex_e8.hex_de.Thm_PositivityTheory_LocalTateOrthogonality_Orth_pr_tmul
import Theorems.hex_fc.hex_5b.Thm_PositivityTheory_LocalTateOrthogonality_Orth_pr_act
import Theorems.hex_23.hex_86.Thm_PositivityTheory_LocalTateOrthogonality_Orth_pr_actdR
import Theorems.hex_97.hex_2a.Thm_P2M_PositivityTheory_LocalTateOrthogonality_Orth_pr___2e3e778d3ee9
import Theorems.hex_75.hex_a6.Thm_P2M_PositivityTheory_LocalTateOrthogonality_Orth_pr___1b78a706b921
import Theorems.hex_99.hex_69.Thm_PositivityTheory_LocalTateOrthogonality_Orth_pr_fil
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_3a.hex_5c.Thm_P2M_GlobalTheory_FundDel__VB_actVB__e0e773c6e572
import Theorems.hex_b0.hex_22.Thm_P2M_GlobalTheory_FundDel__V_actVB__9843214f1ed1
import Theorems.hex_5a.hex_d3.Thm_P2M_GlobalTheory_FundDel__V_tmul__50d6db3168fb
import Theorems.hex_f8.hex_ca.Thm_P2M_GlobalTheory_FundDel_actVB_mul__c7818e94d2f5
import Theorems.hex_a8.hex_9c.Thm_P2M_GlobalTheory_FundDel_actVB_tmul__a0518fb1b5c1
import Theorems.hex_28.hex_c8.Thm_P2M_GlobalTheory_FundDel_actVdR_mem_FilV__89a70f76c4be
import Theorems.hex_90.hex_4f.Thm_P2M_GlobalTheory_FundDel_tmul_one_injective__e8c199e4bf0a
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


attribute [local simp] PositivityTheory.LocalTateOrthogonality.Orth.pr_tmul

set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Orth
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}
    {P : V →ₗ[LL] V' →ₗ[LL] LL}
open GlobalTheory.FundDel
namespace PositivityTheory.LocalTateOrthogonality.Orth
theorem _root_.solution
    (hP : ∀ g x y, P (ρ g x) (ρ' g y) = ((cycLL PD LL g : LLˣ) : LL) * P x y)
    (hsurj : ∀ (u : LL ⊗[Qp] B) (w : LL ⊗[Qp] BdR), ∃ (x : LL ⊗[Qp] B) (y : LL ⊗[Qp] BdR),
      y ∈ FilV PD (LL := LL) (V := LL) 0 ∧ x - φVB PD (LL := LL) (V := LL) x = u ∧
        ιV PD (LL := LL) (V := LL) x - y = w)
    (hker : ∀ x : LL ⊗[Qp] B, φVB PD (LL := LL) (V := LL) x = x →
      ιV PD (LL := LL) (V := LL) x ∈ FilV PD (LL := LL) (V := LL) 0 → ∃ v : LL, x = v ⊗ₜ[Qp] (1 : B))
    (a : G → V) (x : V ⊗[Qp] B) (hx : ∀ g, a g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x)
    (h₁ : x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ)
    (d : V ⊗[Qp] BdR) (h₂ : d ∈ DdR PD ρ)
    (hd : ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0)
    (b : G → V') (hb : ∀ g h, b (g * h) = b g + ρ' g (b h))
    (β : V' ⊗[Qp] B) (hβ : ∀ g, b g ⊗ₜ[Qp] (1 : B) = actVB PD ρ' g β - β) :
    ∃ (f : G → LL) (w : LL ⊗[Qp] B),
      (∀ g, f g ⊗ₜ[Qp] (1 : B) = pr P B x (b g ⊗ₜ[Qp] 1) +
        (actVB PD (charRep (cycLL PD LL)) g w - w)) ∧
      ReciprocityTheory.Def.d1 (charRep (cycLL PD LL)) f = cupL ρ' P a b := by
  obtain ⟨w, w', hw', hw1, hw2⟩ := hsurj (pr P B (x - φVB PD (LL := LL) (V := V) x) β)
    (pr P BdR d (ιV PD (LL := LL) (V := V') β))
  have key : ∀ g, ∃ v : LL, pr P B x (b g ⊗ₜ[Qp] 1) +
      (actVB PD (charRep (cycLL PD LL)) g (-w) - (-w)) = v ⊗ₜ[Qp] (1 : B) := by
    intro g
    have e₁ : actVB PD ρ g (x - φVB PD (LL := LL) (V := V) x) = x - φVB PD (LL := LL) (V := V) x :=
      sub_eq_zero.1 ((Submodule.mem_iInf _).1 h₁ g)
    have e₂ : actVdR PD ρ g d = d := sub_eq_zero.1 ((Submodule.mem_iInf _).1 h₂ g)
    have f₁ : pr P B (x - φVB PD (LL := LL) (V := V) x) (b g ⊗ₜ[Qp] 1) =
        actVB PD (charRep (cycLL PD LL)) g (w - φVB PD (LL := LL) (V := LL) w) -
          (w - φVB PD (LL := LL) (V := LL) w) := by
      rw [hw1, pr_act PD hP, e₁, hβ, map_sub (pr P B _)]
    have hιb : (b g ⊗ₜ[Qp] (1 : BdR)) = actVdR PD ρ' g (ιV PD (LL := LL) (V := V') β) -
        ιV PD (LL := LL) (V := V') β := by
      rw [← ιV_actVB', ← map_sub, ← hβ, ιV_tmul', map_one]
    have f₂ : pr P BdR d (b g ⊗ₜ[Qp] 1) =
        actVdR PD (charRep (cycLL PD LL)) g (ιV PD (LL := LL) (V := LL) w - w') -
          (ιV PD (LL := LL) (V := LL) w - w') := by
      rw [hw2, pr_actdR PD hP, e₂, hιb, map_sub (pr P BdR _)]
    apply hker
    · rw [map_sub (pr P B), LinearMap.sub_apply, map_sub] at f₁
      rw [map_add, map_sub, pr_φ, φVB_actVB', map_neg, map_neg, map_neg, ← sub_eq_zero, ← neg_eq_zero,
        ← sub_eq_zero.2 f₁]
      abel
    · have : ιV PD (LL := LL) (V := LL) (pr P B x (b g ⊗ₜ[Qp] 1) +
          (actVB PD (charRep (cycLL PD LL)) g (-w) - (-w))) =
          pr P BdR (ιV PD (LL := LL) (V := V) x - d) (b g ⊗ₜ[Qp] 1) -
            (actVdR PD (charRep (cycLL PD LL)) g w' - w') := by
        rw [map_add, map_sub, pr_ι, ιV_tmul', map_one, ιV_actVB', map_sub (pr P BdR),
          LinearMap.sub_apply, f₂, map_sub, map_neg, map_neg]
        abel
      rw [this]
      exact sub_mem (pr_fil PD 0 _ hd _) (sub_mem (actVdR_mem_FilV' PD _ g 0 _ hw') hw')
  choose f hf using key
  refine ⟨f, -w, fun g => (hf g).symm, ?_⟩
  funext ⟨g, h⟩
  apply tmul_one_injective' PD
  change (charRep (cycLL PD LL) g (f h) - f (g * h) + f g) ⊗ₜ[Qp] (1 : B) =
    P (a g) (ρ' g (b h)) ⊗ₜ[Qp] (1 : B)
  have e : charRep (cycLL PD LL) g (f h) ⊗ₜ[Qp] (1 : B) =
      actVB PD (charRep (cycLL PD LL)) g (f h ⊗ₜ[Qp] (1 : B)) := by
    rw [actVB_tmul', map_one]
  have e' : P (a g) (ρ' g (b h)) ⊗ₜ[Qp] (1 : B) =
      pr P B (a g ⊗ₜ[Qp] (1 : B)) (ρ' g (b h) ⊗ₜ[Qp] (1 : B)) := by rw [pr_tmul, mul_one]
  rw [add_tmul, sub_tmul, e, e', hx, ← hf, ← hf, ← hf, map_add, pr_act PD hP, actVB_tmul', map_one, hb,
    add_tmul, map_add, map_sub, actVB_mul', map_sub (pr P B), LinearMap.sub_apply]
  abel
end PositivityTheory.LocalTateOrthogonality.Orth
