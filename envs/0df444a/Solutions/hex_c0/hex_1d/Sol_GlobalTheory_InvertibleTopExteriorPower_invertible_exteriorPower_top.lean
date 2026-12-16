-- Prove2me | solution 1 for GlobalTheory.InvertibleTopExteriorPower.invertible_exteriorPower_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:03:05.302493+00:00
-- url     : https://prove2.me/submissions/ff129be7-203c-4b28-ade1-fcbd4819af48

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_03.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopExteriorDualInvertible
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_64.hex_e8.Thm_GlobalTheory_AdaptedDet_isBaseChange
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_dc.hex_22.Thm_GlobalTheory_IsLatticeEmb_isBaseChange
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_6d.hex_87.Thm_GlobalTheory_TopForm_isBaseChange_exteriorPower
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9a.hex_c8.Thm_GlobalTheory_invertible_of_isLocalizedModule_span
import Theorems.hex_ac.hex_86.Thm_P2M_GlobalTheory_TopForm_isFreeGen__Multi_52fc91f67394
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.RealMult.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvertibleTopExteriorPower
namespace GlobalTheory.InvertibleTopExteriorPower
theorem _root_.solution (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (n : ℕ)
    (hn : ∀ p, Module.rankAtStalk (R := R) M p = n) : Module.Invertible R (⋀[R]^n M) := by
  let s : Set R := {a | Module.Free (Localization.Away a) (LocalizedModule.Away a M)}
  have hs : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨a, ha, hfree⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M m
      (fun m' _ => by rw [hn, hn])
    exact ha (hsm (Ideal.subset_span hfree))
  have hloc : ∀ r : s, IsLocalizedModule.Away r.1 (exteriorPowerMapOver (Localization.Away r.1) n
      (LocalizedModule.mkLinearMap (Submonoid.powers r.1) M)) := fun r =>
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers r.1) (Localization.Away r.1) _).2
      (GlobalTheory.TopForm.isBaseChange_exteriorPower
        (LocalizedModule.isBaseChange (Submonoid.powers r.1) M) n)
  refine GlobalTheory.invertible_of_isLocalizedModule_span s hs (fun r => Localization.Away r.1)
    (fun r => ⋀[Localization.Away r.1]^n (LocalizedModule.Away r.1 M))
    (fun r => exteriorPowerMapOver (Localization.Away r.1) n
      (LocalizedModule.mkLinearMap (Submonoid.powers r.1) M)) fun r => ?_
  have hfree : Module.Free (Localization.Away r.1) (LocalizedModule.Away r.1 M) := r.2
  rcases subsingleton_or_nontrivial (Localization.Away r.1) with hB | hB
  · haveI : Subsingleton (⋀[Localization.Away r.1]^n (LocalizedModule.Away r.1 M)) :=
      Module.subsingleton (Localization.Away r.1) _
    exact Module.Invertible.congr (LinearEquiv.ofSubsingleton (Localization.Away r.1)
      (⋀[Localization.Away r.1]^n (LocalizedModule.Away r.1 M)))
  · obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Localization.Away r.1)) := inferInstance
    have hfr : Module.finrank (Localization.Away r.1) (LocalizedModule.Away r.1 M) = n := by
      have h1 := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := Localization.Away r.1)
        (M := LocalizedModule.Away r.1 M)) q
      rw [Module.rankAtStalk_isBaseChange
        (LocalizedModule.isBaseChange (Submonoid.powers r.1) M), hn] at h1
      exact h1.symm
    let b := Module.finBasisOfFinrankEq (Localization.Away r.1) (LocalizedModule.Away r.1 M) hfr
    have hb := GlobalTheory.TopForm.isFreeGen_ιMulti b
    exact Module.Invertible.congr (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ _) hb)
end GlobalTheory.InvertibleTopExteriorPower
