-- Prove2me | solution 1 for GlobalTheory.DownLift.Sat.eig_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:58:25.647993+00:00
-- url     : https://prove2.me/submissions/cbc93516-bf78-4cd5-88fc-6aa8642a77ee

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_25.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRangeRestrictEq
import Definitions.hex_9e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLifts
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_fd.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormal
import Definitions.hex_b0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvectorAdjointIntertwinerNormalOperators
import Definitions.hex_72.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntertwinesMatchedOperators
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Definitions.hex_b8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalThetaCorrespondenceInertPlaceOfHowe
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoSidedHeckePartnerInertPrime
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrime
import Definitions.hex_3b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightCocharacterEqOfGoodPlaces
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_38.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdjointComp
import Theorems.hex_00.hex_fa.Thm_GlobalTheory_DownLift_Sat_adjoint_eig
import Theorems.hex_ca.hex_a1.Thm_GlobalTheory_DownLift_Sat_adj_single
import Theorems.hex_df.hex_8a.Thm_GlobalTheory_DownLift_Sat_NormalFam_normal
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e9.hex_a2.Thm_GlobalTheory_Hk3_LabDet_adjoin_common
import Theorems.hex_02.hex_f1.Thm_GlobalTheory_Hk3_LabDet_opOf_single_of_not
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_17.hex_50.Thm_GlobalTheory_SphLabelOps_SameDC_symm
import Theorems.hex_8a.hex_f8.Thm_GlobalTheory_SphLabelOps_SameDC_trans
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_04.hex_00.Thm_GlobalTheory_T_exists_adjoin_splitHeckeGenerators_duals_spherical
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift GlobalTheory.Hk3 Formalism.IndefR
set_option maxHeartbeats 4000000
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.Sat
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.DownLift.Sat
theorem _root_.solution {V : HSp D} {X : Type} [AddCommGroup X] [Module ℂ X] (π : GA D V →* Module.End ℂ X)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (E : H →ₗ[ℂ] X)
    (hinj : Function.Injective E) (ok : Pl D.host.E → Prop) (P : Pl D.host.E) (hok : ok P) (hP : Formalism.DivisionValues.conjPl P ≠ P)
    (h : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ H) (hN : NormalFam ok h)
    (ho : ∀ c x, opOf π P c (E x) = E (h P c x)) (hfix : ∀ x, ∀ k ∈ hyp V P, π k (E x) = E x)
    (s : List ℤ → ℂ) (y u : H) (hy0 : y = 0 → u = 0) (hy : ∀ d, IsLab V P d → h P (Finsupp.single d 1) y = s d • y)
    (hu : ∀ k, k ≤ V.rank → ∀ l : ℂ, h P (Finsupp.single (splitLab V.rank k) 1) y = l • y →
      h P (Finsupp.single (splitLab V.rank k) 1) u = l • u) (d : List ℤ) (hd : IsLab V P d) :
    h P (Finsupp.single d 1) u = s d • u := by
  by_cases hy00 : y = 0
  · rw [hy0 hy00, map_zero, smul_zero]
  have h1 : ∀ d, ∃ l : ℂ, h P (Finsupp.single d 1) y = l • y := fun d => by
    by_cases hd : IsLab V P d
    · exact ⟨_, hy d hd⟩
    · refine ⟨0, hinj ?_⟩
      rw [← ho, GlobalTheory.Hk3.LabDet.opOf_single_of_not π P d hd, zero_smul, map_zero]
      rfl
  have hs : ∀ x ∈ {x : Module.End ℂ X | ∃ k, k ≤ V.rank ∧
      (x = opOf π P (Finsupp.single (splitLab V.rank k) 1) ∨ x = opOf π P (Finsupp.single (dualLab (splitLab V.rank k)) 1))},
      ∃ l : ℂ, x (E y) = l • E y ∧ x (E u) = l • E u := by
    rintro x ⟨k, hk, rfl | rfl⟩
    · obtain ⟨l, hl⟩ := h1 (splitLab V.rank k)
      exact ⟨l, by rw [ho, hl, map_smul], by rw [ho, hu k hk l hl, map_smul]⟩
    · obtain ⟨l, hl⟩ := h1 (splitLab V.rank k)
      have e := adj_single hN hok (splitLab V.rank k)
      have nn := NormalFam.normal hN hok (Finsupp.single (splitLab V.rank k) 1)
      exact ⟨star l, by rw [ho, ← e, adjoint_eig _ nn l y hl, map_smul],
        by rw [ho, ← e, adjoint_eig _ nn l u (hu k hk l hl), map_smul]⟩
  obtain ⟨a, ha1, ha2⟩ := GlobalTheory.T.exists_adjoin_splitHeckeGenerators_duals_spherical V P hP X π d
  obtain ⟨l, e1, e2⟩ := GlobalTheory.Hk3.LabDet.adjoin_common _ (E y) (E u) hs a ha1
  rw [ha2 _ (hfix y), ho, hy d hd, map_smul] at e1
  rw [ha2 _ (hfix u), ho, ← map_smul] at e2
  rw [smul_left_injective ℂ (fun h0 => hy00 (hinj (h0.trans (map_zero _).symm))) e1]
  exact hinj e2
end GlobalTheory.DownLift.Sat
