-- Prove2me | solution 1 for GlobalTheory.Mem.IsotPart.exists_carried_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:59.923402+00:00
-- url     : https://prove2.me/submissions/b4bc8ce9-9eb7-41c9-a78b-e5a61d25ed49

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_66.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypePartLeEigensystemPartStatement
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePartLeEigensystemPartPrincipalLevelStatement
import Definitions.hex_d4.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ClosureImageSpan
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabelThetaLiftSpaceIffDual
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_37.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectorsStatement
import Definitions.hex_ea.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypeHasSphericalHeckeEigensystem
import Definitions.hex_43.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonzeroLiftPartTypeGivesNonzeroTypeVectorStatement
import Definitions.hex_3c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisRowRowsMemEigensystemTypePart
import Theorems.hex_1f.hex_00.Thm_GlobalTheory_Mem_IsotPart_eq_zero_of_mem_iSup_eig
import Theorems.hex_8f.hex_57.Thm_GlobalTheory_Mem_IsotPart_heckeOn_of_mem_partFull
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_42.hex_6f.Thm_GlobalTheory_CoreOfWeak_core_of_weak
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a7.hex_e7.Thm_GlobalTheory_SerSys_LabParam_char
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.IsotPart
namespace GlobalTheory.Mem.IsotPart
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd), Pins R F cG → Holds R F → ∀ (i : Fin D.R.m) (p : A3.fam3.base3.Ix) (c : Pl D.host.E → List ℤ → ℂ) (w : (R.HW i (sg0 D A3.A)).H), w ≠ 0 → w ∈ R.Wc' i c → w ∈ R.Wp3 i p → ∃ c', R.Carries p c' ∧ ∀ P d B, Hecke₂ (Wc D i) (levS _ (R.βW i) (R.datWp i R.triv)) (levChi _ (R.βW i) (R.datWp i R.triv)) R.SF P d B → c' P d = c P d := by
  intro D G _ _ Pl0 I0 T A3 Ks _ _ _ R F cG hP hH i p c w hw0 hwc hwp
  classical
  obtain ⟨hCore, -, -, -⟩ := GlobalTheory.CoreOfWeak.core_of_weak R F hP.char hH.aux.ex
  have hinj := (hCore.models.HW i (sg0 D A3.A)).1
  by_contra hcon
  push_neg at hcon
  set J := levS _ (R.βW i) (R.datWp i R.triv) with hJ
  set χ := levChi _ (R.βW i) (R.datWp i R.triv) with hχ
  let κ := {t : Pl D.host.E × List ℤ × Finset (GA D (Wc D i)) // Hecke₂ (Wc D i) J χ R.SF t.1 t.2.1 t.2.2}
  let op : κ → MMap (R.MW i (sg0 D A3.A)) →ₗ[ℂ] MMap (R.MW i (sg0 D A3.A)) := fun k => heckeOn (R.MW i (sg0 D A3.A)) k.1.2.2
  let E : {c' : Pl D.host.E → List ℤ → ℂ // R.Carries p c'} → Submodule ℂ (MMap (R.MW i (sg0 D A3.A))) :=
    fun a => partFull R.θ (R.MW i (sg0 D A3.A)) J χ R.SF a.1
  have hWp : R.Wp3 i p = ⨆ a : {c' : Pl D.host.E → List ℤ → ℂ // R.Carries p c'}, R.Wc' i a.1 := by
    show (⨆ (c' : Pl D.host.E → List ℤ → ℂ) (_ : R.Carries p c'), R.Wc' i c') = _
    exact iSup_subtype'
  have hwp' : w ∈ ⨆ a : {c' : Pl D.host.E → List ℤ → ℂ // R.Carries p c'}, R.Wc' i a.1 := hWp ▸ hwp
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hwp'
  have hew : (R.HW i (sg0 D A3.A)).e w ∈ ⨆ a ∈ s, E a := by
    have h1 : (⨆ a ∈ s, R.Wc' i a.1).map (R.HW i (sg0 D A3.A)).e ≤ ⨆ a ∈ s, E a := by
      rw [Submodule.map_iSup]
      refine iSup_le fun a => ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun ha => ?_
      refine le_trans ?_ (le_iSup₂ (f := fun a (_ : a ∈ s) => E a) a ha)
      rintro _ ⟨z, hz, rfl⟩
      exact (Submodule.mem_inf.1 hz).2
    exact h1 ⟨w, hs, rfl⟩
  have hz := eq_zero_of_mem_iSup_eig op (fun a k => a.1 k.1.1 k.1.2.1) E
    (fun a k x hx => heckeOn_of_mem_partFull R.θ _ J χ R.SF a.1 k.2 x hx)
    (partFull R.θ (R.MW i (sg0 D A3.A)) J χ R.SF c) (fun k => c k.1.1 k.1.2.1)
    (fun k x hx => heckeOn_of_mem_partFull R.θ _ J χ R.SF c k.2 x hx) s
    (fun a _ => by
      obtain ⟨P, d, B, hB, hne⟩ := hcon a.1 a.2
      exact ⟨⟨(P, d, B), hB⟩, hne⟩)
    _ (Submodule.mem_inf.1 hwc).2 hew
  exact hw0 (hinj (hz.trans (map_zero _).symm))
end GlobalTheory.Mem.IsotPart
