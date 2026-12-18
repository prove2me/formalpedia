-- Prove2me | solution 1 for GlobalTheory.FinPl.RebaseProof.rebaseAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:56:51.25288+00:00
-- url     : https://prove2.me/submissions/3c7cf5b8-b6bd-430c-9747-3ddc405e8e30

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_fa.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceChangeBaseVacuumHeisenbergCombinationStatement
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFramePropertiesStatement
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataAsCombinationsAtSplitPlacesProofStatement
import Definitions.hex_c6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticePrescribedFinitelyManySplitPlacesStatement
import Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUniqueStatement
import Definitions.hex_e3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDataDistinctPlacesCommuteStatement
import Definitions.hex_69.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OverAllExists
import Definitions.hex_b2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumIffPlacewise
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactMapsPair
import Definitions.hex_7b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumChangeAtSplitPlacesProof
import Theorems.hex_75.hex_01.Thm_GlobalTheory_FinPl_RebaseProof_overAll_self
import Theorems.hex_9b.hex_17.Thm_GlobalTheory_FinPl_RebaseProof_gen
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_c9.hex_1f.Thm_GlobalTheory_FinPl_OverProof_latInd_mem_SB
import Theorems.hex_84.hex_3c.Thm_GlobalTheory_FinPl_ValDbl_overAll_theta
import Theorems.hex_c9.hex_b7.Thm_GlobalTheory_FinPl_ValDbl_vac_at
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_18.hex_20.Thm_GlobalTheory_LatPair_latInd_mem_SB
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_96.hex_a4.Thm_GlobalTheory_T_dataAsCombinationsAtSplitPlaces_proof
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_T_splitPlaceHermitianFrame_properties
import Theorems.hex_a9.hex_be.Thm_GlobalTheory_VacLoc_latVac_of_places
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.RebaseProof
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FinPl.RebaseProof
theorem _root_.solution : ∀ D : D7, RebaseAll D := by
  intro D
  unfold RebaseAll
  intro k _ _ _ _ ι p I P hPl n n' _ _ _ _ ψ hstd S T α β LS MS LT MT hLS hLT hMS hMT
  choose ALS hALS1 hALS2 _hALS3 using fun i => (GlobalTheory.T.splitPlaceHermitianFrame_properties D k (p i) S n' (α i)).2.2.2.1 LS hLS
  choose AMS hAMS1 hAMS2 _hAMS3 using fun i => (GlobalTheory.T.splitPlaceHermitianFrame_properties D k (p i) S n' (α i)).2.2.2.1 MS hMS
  choose ALT hALT1 hALT2 _hALT3 using fun i => (GlobalTheory.T.splitPlaceHermitianFrame_properties D k (p i) T n (β i)).2.2.2.1 LT hLT
  choose AMT hAMT1 hAMT2 _hAMT3 using fun i => (GlobalTheory.T.splitPlaceHermitianFrame_properties D k (p i) T n (β i)).2.2.2.1 MT hMT
  have hL : ∀ j, (ALS j).IsLattice k ∧ (AMS j).IsLattice k ∧ (ALT j).IsLattice k ∧ (AMT j).IsLattice k :=
    fun j => ⟨hALS1 j, hAMS1 j, hALT1 j, hAMT1 j⟩
  have hA : ∀ j, (α j).IsLat LS (ALS j) ∧ (α j).IsLat MS (AMS j) ∧ (β j).IsLat LT (ALT j) ∧ (β j).IsLat MT (AMT j) :=
    fun j => ⟨hALS2 j, hAMS2 j, hALT2 j, hAMT2 j⟩
  obtain ⟨e, he1, he2⟩ := (GlobalTheory.T.dataAsCombinationsAtSplitPlaces_proof D k ι p I P hPl n n' ψ hstd S T α β LS LT hLS hLT
    (fun i => latInd (AMS i) (AMT i))).1 (fun i => by haveI := hAMS1 i; haveI := hAMT1 i; exact latInd_mem_SB _ _)
  have AC' := GlobalTheory.T.dataAsCombinationsAtSplitPlaces_proof D k ι p I P hPl n n' ψ hstd S T α β MS MT hMS hMT (fun i => latInd (ALS i) (ALT i))
  obtain ⟨e', he'1, he'2⟩ := AC'.1 (fun i => by haveI := hALS1 i; haveI := hALT1 i; exact latInd_mem_SB _ _)
  refine ⟨e, e', he1, he'1, fun f hf => ?_⟩
  have hfv : ∀ j, Vac ψ S T LS LT (· = (p j).v) f := fun j => ValDbl.vac_at ((hPl.mem _).2 ⟨j, rfl⟩) hf
  obtain ⟨hgv, hiff⟩ := gen hstd hPl I hPl.nodup LS MS LT MT ALS AMS ALT AMT hLS hLT hMS hMT hL hA
    (fun j hj => absurd (hPl.all j) hj) f (comb ψ S T e f) (fun j _ => hfv j) (he2 f hf)
  have hth : IsThetaFunO ψ S T (comb ψ S T e f) := ValDbl.overAll_theta hstd I f _ (he2 f hf) hf.1
  have hgV : Vac ψ S T MS MT P (comb ψ S T e f) := ⟨hth, GlobalTheory.VacLoc.latVac_of_places ψ S T MS MT P _ hth
    fun v hv => by obtain ⟨j, rfl⟩ := (hPl.mem v).1 hv; exact hgv j (hPl.all j)⟩
  refine ⟨hgV, ?_, hiff⟩
  have hs := (hiff _ f).1 (overAll_self hstd hPl.unit hLS hLT (fun j => ⟨(hA j).1, (hA j).2.2.1⟩) f I
    fun j _ => hfv j)
  exact AC'.2.1 _ _ _ (he'2 _ hgV) hs
end GlobalTheory.FinPl.RebaseProof
