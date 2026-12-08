-- Prove2me | solution 1 for GlobalTheory.LowRow.CuspLift.liftIsCuspC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T06:40:52.953506+00:00
-- url     : https://prove2.me/submissions/268318b1-0286-4331-895b-4c8a4804e165

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_fe.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaLiftLinearMapCuspFormMultiplicity
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_aa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalLevelFixesFockVectorsFiniteDatum
import Definitions.hex_66.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftModelHolomorphicOverReflexFieldStatement
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LoweringPartKillsFockProductMinorsStatement
import Definitions.hex_37.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFockVectorHeisenbergAverageIsotropicEqZeroStatement
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftMemCuspFormMultiplicitySpace
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_06.hex_83.Thm_GlobalTheory_AdelicScalar_eventually_grpOf
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_e8.hex_3d.Thm_GlobalTheory_Core5_of_core
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_DefLift_AllPlus_cart
import Theorems.hex_2e.hex_00.Thm_GlobalTheory_DefLift_ThetaMap_exists_member
import Theorems.hex_2a.hex_20.Thm_GlobalTheory_DefLift_ThetaMap_level_open
import Theorems.hex_05.hex_52.Thm_GlobalTheory_DefiniteQuotient_posDef_of_signature
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_bb.hex_0a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_VectorLevelCharacters_principalLevelCharacter_eq_one
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_PrincipalLevelFock_levW_fix_ptAt
import Theorems.hex_77.hex_dd.Thm_GlobalTheory_T_levelFockVector_heisenbergAverage_isotropic_eq_zero
import Theorems.hex_c3.hex_76.Thm_GlobalTheory_T_liftModel_holomorphic_overReflexField
import Theorems.hex_95.hex_ee.Thm_GlobalTheory_T_lowering_part_kills_fock_product_minors
import Theorems.hex_bb.hex_dd.Thm_GlobalTheory_ThetaIntegrand_ext_invariant
import Theorems.hex_12.hex_3c.Thm_GlobalTheory_ThetaIntegrand_form_continuous
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open GlobalTheory GlobalTheory.LowRow GlobalTheory.LowRow.CuspLift
namespace GlobalTheory.LowRow.CuspLift
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
    {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
    (F : Face D A), LiftIsCuspC R F := by
  intro hP D G _ _ Pl0 T A Ks _ _ _ R F
  intro i t σ s P cμ cη m ω BW f₀ f c io hd ν 𝓕 hν φ hφ
  obtain ⟨hcore, -, hemb, -, -, hom, -, -, hpt, hc, hio⟩ := id hd
  have h5 := GlobalTheory.Core5.of_core hcore
  have hm := h5.models
  have hpos : ∀ τ, (gramAt D (Vc D i) τ).PosDef := fun τ => by
    have := D.sp.V_sig ((i : ℕ) + 1) (tauE D τ)
    rw [hm.vpos i] at this
    exact GlobalTheory.DefiniteQuotient.posDef_of_signature this
  obtain ⟨hM, w, hw⟩ := GlobalTheory.T.liftModel_holomorphic_overReflexField R F h5 i σ s hemb
  have : IsTopologicalGroup (GA D (Vc D i)) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  have hF := GlobalTheory.ThetaIntegrand.form_continuous (finHom (Vc D i)).rangeRestrict (GQ (Vc D i)) c.ρ hc.2.2.1
    (eventually_grpOf (Vc D i) (R.βV i) (datV i R.Pg (R.Q t) P m)) hφ
  have key := GlobalTheory.DefLift.ThetaMap.exists_member hP hom hm.inf hpos hM hw hc
    (pureTensorO R.ψ R.θ (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i σ)) (R.BV i) BW f) hpt hio
    (GlobalTheory.T.lowering_part_kills_fock_product_minors R F i t σ s P cμ cη m ω BW f₀ f c io hd)
    (J := levS _ (R.βW i) (R.datWp i R.triv)) (fun _ hk => hk.1) (GlobalTheory.DefLift.ThetaMap.level_open _ _ _)
    (fun k hk Q => GlobalTheory.PrincipalLevelFock.levW_fix_ptAt R F i t σ s P cμ cη m ω BW f₀ f c io hd Q k hk)
    (GlobalTheory.IndefiniteRowSideFullHecke.VectorLevelCharacters.principalLevelCharacter_eq_one R i)
    (fun Q h g ξ hξ => GlobalTheory.T.levelFockVector_heisenbergAverage_isotropic_eq_zero R F i t σ s P cμ cη m ω BW f₀ f c io hd Q h g ξ hξ)
    hF (GlobalTheory.ThetaIntegrand.ext_invariant c hφ) hν.1.1 hν.2
  obtain ⟨Θ, hΘ, hΘv⟩ := key
  refine ⟨Θ, Submodule.subset_span hΘ, fun v g => ?_⟩
  rw [hΘv v]
  rfl
end GlobalTheory.LowRow.CuspLift
