-- Prove2me | solution 1 for GlobalTheory.ConstituentsCompare.isSSRep_map_of_absIrrDistinct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:12:36.230107+00:00
-- url     : https://prove2.me/submissions/493375db-8c25-4025-97af-2ded181371a7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_36.hex_93.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstituentShape
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ee.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplificationStatement
import Definitions.hex_d7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOfStatement
import Definitions.hex_27.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimplificationUniqueUpToConjStatement
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimplificationOfLinearEquivStatement
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSupStatement
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockSumSemisimpleStatement
import Definitions.hex_be.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleSpanAfterMapStatement
import Definitions.hex_92.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRestrictEqTopOfSimpleStatement
import Definitions.hex_89.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrredOfAbsIrrStatement
import Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjectiveStatement
import Definitions.hex_a1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionFractionFieldStatement
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuousStatement
import Definitions.hex_92.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageFiniteExtensionStatement
import Definitions.hex_0c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlacesStatement
import Definitions.hex_b3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSSRepMapOfAbsIrrDistinct
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bc.hex_09.Thm_GlobalTheory_T_irreducible_span_after_map
import Theorems.hex_51.hex_66.Thm_GlobalTheory_T_semisimple_of_simple_sSup
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstituentsCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open Polynomial Formalism.ConjugateSelfDual
variable {k Γ : Type} [Field k] [Group Γ]
namespace GlobalTheory.ConstituentsCompare
theorem _root_.solution {L : Type} [Field L] (f : k →+* L) {a : ℕ} (ρ : Γ →* GL (Fin a) k)
    (h : AbsIrrDistinct (matRep ((Units.coeHom _).comp ρ))) : IsSSRep (mapRep f ρ) := by
  classical
  obtain ⟨ι, _, _, Vs, hs, hint, hne, hsp, -⟩ := h
  have key := GlobalTheory.T.semisimple_of_simple_sSup (matRep ((Units.coeHom _).comp (mapRep f ρ)))
    (Set.range fun j => Submodule.span L ((fun v => f ∘ v) '' (Vs j : Set (Fin a → k)))) ?_ ?_
  · exact key
  · rintro _ ⟨j, rfl⟩
    exact (GlobalTheory.T.irreducible_span_after_map f ρ (Vs j) (hs j) (hne j) (hsp j)).2
  · set U := sSup (Set.range fun j => Submodule.span L ((fun v => f ∘ v) '' (Vs j : Set (Fin a → k))))
    have hall : ∀ v : Fin a → k, (f ∘ v) ∈ U := by
      intro v
      have hv : v ∈ ⨆ j, Vs j := by rw [hint.submodule_iSup_eq_top]; trivial
      induction hv using Submodule.iSup_induction' with
      | mem j v hv => exact (le_sSup (Set.mem_range_self j) : _ ≤ U) (Submodule.subset_span ⟨v, hv, rfl⟩)
      | zero =>
        have : (f ∘ (0 : Fin a → k)) = 0 := by funext j; simp
        rw [this]; exact U.zero_mem
      | add x y _ _ hx hy =>
        have : (f ∘ (x + y)) = f ∘ x + f ∘ y := by funext j; simp
        rw [this]; exact U.add_mem hx hy
    rw [eq_top_iff, ← (Pi.basisFun L (Fin a)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have : (Pi.basisFun L (Fin a)) j = f ∘ (Pi.single j 1) := by
      funext j'; simp [Pi.single_apply]
    rw [this]; exact hall _
end GlobalTheory.ConstituentsCompare
