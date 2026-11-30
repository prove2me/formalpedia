-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.measure_eq_relIndex_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:04:03.269173+00:00
-- url     : https://prove2.me/submissions/6eba516e-bb37-495d-b5a7-ce1c12e4a8f6

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
open Topology MeasureTheory
variable {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [MeasurableSpace E] [BorelSpace E]
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution (mu : Measure E) [mu.IsAddLeftInvariant] (H A : AddSubgroup E) (hHA : H ≤ A)
    (hH : IsOpen (H : Set E)) (hA : IsCompact (A : Set E)) :
    H.relIndex A ≠ 0 ∧ mu (A : Set E) = (H.relIndex A : ENNReal) * mu (H : Set E) := by
  classical
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hfin : Finite (A ⧸ H.addSubgroupOf A) :=
    AddSubgroup.quotient_finite_of_isOpen _ (hH.preimage continuous_subtype_val)
  have := Fintype.ofFinite (A ⧸ H.addSubgroupOf A)
  have hidx : H.relIndex A = Fintype.card (A ⧸ H.addSubgroupOf A) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, Nat.card_eq_fintype_card]
  have hU : (A : Set E) = ⋃ q : A ⧸ H.addSubgroupOf A,
      (fun h : E => ((Quotient.out q : A) : E) + h) '' (H : Set E) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hx
      refine ⟨QuotientAddGroup.mk (⟨x, hx⟩ : A), -((Quotient.out (QuotientAddGroup.mk (⟨x, hx⟩ : A) :
        A ⧸ H.addSubgroupOf A) : A) : E) + x, ?_, by abel⟩
      have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk (⟨x, hx⟩ : A) :
          A ⧸ H.addSubgroupOf A)) : A ⧸ H.addSubgroupOf A) = QuotientAddGroup.mk (⟨x, hx⟩ : A) :=
        Quotient.out_eq' _
      have h2 := QuotientAddGroup.eq.1 h1
      simpa [AddSubgroup.mem_addSubgroupOf] using h2
    · rintro ⟨q, h, hh, rfl⟩
      exact A.add_mem (Quotient.out q : A).2 (hHA hh)
  have hdisj : Pairwise (Function.onFun Disjoint fun q : A ⧸ H.addSubgroupOf A =>
      (fun h : E => ((Quotient.out q : A) : E) + h) '' (H : Set E)) := by
    intro q q' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨h, hh, rfl⟩ ⟨h', hh', he⟩
    apply hne
    rw [← Quotient.out_eq' q, ← Quotient.out_eq' q']
    apply QuotientAddGroup.eq.2
    rw [AddSubgroup.mem_addSubgroupOf]
    have : ((-(Quotient.out q : A) + (Quotient.out q' : A) : A) : E) = h - h' := by
      simp only at he
      push_cast
      linear_combination he
    rw [this]
    exact H.sub_mem hh hh'
  have hmeas : ∀ q : A ⧸ H.addSubgroupOf A,
      mu ((fun h : E => ((Quotient.out q : A) : E) + h) '' (H : Set E)) = mu (H : Set E) := by
    intro q
    rw [Set.image_add_left, measure_preimage_add]
  have hms : ∀ q : A ⧸ H.addSubgroupOf A,
      MeasurableSet ((fun h : E => ((Quotient.out q : A) : E) + h) '' (H : Set E)) := by
    intro q
    rw [Set.image_add_left]
    exact (hH.preimage (continuous_const.add continuous_id)).measurableSet
  refine ⟨by rw [hidx]; exact Fintype.card_ne_zero, ?_⟩
  rw [hU, measure_iUnion hdisj hms, tsum_fintype, Finset.sum_congr rfl (fun q _ => hmeas q), hidx]
  simp
end Formalism.MainNotions.LocalModelPeriodLattices
