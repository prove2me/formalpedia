-- Prove2me | solution 1 for GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.stage1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:20:53.971545+00:00
-- url     : https://prove2.me/submissions/075a1508-b433-4e46-b119-9453976866b0

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Theorems.hex_b4.hex_7c.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_inj_span_of_carries
import Theorems.hex_39.hex_81.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_ext_intertwine
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_7b.hex_fe.Thm_Formalism_L2_NC_HC_At_inv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b0.hex_d3.Thm_GlobalTheory_Proof_FractionFieldEmbeddingCompat_embCompat
import Theorems.hex_a4.hex_74.Thm_GlobalTheory_Proof_FractionFieldEmbeddingCompat_embW_eq_of_tie
import Theorems.hex_c9.hex_bf.Thm_GlobalTheory_SemilinearExt_semilinearExtension
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module NumberField
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
open GlobalTheory.IndefiniteRowSideFullHecke.SemilinearExtensionBases GlobalTheory.IndefiniteRowSideFullHecke.FractionalBaseInclusion Formalism.BasicNotions Formalism.IndefR.NX
variable {D : D7} (c : NChoice D) (w : D.what₂.places.Pl)
attribute [local instance] algKK
variable {c w}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
theorem _root_.solution (ht : NChTie D c) (j : ℕ) (S : RatDat D.ntw) (hks : (S.A j).IsKsForm)
    (rho : RhoStab S j) (chi : ChiInLL0 S j)
    (eF : D.nexp.Fm (c.twI w) j (c.sd w) ≃ₗ[FractionRing (D.ntw.O (c.twI w))] Fm S (c.twI w) j (c.sd w))
    (hact : ∀ g x, eF (D.nexp.actG (c.twI w) j (c.sd w) g x) = actG S (c.twI w) j (c.sd w) rho chi g (eF x)) :
    ∃ e : S.WL j →ₛₗ[c.embW w] FractionRing (c.Oe w) ⊗[D.ntw.O (c.twI w)] D.nexp.Fm (c.twI w) j (c.sd w),
      Function.Injective e ∧ Submodule.span (FractionRing (c.Oe w)) (Set.range e) = ⊤ ∧
      (∀ (n : ℕ) (a : Fin n → D.what₂.LL) (f : Fin n → FmK S j),
        e (∑ k, a k • (show ↥(S.A j).WK from f k).1) =
          ∑ k, c.embW w (a k) ⊗ₜ[D.ntw.O (c.twI w)] eF.symm ((1 : KB S (c.twI w) (c.sd w)) ⊗ₜ[S.Ks] f k)) ∧
      (∀ (s : S.G) (x : S.WL j), e ((((S.A j).chi s)⁻¹ : D.what₂.LLˣ).val • (S.A j).ρ s x) =
        ext (D.ntw.O (c.twI w)) (FractionRing (c.Oe w))
          ((D.nexp.actG (c.twI w) j (c.sd w) (S.eG s)).toLinearMap) (e x)) := by
  letI algK : Algebra S.Ks (FractionRing (D.ntw.O (c.twI w))) := (ιK S (c.twI w) (c.sd w)).toAlgebra
  have hcomp : (c.embW w).comp (algebraMap S.Ks D.what₂.LL) =
      (algebraMap (FractionRing (D.ntw.O (c.twI w))) (FractionRing (c.Oe w))).comp
        (algebraMap S.Ks (FractionRing (D.ntw.O (c.twI w)))) :=
    GlobalTheory.Proof.FractionFieldEmbeddingCompat.embCompat D c ht S.Ks S.kKs S.kKs_spec w (ιK S (c.twI w) (c.sd w)) rfl
  let eF' : D.nexp.Fm (c.twI w) j (c.sd w) ≃ₗ[FractionRing (D.ntw.O (c.twI w))]
      FractionRing (D.ntw.O (c.twI w)) ⊗[S.Ks] (S.A j).WK := eF
  obtain ⟨⟨e, he, -⟩, hcar, -⟩ := GlobalTheory.SemilinearExt.semilinearExtension S.Ks D.what₂.LL (S.WL j) (S.A j).WK hks
    (D.ntw.O (c.twI w)) (FractionRing (D.ntw.O (c.twI w))) (FractionRing (c.Oe w)) (c.embW w) hcomp
    (D.nexp.Fm (c.twI w) j (c.sd w)) eF'
  obtain ⟨h1, h2⟩ := inj_span_of_carries e (hcar e he)
  refine ⟨e, h1, h2, fun n a f => he (Fin n) a f, fun s x => ?_⟩
  have hc : c.embW w ((((S.A j).chi s)⁻¹ : D.what₂.LLˣ).val) =
      algebraMap (FractionRing (D.ntw.O (c.twI w))) (FractionRing (c.Oe w))
        ((readLL0 S (c.twI w) (c.sd w) (chiL S j chi s))⁻¹) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact (congrArg Inv.inv (GlobalTheory.Proof.FractionFieldEmbeddingCompat.embW_eq_of_tie ht w (chiL S j chi s))).trans
      (map_inv₀ (algebraMap (FractionRing (D.ntw.O (c.twI w))) (FractionRing (c.Oe w))) _).symm
  refine ext_intertwine hks eF' e he (rhoKG S j rho s) ((S.A j).ρ s) (fun f => rfl) _ _ hc _ (fun y => ?_) x
  have h3 := hact (S.eG s) y
  refine h3.trans ?_
  have h4 : actG S (c.twI w) j (c.sd w) rho chi (S.eG s) (eF y) =
      actEnd S (c.twI w) j (c.sd w) rho chi (S.eG.symm (S.eG s)) (eF y) := rfl
  rw [h4, MulEquiv.symm_apply_apply]
  rfl
end GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
