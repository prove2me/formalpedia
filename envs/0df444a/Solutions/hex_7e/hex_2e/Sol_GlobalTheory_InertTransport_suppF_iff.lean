-- Prove2me | solution 1 for GlobalTheory.InertTransport.suppF_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T02:12:43.072624+00:00
-- url     : https://prove2.me/submissions/911919f6-2385-4bc6-8259-e62577ffa316

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_af.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertSatakeParametersEqOfIso
import Definitions.hex_d6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosetsStatement
import Definitions.hex_7a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegralStatement
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosetsStatement
import Definitions.hex_9f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDoubleCosetOperatorEqInertHeckeOperator
import Definitions.hex_d9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonalStatement
import Definitions.hex_58.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompactStatement
import Definitions.hex_1d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEqStatement
import Definitions.hex_06.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutsideStatement
import Definitions.hex_1b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceIdempotentMulEqSelfOfSupported
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Definitions.hex_2f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorEigenGoodPlaceSecond
import Theorems.hex_05.hex_1e.Thm_GlobalTheory_InertTransport_conj_map_eq_one_iff
import Theorems.hex_8e.hex_53.Thm_P2M_GlobalTheory_InertTransport_map_eq_one_iff__15b141546b6c
import Theorems.hex_f1.hex_e8.Thm_GlobalTheory_InertTransport_tensCast_idem
import Theorems.hex_35.hex_40.Thm_GlobalTheory_InertTransport_idem_mul_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e3.hex_ef.Thm_GlobalTheory_AdelicU_Supp_eq_placeIdem_of_isPrimeIdem
import Theorems.hex_6d.hex_9c.Thm_GlobalTheory_AdelicU_Supp_isPlaceIdem_placeIdem
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ed.hex_b3.Thm_GlobalTheory_LocLanglands_Laws_eq_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_08.hex_fb.Thm_GlobalTheory_PlaceSupp_AE_eq_zero
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_93.hex_a1.Thm_GlobalTheory_SuppLocal_idem_mul_iff
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct
open GlobalTheory GlobalTheory.InertTransport
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace GlobalTheory.InertTransport
theorem _root_.solution {D : D7} (hF : D.host.F = maximalRealSubfield D.host.E) {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ}
    (PV : Formalism.IndefR.principalLevelFrame.RowPsi V n) (hV : GlobalTheory.NJoin.StdFrame hF PV) {Pp : HeightOneSpectrum (𝓞 D.host.E)}
    {e f : Formalism.L2.Theta.AE D} (hP : Formalism.IndefR.Mult.IsPrimeIdem Pp e f)
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))} (hv : NG.OverPl Pp v) (κ : GAf D.host.E n) :
    Formalism.IndefR.Mult.SuppF V f (PV.ψ κ) ↔ TrivOutside {v} κ := by
  obtain ⟨⟨β, β', h1, h2, hm⟩, -⟩ := hV
  have hf := GlobalTheory.AdelicU.Supp.eq_placeIdem_of_isPrimeIdem hP rfl
  obtain ⟨α, hα, hα1, hα0⟩ := GlobalTheory.AdelicU.Supp.isPlaceIdem_placeIdem D (Pp.under (𝓞 D.host.F))
  rw [hα] at hf
  obtain ⟨α', hT, hw1, hw0⟩ := tensCast_idem hF Pp v hv α hα1 hα0
  have hfin : Formalism.L2.Theta.finPart D f = α ⊗ₜ[D.host.F] (1 : D.host.E) := by rw [hf]; rfl
  have hinf : ∀ a b, Formalism.L2.Theta.infPart D ((Formalism.L2.Theta.mt V (PV.ψ κ) - 1) a b) = 0 :=
    (map_eq_one_iff' (Formalism.L2.Theta.infPart D) _).1 (congrArg Units.val (MonoidHom.mem_ker.1 (PV.into κ)))
  have key : ∀ x : Formalism.L2.Theta.AE D, Formalism.L2.Theta.infPart D x = 0 → (f * x = x ↔
      ∀ u, u ≠ v → compAt D.host.E u (GlobalTheory.NJoin.tensCast hF (Formalism.L2.Theta.finPart D x)) = 0) := by
    intro x hx
    rw [← idem_mul_iff v α' hw1 hw0, ← hT, ← hfin, ← (GlobalTheory.NJoin.tensCast hF).map_mul, ← (Formalism.L2.Theta.finPart D).map_mul,
      (GlobalTheory.NJoin.tensCast hF).injective.eq_iff]
    refine ⟨fun h => by rw [h], fun h => sub_eq_zero.1 (GlobalTheory.PlaceSupp.AE_eq_zero D _ ?_ ?_)⟩
    · rw [RingHom.map_sub, RingHom.map_mul, hx, mul_zero, sub_zero]
    · rw [RingHom.map_sub, h, sub_self]
  have key2 : ∀ u, (∀ a b, compAt D.host.E u (GlobalTheory.NJoin.tensCast hF (Formalism.L2.Theta.finPart D
      ((Formalism.L2.Theta.mt V (PV.ψ κ) - 1) a b))) = 0) ↔
      (κ.1 : Matrix (Fin n) (Fin n) (AL D.host.E)).map (compAt D.host.E u) = 1 := by
    intro u
    let Ψ := (compAt D.host.E u).comp (GlobalTheory.NJoin.tensCast hF).toRingHom
    have e0 := map_eq_one_iff' (Ψ.comp (Formalism.L2.Theta.finPart D)) (Formalism.L2.Theta.mt V (PV.ψ κ))
    have e5 : (Formalism.L2.Theta.mt V (PV.ψ κ)).map (Formalism.L2.Theta.finPart D) = _ := hm κ
    have e1 : (Formalism.L2.Theta.mt V (PV.ψ κ)).map (Ψ.comp (Formalism.L2.Theta.finPart D)) =
        ((Formalism.L2.Theta.mt V (PV.ψ κ)).map (Formalism.L2.Theta.finPart D)).map Ψ := rfl
    have e2 : ((κ.1 : Matrix (Fin n) (Fin n) (AL D.host.E)).map (GlobalTheory.NJoin.tensCast hF).symm).map Ψ =
        (κ.1 : Matrix (Fin n) (Fin n) (AL D.host.E)).map (compAt D.host.E u) :=
      Matrix.ext fun a b => congrArg (compAt D.host.E u) (RingEquiv.apply_symm_apply _ _)
    refine e0.symm.trans ?_
    rw [e1, e5, ← e2]
    exact conj_map_eq_one_iff Ψ β _ β' h1 h2
  constructor
  · intro h u hu
    exact (key2 u).1 fun a b => (key _ (hinf a b)).1 (h a b) u hu
  · intro h a b
    exact (key _ (hinf a b)).2 fun u hu => (key2 u).2 (h u hu) a b
end GlobalTheory.InertTransport
