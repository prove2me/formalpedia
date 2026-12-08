-- Prove2me | solution 2 for GlobalTheory.SplitCorr.match_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:41:31.305512+00:00
-- url     : https://prove2.me/submissions/e378d01b-641b-42a9-9868-86a19bc84b03

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_ee.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuaMatchingConjugatePrime
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_a8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceUniformiserIdeleValueUnramifiedChar
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_48.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeOfMemPartW
import Theorems.hex_02.hex_c0.Thm_GlobalTheory_SplitCorr_chi_conj
import Theorems.hex_45.hex_36.Thm_GlobalTheory_SplitCorr_unrAt_of_unrPl
import Theorems.hex_12.hex_e3.Thm_GlobalTheory_SplitCorr_absNorm_conjPl
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_FlagData_exists_data
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_GoodPrimes_isConjPl_iff
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_59.hex_7f.Thm_GlobalTheory_Hk3_ConjMatch_conj_conj
import Theorems.hex_ec.hex_55.Thm_GlobalTheory_Hk3_ConjMatch_match_conj
import Theorems.hex_4d.hex_23.Thm_GlobalTheory_Hk3_SplitMatch_dualC_splitC
import Theorems.hex_a8.hex_68.Thm_GlobalTheory_Hk3_SplitMatch_exists_data
import Theorems.hex_18.hex_77.Thm_GlobalTheory_Hk3_SplitMatch_exists_isIdemAt
import Theorems.hex_a9.hex_34.Thm_GlobalTheory_Hk3_SplitMatch_match_split
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b8.hex_91.Thm_GlobalTheory_IdemPrime_exists_isIdemAt
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3a.hex_90.Thm_GlobalTheory_LowTypeDetermined_conj_conj
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_11.hex_e2.Thm_GlobalTheory_MovedIdem_exists_isIdemAt
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_ba.hex_f8.Thm_GlobalTheory_ParahoricLift_exists_isIdemAt
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fb.hex_b4.Thm_GlobalTheory_SplitUnifIdele_value_eq_val
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open GlobalTheory.DownLift
open GlobalTheory GlobalTheory.SplitCorr
open GlobalTheory.Hk3 GlobalTheory.LFun
variable {D : D7}
namespace GlobalTheory.SplitCorr
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hW : IsWeilDatumO ψ S T χS χT om) (hs : Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) (w.under (𝓞 D.host.F)))
    (hc : Formalism.DivisionValues.conjPl w ≠ w) (hS : UnrPl w χS) (hT : UnrPl w χT) (hS' : UnrPl (Formalism.DivisionValues.conjPl w) χS)
    (hT' : UnrPl (Formalism.DivisionValues.conjPl w) χT) {t : ℕ} (hr : S.rank = T.rank + t) :
    VacFix ψ om w ∧ (∀ V : HSp D, ∀ k ≤ V.rank, IsLab V w (dualLab (splitLab V.rank k))) ∧ ∀ k ≤ S.rank,
      Match ψ om w (dualC (Finsupp.single (dualLab (splitLab S.rank k)) 1))
        (∑ j ∈ Finset.range (T.rank + 1), Finsupp.single (dualLab (splitLab T.rank j))
          (if j ≤ k then (Ideal.absNorm w.asIdeal : ℂ) ^ ((T.rank - j) * (k - j)) *
            (Formalism.L2.Col.gaussBin (Ideal.absNorm w.asIdeal) t (k - j) : ℂ) *
            ((val (F := D.host.F) χT w : ℂ)⁻¹ * (Real.sqrt (Ideal.absNorm w.asIdeal) : ℂ) ^ T.rank)⁻¹ ^ k *
            ((val (F := D.host.F) χS w : ℂ)⁻¹ * (Real.sqrt (Ideal.absNorm w.asIdeal) : ℂ) ^ S.rank) ^ j else 0)) := by
  obtain ⟨e₀, he₀⟩ := GlobalTheory.Hk3.SplitMatch.exists_isIdemAt hc
  obtain ⟨e, ϖ, x, he, h1, h2, hx, hval⟩ :=
    GlobalTheory.SplitUnifIdele.value_eq_val D _ w rfl hs χS (unrAt_of_unrPl he₀ hS)
  have hfix := (GlobalTheory.Hk3.SplitMatch.match_split ψ S T χS χT om w hW hc hS hT).1
  refine ⟨hfix, fun V k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨_, R, _, -, -, a, -⟩ := GlobalTheory.Hk3.SplitMatch.exists_data he h1 h2 V
    exact ⟨_, a k hk⟩
  have hcc := GlobalTheory.Hk3.ConjMatch.conj_conj w
  have he' : Formalism.L2.NTheta.IsIdemAt (cA D e) (Formalism.DivisionValues.conjPl w) :=
    (GlobalTheory.IdemSupport.supported_group_and_prime_idempotents S).2.2.2 w _ e he (GlobalTheory.GoodPrimes.isConjPl_iff.2 rfl)
  have h1' : Formalism.DivisionValues.cO D.host.E ϖ ∈ (Formalism.DivisionValues.conjPl w).asIdeal := Ideal.mem_map_of_mem _ h1
  have h2' : Formalism.DivisionValues.cO D.host.E ϖ ∉ (Formalism.DivisionValues.conjPl w).asIdeal ^ 2 := fun h => h2 (by
    rw [show (Formalism.DivisionValues.conjPl w).asIdeal = w.asIdeal.map (Formalism.DivisionValues.cO D.host.E) from rfl, ← Ideal.map_pow,
      Ideal.mem_map_of_equiv] at h
    obtain ⟨y, hy, e⟩ := h
    rwa [← (Formalism.DivisionValues.cO D.host.E).injective e])
  have hx' : ((Units.map (cA D).toMonoidHom x : (AE D)ˣ) : AE D) =
      cA D e * incA D ((Formalism.DivisionValues.cO D.host.E ϖ : 𝓞 D.host.E) : D.host.E) + (1 - cA D e) := by
    show cA D (x : AE D) = _
    rw [hx, RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one]
    rfl
  have hM := ((GlobalTheory.Hk3.SplitMatch.match_split ψ S T χS χT om _ hW (by rw [hcc]; exact hc.symm) hS' hT').2
    _ _ _ t he' h1' h2' hx').2 hr k hk
  rw [((GlobalTheory.Hk3.ConjMatch.match_conj ψ S T χS χT om w hW).2 hfix).2, GlobalTheory.Hk3.SplitMatch.dualC_splitC,
    chi_conj hW.resS, chi_conj hW.resT, Circle.coe_inv, Circle.coe_inv, hval χS (unrAt_of_unrPl he hS),
    hval χT (unrAt_of_unrPl he hT), absNorm_conjPl] at hM
  rwa [show dualC (Finsupp.single (splitLab S.rank k) 1) = Finsupp.single (dualLab (splitLab S.rank k)) 1 from
    Finsupp.mapDomain_single] at hM
end GlobalTheory.SplitCorr
