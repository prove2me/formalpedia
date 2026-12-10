-- Prove2me | solution 1 for GlobalTheory.BotMatch.exists_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:47:41.678611+00:00
-- url     : https://prove2.me/submissions/e95947c4-e984-49bb-b063-4a16e7c48b68

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzEqPureTensorOfFiniteSlicesStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergStableRelationOfVacuaStatement
import Definitions.hex_d1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerFixedFunctionsProportionalOfSelfDualStatement
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRoute
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemScLatOfMem
import Definitions.hex_e9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatPtLeClosureAndSelfDual
import Definitions.hex_45.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewGramInrInl
import Definitions.hex_8f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartAlgebraMapLiftV
import Definitions.hex_84.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxGraphGraphHeis
import Definitions.hex_4b.hex_a7.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotPure
import Theorems.hex_ba.hex_66.Thm_GlobalTheory_BotMatch_isHalf_m
import Theorems.hex_af.hex_9b.Thm_GlobalTheory_BotMatch_genP_subset
import Theorems.hex_27.hex_34.Thm_GlobalTheory_BotMatch_localLattice_le_closure_generators
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_BotMatch_mem_localLattice_iff_forall_addChar_eq_one
import Theorems.hex_a0.hex_42.Thm_GlobalTheory_BotMatch_thM_rho
import Theorems.hex_f7.hex_e7.Thm_GlobalTheory_BotMatch_vac_acts
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_80.hex_8e.Thm_GlobalTheory_BigDat_schr_eq_of_acts
import Theorems.hex_67.hex_63.Thm_GlobalTheory_BigDat_schr_slice
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_28.hex_31.Thm_GlobalTheory_HeisSchA_rho_mem_schA
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b6.hex_0c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SchwartzBruhatMixedFamilies_MixExpansion_std
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_c4.Thm_GlobalTheory_LatBound_locCo_latAtV_bounded
import Theorems.hex_fb.hex_6b.Thm_GlobalTheory_LatVac_DualLoc_map_selfDual
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_d7.Thm_GlobalTheory_PsiNontriv_psiAt_ne_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d2.hex_70.Thm_GlobalTheory_T_adelicSchwartz_eq_pureTensor_of_finite_slices
import Theorems.hex_42.hex_eb.Thm_GlobalTheory_T_schroedinger_fixed_functions_proportional_of_selfDual
import Theorems.hex_16.hex_1d.Thm_GlobalTheory_VacAny_continuous_psiV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
open GlobalTheory.LatVac (liftV)
variable {D : D7} {S T : HSp D} {n k : ℕ} (m : Matrix (Fin n) (Fin k) (AE D) ≃ₗ[AE D] WO S T) (Λ : AddSubgroup (WO S T))
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {Xs : Spc D.host.F D.host.E n} {Ws : Spc D.host.F D.host.E k} (Mo : Model D.sp.cm.sig Xs Ws)
namespace GlobalTheory.BotMatch
theorem _root_.solution (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {Bs : Base D.host.F D.host.E}
    (hψ : IsStdChar D Bs.ψ (-1)) (hBs : Bs.IsGood D.sp.cm.sig) {r s r' s' : ℕ}
    (hX : Xs.IsHerm D.sp.cm.sig Bs r s) (hW : Ws.IsSkew D.sp.cm.sig Bs r' s') (hM : Mo.IsGood Bs.ψ)
    (hB : ∀ x y, sy Xs Ws x y = symplO S T (m x) (m y))
    (hle : ∀ v, ∀ u ∈ lattice₂ m (latA ΛS ΛT) v, u ∈ latAtV Xs Ws v)
    (hinj : ∀ Φ ∈ schA D.host.F _, ∀ Φ' ∈ schA D.host.F _, thM m Mo Bs.ψ Φ = thM m Mo Bs.ψ Φ' → Φ = Φ')
    {Φ : (Fin n × Fin k → AF D.host.F) → ℂ} (hΦ : Φ ∈ schA D.host.F _)
    (hv : IsLatVac (heisO Bs.ψ S T) (latA ΛS ΛT) (thM m Mo Bs.ψ Φ)) :
    ∃ f, Φ = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f Mo.vac := by
  have hstd := hBs.std
  refine GlobalTheory.T.adelicSchwartz_eq_pureTensor_of_finite_slices Mo.vac (fun v => (hM.vac v).2.1) hM.std Φ hΦ fun v y hy => ?_
  obtain ⟨c, hc0, hc⟩ := GlobalTheory.LatBound.locCo_latAtV_bounded Xs Ws v Mo.co hX.lat hW.lat
  obtain ⟨a, ha⟩ := GlobalTheory.T.schroedinger_fixed_functions_proportional_of_selfDual v (GlobalTheory.LatVac.psiAt Bs.ψ v) (GlobalTheory.VacAny.continuous_psiV hstd.1 v)
    (GlobalTheory.PsiNontriv.psiAt_ne_one Bs.ψ hstd v) (GlobalTheory.LatVac.locCo Mo.co v '' genP m (latA ΛS ΛT) v)
    ((lattice₂ m (latA ΛS ΛT) v).map (GlobalTheory.LatVac.locCo Mo.co v)) c
    (by rw [← AddMonoidHom.map_closure]; exact AddSubgroup.map_mono (localLattice_le_closure_generators m v)) hc0
    (GlobalTheory.LatVac.DualLoc.map_selfDual v Mo.co Bs.ψ _ (fun γ hγ => hγ.1) (mem_localLattice_iff_forall_addChar_eq_one m hS hT hψ _ hB v))
    (by rintro _ ⟨γ, hγ, rfl⟩; exact hc γ (hle v γ hγ)) (Mo.vac v)
    (fun ξ => Φ (y + fun k => GlobalTheory.LatVac.liftV v (ξ k)))
    (by
      rintro _ ⟨γ, hγ, rfl⟩
      exact GlobalTheory.BigDat.schr_eq_of_acts _ _ (genP_subset m _ v hγ).1 (hM.vac v).1
        (vac_acts m _ Mo hBs hX hW hM (hle v) γ hγ))
    (by
      rintro _ ⟨γ, hγ, rfl⟩
      refine GlobalTheory.BigDat.schr_slice _ _ (genP_subset m _ v hγ).1
        (hinj _ (GlobalTheory.HeisSchA.rho_mem_schA Mo Bs.ψ hstd γ Φ hΦ) _ hΦ ?_) hy
      rw [thM_rho m Mo hB]
      rcases hγ with ⟨γ', h, rfl⟩ | ⟨h, a, ha, hh⟩
      · rw [map_nsmul]; exact hv.1 _ h.2
      · exact hv.2 a ha _ h.2 ((isHalf_m m).2 hh)) (hM.vac v).2.1
  exact ⟨a, congrFun ha⟩
end GlobalTheory.BotMatch
