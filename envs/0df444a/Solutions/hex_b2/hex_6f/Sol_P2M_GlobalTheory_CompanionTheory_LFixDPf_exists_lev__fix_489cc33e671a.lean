-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_LFixDPf_exists_lev__fix_489cc33e671a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:07:41.645068+00:00
-- url     : https://prove2.me/submissions/7c8d13c8-b303-41a4-a196-7c09d7d74a30

import Mathlib
import Definitions.hex_c1.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_WeightExtensions_WeightExtensionExistence_WeightExD
import Definitions.hex_fb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveInvTranspose
import Definitions.hex_09.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_GlobFix
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConjOfNotMem
import Theorems.hex_65.hex_9c.Thm_GlobalTheory_CompanionTheory_LFixDPf_exists_global_fix
import Theorems.hex_1d.hex_c0.Thm_GlobalTheory_CompanionTheory_LFixDPf_exists_fixed_conj
import Theorems.hex_6c.hex_3b.Thm_GlobalTheory_CompanionTheory_LFixDPf_isCompact_comap_thAt
import Theorems.hex_b5.hex_16.Thm_GlobalTheory_CompanionTheory_LFixDPf_Kfam_of_mem
import Theorems.hex_06.hex_18.Thm_GlobalTheory_CompanionTheory_LFixDPf_Kfam_of_notMem
import Theorems.hex_49.hex_c3.Thm_GlobalTheory_CompanionTheory_LFixDPf_exists_conj_of_notMem
import Theorems.hex_c2.hex_b0.Thm_GlobalTheory_CompanionTheory_LFixDPf_Mlev_compact
import Theorems.hex_98.hex_f8.Thm_GlobalTheory_CompanionTheory_LFixDPf_fixed_of_comp
import Theorems.hex_2c.hex_da.Thm_GlobalTheory_CompanionTheory_LFixDPf_Kfam_eq_of_notMem
import Theorems.hex_f8.hex_79.Thm_P2M_GlobalTheory_CompanionTheory_LFixDPf_lev__le_be7fb37ada91
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_fe.hex_d4.Thm_GlobalTheory_BcSpehCompare_hasSat_iff
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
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
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.Bc.ArchbcB.B
open PositivityTheory.Rg.BcB.Desc PositivityTheory.AutomorphicGaloisHodgeTate.D
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FrE PositivityTheory.Rg.BcB.F.FrE.FrameLocalData
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFixDPf
attribute [local instance] borelG borelF borelA borelH GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.SplitPts GlobalTheory.CompanionTheory.CompConjPlace GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorLiftConclusion GlobalTheory.ConjPairLoc GlobalTheory.CuspRep.ParLaws
open PositivityTheory.Rg.BcB.F.F5.Bo
namespace GlobalTheory.CompanionTheory.LFixDPf
theorem _root_.solution (π : CuspSub E n) (hd : GlobalTheory.ContraPair.DualIsConj π) {Sec : Set (Pl E)} {d : LocData E n}
    {τ : ∀ w : Pl E, SmIrr (GLw n w)} (hSec : IsSection Sec) (ok₀ : d.Ok) (T₀ : d.T = ∅) (B₀ : d.Bad = ∅)
    (good : ∀ w ∈ Sec, w ∉ d.S₀ → ∃ B, (CG.mk π).HasSat w B) (hτ : ∀ w, π.IsLocComp w (τ w))
    (τ_fix : ∀ w ∈ d.S₀, ∃ y ∈ fixed (τ w).ρ (d.K' w), y ≠ 0) :
    ∃ ψ ∈ π.V, ψ ≠ 0 ∧ ∀ k ∈ lev₁ Sec d n, finRep E n k ψ = ψ := by
  have hy : ∀ u ∈ Sec, ∃ y ∈ fixed (τ u).ρ (Mlev d u), y ≠ 0 := by
    intro u hu
    by_cases hs : u ∈ d.S₀
    · rw [Mlev, if_pos hs]
      exact τ_fix u hs
    · obtain ⟨B, hB⟩ := good u hu hs
      rw [Mlev, if_neg hs]
      exact (Submodule.ne_bot_iff _).1 ((GlobalTheory.BcSpehCompare.hasSat_iff (hτ u) B).1 hB).1
  have hc : ∀ w, IsCompact (Kfam Sec d w : Set (GLw n w)) := by
    intro w
    by_cases hw : w ∈ Sec
    · rw [Kfam_of_mem d hw]
      exact (Mlev_compact ok₀ w).1
    · obtain ⟨u, -, -, rfl, e⟩ := exists_conj_of_notMem hSec hw
      rw [Kfam_of_notMem d hw e]
      exact isCompact_comap_thAt u _ (Mlev_compact ok₀ u).1 (Mlev_compact ok₀ u).2
  have hv : ∀ w, ∃ φ : π.V, φ ≠ 0 ∧ φ ∈ fixed (π.locRep w) (Kfam Sec d w) := by
    intro w
    by_cases hw : w ∈ Sec
    · obtain ⟨y, h1, h2⟩ := hy w hw
      rw [Kfam_of_mem d hw]
      exact fixed_of_comp (hτ w) _ h1 h2
    · obtain ⟨u, hu, -, rfl, e⟩ := exists_conj_of_notMem hSec hw
      obtain ⟨y, h1, h2⟩ := hy u hu
      rw [Kfam_of_notMem d hw e]
      exact exists_fixed_conj π hd (hτ u) _ h1 h2
  have hfin : (↑(d.S₀ ∪ d.S₀.image (conjSrc (conjE E))) : Set (Pl E)).Finite := Finset.finite_toSet _
  have hcof : ∀ᶠ w in Filter.cofinite, Kfam Sec d w = GlobalTheory.LFun.KGL w n := by
    filter_upwards [hfin.compl_mem_cofinite] with w hw
    have hw' : w ∉ d.S₀ ∪ d.S₀.image (conjSrc (conjE E)) := fun h => hw (Finset.mem_coe.2 h)
    refine Kfam_eq_of_notMem hSec (fun h => hw' (Finset.mem_union_left _ h)) fun h => hw' (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.2 ⟨_, h, conjSrc_conjSrc_cm w⟩
  obtain ⟨ψ, h1, h2, h3⟩ := exists_global_fix π _ hc hv hcof
  exact ⟨ψ, h1, h2, fun k hk => h3 k (lev₁_le hSec ok₀ T₀ B₀ hk)⟩
end GlobalTheory.CompanionTheory.LFixDPf
