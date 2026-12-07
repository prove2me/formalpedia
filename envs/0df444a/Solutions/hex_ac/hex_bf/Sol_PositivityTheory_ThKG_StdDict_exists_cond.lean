-- Prove2me | solution 1 for PositivityTheory.ThKG.StdDict.exists_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:16.617518+00:00
-- url     : https://prove2.me/submissions/eb34900a-070b-4ff9-85c4-6761c5c6d130

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_df.hex_4b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_LmOfLinBar
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_52.hex_fd.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_VacuumImageIntertwiner
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_PsiNontriv_isStd_fin_rat
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_bd.hex_54.Thm_GlobalTheory_SplitUnram_mem_adelicIdeal_codiff_iff
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_a3.hex_e1.Thm_GlobalTheory_StdDual_mem_adelicIdeal_codiff_iff
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.StdDict
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK PositivityTheory.ThK.SplitDict
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
  {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKG.StdDict
theorem _root_.solution (hψ : IsStd ψ) (v : Pl F) : ∃ δ : (Fv F v)ˣ, ∀ x : Fv F v,
    (∀ y ∈ v.adicCompletionIntegers F, psiLoc ψ v (x * y) = 1) ↔ δ.1 * x ∈ v.adicCompletionIntegers F := by
  have e : ∀ (α : Af F) (x : Fv F v), α * singleFin v x = singleFin v (x * α v) := fun α x => by
    apply af_ext
    intro u
    by_cases hu : u = v
    · subst hu
      rw [map_mul, evalV_singleFin_self, evalV_singleFin_self, mul_comm]
      rfl
    · rw [map_mul, evalV_singleFin_ne hu, evalV_singleFin_ne hu, mul_zero]
  have s1 : ∀ x : Fv F v, singleFin v x v = x := fun x => evalV_singleFin_self v x
  have s0 : ∀ (x : Fv F v) u, u ≠ v → singleFin v x u = 0 := fun x u hu => evalV_singleFin_ne hu x
  have h1 : ∀ x : Fv F v, (∀ y ∈ v.adicCompletionIntegers F, psiLoc ψ v (x * y) = 1) ↔
      x ∈ GlobalTheory.Idele.localIdeal v (GlobalTheory.StdDual.codiff F) := fun x => by
    have := GlobalTheory.SplitUnram.mem_adelicIdeal_codiff_iff hψ.1 (GlobalTheory.PsiNontriv.isStd_fin_rat hψ) (singleFin v x)
    refine ⟨fun H => ?_, fun H y hy => ?_⟩
    · have h2 := this.2 (fun α hα => by rw [e]; exact H _ (hα v)) v
      rwa [s1] at h2
    · have h2 := this.1 (fun u => by
        by_cases hu : u = v
        · subst hu; rw [s1]; exact H
        · rw [s0 x u hu]; exact zero_mem _) (singleFin v y) (fun u => by
        by_cases hu : u = v
        · subst hu; rw [s1]; exact hy
        · rw [s0 y u hu]; exact zero_mem _)
      rwa [e, s1] at h2
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hx : Valued.v (algebraMap F (Fv F v) (π ^ FractionalIdeal.count F v (GlobalTheory.StdDual.codiff F))) =
      WithZero.exp (-FractionalIdeal.count F v (GlobalTheory.StdDual.codiff F)) := by
    rw [GlobalTheory.Idele.valued_algebraMap, map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  have hne : algebraMap F (Fv F v) (π ^ FractionalIdeal.count F v (GlobalTheory.StdDual.codiff F)) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  refine ⟨(Units.mk0 _ hne)⁻¹, fun x => ?_⟩
  rw [h1, GlobalTheory.Idele.mem_localIdeal_iff GlobalTheory.StdDual.codiff_ne_zero, HeightOneSpectrum.mem_adicCompletionIntegers,
    Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀, hx, inv_mul_le_one₀ WithZero.exp_pos]
end PositivityTheory.ThKG.StdDict
