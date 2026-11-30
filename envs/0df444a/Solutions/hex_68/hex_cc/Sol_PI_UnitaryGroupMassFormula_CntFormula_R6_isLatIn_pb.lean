-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.isLatIn_pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:41.836918+00:00
-- url     : https://prove2.me/submissions/d1e092bc-4311-4934-82af-1b5b66976fb4

import Mathlib
import Definitions.hex_ed.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NormMMOfJD
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_c7.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanDecompositionExists
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution (x : ι → V) (𝔞 : ι → FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hne : ∀ i, 𝔞 i ≠ 0) :
    Formalism.L2.SG.Pf.Cnt.IsLatIn (Submodule.span K (Set.range x)) (pbLat x 𝔞) := by
  refine ⟨?_, ?_⟩
  ·
    have hden : ∀ i, ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ c ∈ 𝔞 i, ∃ o : 𝓞 K, (o : K) = (d : K) * c := by
      intro i
      obtain ⟨d, hd, hdi⟩ := (𝔞 i).isFractional
      refine ⟨d, nonZeroDivisors.ne_zero hd, fun c hc => ?_⟩
      obtain ⟨o, ho⟩ := hdi c hc
      exact ⟨o, by rw [← Algebra.smul_def]; exact ho⟩
    choose d hd0 hd using hden
    set N : Submodule (𝓞 K) V := Submodule.span (𝓞 K) (Set.range fun i => ((d i : K))⁻¹ • x i)
    have hNfg : N.FG := Submodule.fg_span (Set.finite_range _)
    have hle : pbLat x 𝔞 ≤ N := by
      refine Submodule.span_le.mpr ?_
      rintro v ⟨i, c, hc, rfl⟩
      obtain ⟨o, ho⟩ := hd i c hc
      have hdi : ((d i : K)) ≠ 0 := by exact_mod_cast hd0 i
      have : c • x i = o • (((d i : K))⁻¹ • x i) := by
        rw [← algebraMap_smul K o, smul_smul]
        show c • x i = ((o : K) * ((d i : K))⁻¹) • x i
        rw [ho, mul_comm (d i : K), mul_assoc, mul_inv_cancel₀ hdi, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    haveI : IsNoetherian (𝓞 K) N := isNoetherian_of_fg_of_noetherian N hNfg
    have hfg := IsNoetherian.noetherian ((pbLat x 𝔞).comap N.subtype)
    have hmap := hfg.map N.subtype
    rwa [Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hle)] at hmap
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      have hle' : pbLat x 𝔞 ≤ (Submodule.span K (Set.range x)).restrictScalars (𝓞 K) := by
        refine Submodule.span_le.mpr ?_
        rintro w ⟨i, c, hc, rfl⟩
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
      exact hle' hv
    · rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hb => hne i (FractionalIdeal.coeToSubmodule_eq_bot.mp hb))
      have hm : c • x i ∈ pbLat x 𝔞 := Submodule.subset_span ⟨i, c, hc, rfl⟩
      have : x i = c⁻¹ • (c • x i) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hm)
end PI.UnitaryGroupMassFormula.CntFormula.R6
