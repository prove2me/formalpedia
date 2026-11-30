-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BoxF.exists_nat_Af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:30.436185+00:00
-- url     : https://prove2.me/submissions/eb700062-1b60-4955-bd97-39830e90cbc9

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
import Theorems.hex_21.hex_98.Thm_GlobalTheory_CompanionTheory_SW_BoxF_exists_nat_v
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BoxF
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.BoxF
theorem _root_.solution (y : Af F) : ∃ N : ℕ, 0 < N ∧ y ∈ intS (F := F) N := by
  classical
  have hfin : {v | ¬ evalV F v y ∈ (v.adicCompletionIntegers F : Set (Fv F v))}.Finite :=
    Filter.eventually_cofinite.1 y.2
  choose f hf0 hf using fun v => exists_nat_v (F := F) v (evalV F v y)
  refine ⟨∏ v ∈ hfin.toFinset, f v, Finset.prod_pos fun v _ => hf0 v, fun v => ?_⟩
  by_cases hv : v ∈ hfin.toFinset
  · rw [← Finset.mul_prod_erase _ _ hv, Nat.cast_mul, mul_comm ((f v : Fv F v)), mul_assoc]
    exact mul_mem (natCast_mem _ _) (hf v)
  · have h1 : evalV F v y ∈ v.adicCompletionIntegers F := by
      by_contra h
      exact hv (hfin.mem_toFinset.2 h)
    exact mul_mem (natCast_mem _ _) h1
end GlobalTheory.CompanionTheory.SW.BoxF
