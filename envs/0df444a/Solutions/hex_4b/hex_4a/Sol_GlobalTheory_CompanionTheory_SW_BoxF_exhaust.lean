-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BoxF.exhaust
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:52:38.438514+00:00
-- url     : https://prove2.me/submissions/2bd4d888-14af-47cc-960d-62ced8702094

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
import Theorems.hex_8f.hex_6e.Thm_GlobalTheory_CompanionTheory_SW_BoxF_cont_size
import Theorems.hex_49.hex_6d.Thm_GlobalTheory_CompanionTheory_SW_BoxF_intT_open
import Theorems.hex_02.hex_2e.Thm_GlobalTheory_CompanionTheory_SW_BoxF_mem_box_iff
import Theorems.hex_dd.hex_c5.Thm_GlobalTheory_CompanionTheory_SW_BoxF_exists_intT
import Theorems.hex_a3.hex_8d.Thm_GlobalTheory_CompanionTheory_SW_BoxF_intT_mono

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}
namespace GlobalTheory.CompanionTheory.SW.BoxF
theorem _root_.solution (C : Set (Fin n → Fin M → AF F ⊗[F] E)) (hC : IsCompact C) :
    ∃ (N : ℕ) (r : ℝ), 0 < N ∧ 0 < r ∧ C ⊆ box b N r := by
  obtain ⟨⟨N, hN⟩, hNC⟩ := hC.elim_directed_cover
    (fun N : {N : ℕ // 0 < N} => intT (n := n) (M := M) b N.1)
    (fun N => intT_open b N.1)
    (fun X _ => by
      obtain ⟨N, hN, hX⟩ := exists_intT b X
      exact Set.mem_iUnion.2 ⟨⟨N, hN⟩, hX⟩)
    (fun N N' => ⟨⟨N.1 * N'.1, Nat.mul_pos N.2 N'.2⟩, intT_mono b (Nat.dvd_mul_right _ _),
      intT_mono b (Nat.dvd_mul_left _ _)⟩)
  obtain ⟨B, hB⟩ := (hC.image (cont_size (n := n) (M := M) b)).bddAbove
  refine ⟨N, max B 1, hN, lt_of_lt_of_le one_pos (le_max_right _ _), fun X hX => ?_⟩
  exact (mem_box_iff b N _ X).2 ⟨hNC hX, (hB ⟨X, hX, rfl⟩).trans (le_max_left _ _)⟩
end GlobalTheory.CompanionTheory.SW.BoxF
