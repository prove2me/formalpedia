-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth.exists_entry_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:31:43.114781+00:00
-- url     : https://prove2.me/submissions/f615829f-3a33-4182-95e4-5169e22aa420

import Definitions.hex_6a.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ContinuousLatticeNorm
import Definitions.hex_6a.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ExistsLatticeNormGePow
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_36.hex_10.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_nonneg
import Theorems.hex_8d.hex_59.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open PositivityTheory.SiegelWeilFormula.SwLocFin
open scoped TensorProduct Matrix ENNReal NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
theorem _root_.solution {p q : ℕ} (x : Fin p → Fin q → Fv F v ⊗[F] E) (hx : 0 < nM v x) :
    ∃ i j, nM v x ≤ nA v (x i j) := by
  rcases (Finset.univ : Finset (Fin p × Fin q)).eq_empty_or_nonempty with he | hne
  · exfalso
    have : nM v x ≤ 0 := (nM_le_iff le_rfl).2 fun i j =>
      absurd (Finset.mem_univ (i, j)) (by rw [he]; exact Finset.notMem_empty _)
    linarith
  · obtain ⟨⟨i, j⟩, -, hmax⟩ := Finset.exists_max_image _ (fun ij : Fin p × Fin q => nA v (x ij.1 ij.2)) hne
    exact ⟨i, j, (nM_le_iff (nA_nonneg _)).2 fun i' j' => hmax (i', j') (Finset.mem_univ _)⟩
end PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
