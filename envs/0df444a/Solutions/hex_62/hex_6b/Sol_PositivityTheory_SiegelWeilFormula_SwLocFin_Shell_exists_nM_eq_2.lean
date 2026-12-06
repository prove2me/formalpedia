-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.exists_nM_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:48:00.980171+00:00
-- url     : https://prove2.me/submissions/8e7babe8-e6bf-49c0-8f3f-c61fcb1d8a8c

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2d.hex_82.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_le_nM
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
theorem _root_.solution {p q : ℕ} (x : Fin p → Fin q → Fv F v ⊗[F] E) (hx : 0 < nM v x) :
    ∃ i j, nA v (x i j) = nM v x := by
  classical
  have hne : (Finset.univ : Finset (Fin p × Fin q)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    have : nM v x ≤ 0 := (nM_le_iff le_rfl).2 fun i j => (h.false (i, j)).elim
    linarith
  obtain ⟨⟨i, j⟩, -, hm⟩ := Finset.exists_max_image Finset.univ (fun ij : Fin p × Fin q => nA v (x ij.1 ij.2)) hne
  refine ⟨i, j, le_antisymm (nA_le_nM x i j) ?_⟩
  exact (nM_le_iff (nA_nonneg _)).2 fun i' j' => hm (i', j') (Finset.mem_univ _)
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
