-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.exists_normPres
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:53.657178+00:00
-- url     : https://prove2.me/submissions/a9ced3ae-c53a-4269-b532-4c4954f604b1

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_06.hex_7e.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_exists_nM_pert
import Theorems.hex_45.hex_25.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_expand
import Theorems.hex_63.hex_bb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_mul_le_half_of_small
import Theorems.hex_56.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_add_eq_of_lt
import Theorems.hex_a3.hex_c3.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_eq_zero
import Theorems.hex_78.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_nonneg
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
variable (v)
theorem solution (σ : E →ₐ[F] E) (n : ℕ) : ∃ r > 0, ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E),
    nM v x ≤ r → ∀ b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v (cs σ (1 + x) * b * (1 + x)) = nM v b := by
  obtain ⟨C, hC, h⟩ := exists_nM_pert v σ n
  refine ⟨min 1 (1 / (2 * (C + 1))), by positivity, fun x hx b => ?_⟩
  have hx1 : nM v x ≤ 1 := hx.trans (min_le_left _ _)
  have hsm : C * nM v x ≤ 1 / 2 := mul_le_half_of_small hC (hx.trans (min_le_right _ _)) (nM_nonneg x)
  refine (congrArg (nM v) ((expand b x).trans (add_assoc _ _ _))).trans ?_
  rcases (nM_nonneg (v := v) b).lt_or_eq with hb | hb
  · apply nM_add_eq_of_lt
    refine (h x b hx1).trans_lt ?_
    have : C * nM v x * nM v b ≤ 1 / 2 * nM v b := mul_le_mul_of_nonneg_right hsm hb.le
    linarith
  · have : b = 0 := nM_eq_zero.1 hb.symm
    subst this; simp
