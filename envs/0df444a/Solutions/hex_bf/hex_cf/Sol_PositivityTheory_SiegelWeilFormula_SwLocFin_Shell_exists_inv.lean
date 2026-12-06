-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:42:54.879902+00:00
-- url     : https://prove2.me/submissions/e4980cea-a345-4d5b-9223-f83126333950

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_63.hex_bb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_mul_le_half_of_small
import Theorems.hex_23.hex_79.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_isUnit_det
import Theorems.hex_4f.hex_d8.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_mul
import Theorems.hex_1e.hex_ea.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_add_le
import Theorems.hex_59.hex_9a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_neg
import Theorems.hex_78.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_nonneg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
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
theorem solution (n : ℕ) : ∃ r > 0, ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x ≤ r →
    ∃ x' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), (1 + x) * (1 + x') = 1 ∧ (1 + x') * (1 + x) = 1 ∧
      nM v x' ≤ nM v x := by
  obtain ⟨r₀, hr₀, hdet⟩ := exists_isUnit_det (E := E) v n
  obtain ⟨Cm, hCm, hm⟩ := exists_nM_mul (E := E) v n n n
  refine ⟨min r₀ (1 / (2 * (Cm + 1))), by positivity, fun x hx => ?_⟩
  have hu := hdet x (hx.trans (min_le_left _ _))
  have hsm : Cm * nM v x ≤ 1 / 2 := mul_le_half_of_small hCm (hx.trans (min_le_right _ _)) (nM_nonneg x)
  obtain ⟨x', hx'⟩ : ∃ x' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), x' = (1 + x)⁻¹ - 1 := ⟨_, rfl⟩
  have h1 : (1 + x) * (1 + x') = 1 := by rw [hx', add_sub_cancel, Matrix.mul_nonsing_inv _ hu]
  have h1' : (1 + x') * (1 + x) = 1 := by rw [hx', add_sub_cancel, Matrix.nonsing_inv_mul _ hu]
  refine ⟨x', h1, h1', ?_⟩
  clear hx'
  have h3 : x' + (x + x * x') = 0 := by
    have h5 := h1
    simp only [add_mul, one_mul, mul_add, mul_one] at h5
    rw [add_assoc] at h5
    have h6 := add_eq_left.1 h5
    rw [← h6]; abel
  have h7 : x' = -(x + x * x') := eq_neg_of_add_eq_zero_left h3
  have h4 : nM v x' = nM v (x + x * x') := by
    conv_lhs => rw [h7]
    exact nMm_neg _
  have e1 : nM v (x + x * x') ≤ max (nM v x) (nM v (x * x')) := nMm_add_le x (x * x')
  have e2 : nM v (x * x') ≤ Cm * nM v x * nM v x' := hm x x'
  have hle : nM v x' ≤ max (nM v x) (Cm * nM v x * nM v x') :=
    h4.le.trans (e1.trans (max_le_max le_rfl e2))
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < nM v x' := lt_of_le_of_lt (nM_nonneg x) hlt
  rcases le_max_iff.1 hle with h | h
  · linarith
  · have : Cm * nM v x * nM v x' ≤ 1 / 2 * nM v x' := mul_le_mul_of_nonneg_right hsm hpos.le
    linarith
