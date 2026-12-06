-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.exists_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:48:21.295414+00:00
-- url     : https://prove2.me/submissions/01b5f5c9-2e5a-45cb-9f9c-5e085804d37c

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_85.hex_49.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_trPair_eq
import Theorems.hex_59.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_nA_trace_le
import Theorems.hex_21.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_exists_nM_cs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4f.hex_d8.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_mul
import Theorems.hex_ea.hex_2b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_trace_le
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
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (T : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :
    ∃ C, 0 ≤ C ∧ ∀ x b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E),
      ‖trPair (Fv F v) T (cs σ x * b * x)‖ ≤ C * nM v x ^ 2 * nM v b := by
  obtain ⟨Cm, hCm, hm⟩ := exists_nM_mul (E := E) v n n n
  obtain ⟨Cs, hCs, hs⟩ := exists_nM_cs v σ n n
  obtain ⟨Ct, hCt, ht⟩ := exists_trace_le v (E := E)
  have hc2 : 0 ≤ ‖algebraMap F (Fv F v) (1 / 2)‖ := norm_nonneg _
  have hT := nM_nonneg (v := v) T
  refine ⟨‖algebraMap F (Fv F v) (1 / 2)‖ * Ct * Cm * nM v T * (Cm * Cm * Cs),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc2 hCt) hCm) hT) (by positivity), fun x b => ?_⟩
  have ha := nM_nonneg (v := v) x
  have hb := nM_nonneg (v := v) b
  have q1 : nM v (cs σ x * b) ≤ Cm * (Cs * nM v x) * nM v b :=
    (hm _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs x) hCm) hb)
  have q2 : nM v (cs σ x * b * x) ≤ Cm * (Cm * (Cs * nM v x) * nM v b) * nM v x :=
    (hm _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q1 hCm) ha)
  have e1 := ht (Matrix.trace (T * (cs σ x * b * x)))
  have e2 := nA_trace_le (v := v) (T * (cs σ x * b * x))
  have e3 := hm T (cs σ x * b * x)
  rw [trPair_eq, norm_mul]
  generalize ‖Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (Matrix.trace (T * (cs σ x * b * x)))‖ = tt at *
  generalize nA v (Matrix.trace (T * (cs σ x * b * x))) = ta at *
  generalize nM v (T * (cs σ x * b * x)) = tm at *
  generalize nM v (cs σ x * b * x) = tq at *
  generalize nM v (cs σ x * b) = tb at *
  generalize nM v x = a at *
  generalize nM v b = β at *
  generalize nM v T = τ at *
  generalize ‖algebraMap F (Fv F v) (1 / 2)‖ = c2 at *
  have k1 : tt ≤ Ct * (Cm * τ * tq) := e1.trans (mul_le_mul_of_nonneg_left (e2.trans e3) hCt)
  have k2 : Cm * τ * tq ≤ Cm * τ * (Cm * (Cm * (Cs * a) * β) * a) := mul_le_mul_of_nonneg_left q2 (by positivity)
  have k3 : tt ≤ Ct * (Cm * τ * (Cm * (Cm * (Cs * a) * β) * a)) := k1.trans (mul_le_mul_of_nonneg_left k2 hCt)
  calc c2 * tt ≤ c2 * (Ct * (Cm * τ * (Cm * (Cm * (Cs * a) * β) * a))) := mul_le_mul_of_nonneg_left k3 hc2
    _ = c2 * Ct * Cm * τ * (Cm * Cm * Cs) * a ^ 2 * β := by ring
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
