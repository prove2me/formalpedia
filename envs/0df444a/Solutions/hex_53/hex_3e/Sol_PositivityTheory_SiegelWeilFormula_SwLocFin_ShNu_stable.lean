-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:53:48.204487+00:00
-- url     : https://prove2.me/submissions/e11d158d-c2f4-439e-b049-c37dc2eef5d9

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_99.hex_9a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_ballV_subset
import Theorems.hex_be.hex_f5.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_bound_nV
import Theorems.hex_fc.hex_84.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_mulVec
import Theorems.hex_e2.hex_57.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nV_nonneg
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
variable {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {L : AddSubgroup (Fin n → Fv F v ⊗[F] E)} (hL : IsCO L) :
    ∃ r > 0, ∀ d : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v d ≤ r → ∀ y ∈ L,
      ((1 : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) + d).mulVec y ∈ L := by
  obtain ⟨ε, hε, hεL⟩ := exists_ballV_subset (v := v) (U := (L : Set (Fin n → Fv F v ⊗[F] E)))
    (hL.1.mem_nhds L.zero_mem)
  obtain ⟨ρ, hρ⟩ := exists_bound_nV (v := v) hL.2
  obtain ⟨C, hC0, hC⟩ := exists_nM_mulVec v (E := E) n n
  set ρ' := max ρ 0 with hρ'
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  refine ⟨ε / (C * ρ' + 1), by positivity, fun g hg y hy => ?_⟩
  have hy' : nV v y ≤ ρ' := (hρ y hy).trans (le_max_left _ _)
  have hsmall : nV v (g.mulVec y) ≤ ε := by
    calc nV v (g.mulVec y) ≤ C * nM v g * nV v y := hC _ _
      _ ≤ C * (ε / (C * ρ' + 1)) * ρ' :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg hC0) hy' (nV_nonneg _) (by positivity)
      _ = ε * (C * ρ' / (C * ρ' + 1)) := by ring
      _ ≤ ε := mul_le_of_le_one_right hε.le (div_le_one_of_le₀ (by linarith) (by positivity))
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  exact L.add_mem hy (hεL hsmall)
end PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
