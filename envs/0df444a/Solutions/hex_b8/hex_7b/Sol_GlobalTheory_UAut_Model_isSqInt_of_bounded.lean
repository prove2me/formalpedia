-- Prove2me | solution 1 for GlobalTheory.UAut.Model.isSqInt_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:21:07.127519+00:00
-- url     : https://prove2.me/submissions/aec3bd1f-8ee2-42ea-b675-0276c18727f9

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_32.hex_bf.Thm_GlobalTheory_SiegelSet_exists_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ContDiff
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.UAut.Model
theorem _root_.solution (hP : GlobalTheory.Published.SiegelSetUnitary) (h : IsCMExt F E σ) (hJ : IsHermND σ J)
    [Countable (ratPts σ J)] {φ : GAd σ J → ℂ} (hc : Continuous φ) {M : ℝ} (hM : ∀ g, ‖φ g‖ ≤ M) : IsSqInt σ J φ := by
  intro μ 𝓕 h1 h2
  obtain ⟨S, hS, hcov, -, hμ, -⟩ := exists_cover hP h hJ
  have hle : μ 𝓕 ≤ μ S := by
    rw [h2.measure_eq_tsum S]
    refine le_trans (measure_mono fun g hg => ?_) (measure_iUnion_le _)
    obtain ⟨γ, hγ, s, hs, rfl⟩ := hcov g
    exact Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, ⟨s, hs, rfl⟩, hg⟩
  refine Measure.integrableOn_of_bounded (M := M ^ 2) (hle.trans_lt (hμ μ h1)).ne
    (hc.norm.pow 2).aestronglyMeasurable (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM g) 2
end GlobalTheory.UAut.Model
