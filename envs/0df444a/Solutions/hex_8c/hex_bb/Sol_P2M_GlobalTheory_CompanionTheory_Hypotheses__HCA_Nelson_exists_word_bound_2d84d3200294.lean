-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_word_bound_2d84d3200294
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:06:56.233748+00:00
-- url     : https://prove2.me/submissions/a06c2fb0-a3ec-4815-9839-eb438e9395a5

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_OpTrace_finite_range
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}
private theorem list_bound_lemma (X : Fin d → Module.End ℂ M) (V : Submodule ℂ M)
    [FiniteDimensional ℂ V] (l : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ V, ‖(l.map X).prod u‖ ≤ C * ‖u‖ :=
  ⟨‖LinearMap.toContinuousLinearMap (((l.map X).prod).comp V.subtype)‖,
    ContinuousLinearMap.opNorm_nonneg _,
    fun u hu => (LinearMap.toContinuousLinearMap (((l.map X).prod).comp V.subtype)).le_opNorm ⟨u, hu⟩⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
end

set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
theorem _root_.solution (X : Fin d → Module.End ℂ M) (V : Submodule ℂ M)
    [FiniteDimensional ℂ V] (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin d), l.length = k → ∀ u ∈ V,
      ‖(l.map X).prod u‖ ≤ B * ‖u‖ := by
  choose C hC0 hC using fun l : List (Fin d) => list_bound_lemma X V l
  have hfin : {l : List (Fin d) | l.length = k}.Finite :=
    (Set.finite_range (fun v : List.Vector (Fin d) k => v.1)).subset fun l hl => ⟨⟨l, hl⟩, rfl⟩
  refine ⟨∑ l ∈ hfin.toFinset, C l, Finset.sum_nonneg fun l _ => hC0 l, fun l hl u hu => ?_⟩
  refine (hC l u hu).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  exact Finset.single_le_sum (fun l _ => hC0 l) (hfin.mem_toFinset.2 hl)
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
