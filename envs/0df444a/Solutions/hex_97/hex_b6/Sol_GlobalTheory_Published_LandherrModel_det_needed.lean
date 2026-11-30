-- Prove2me | solution 1 for GlobalTheory.Published.LandherrModel.det_needed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:01.407347+00:00
-- url     : https://prove2.me/submissions/47a1f9f9-7efb-4b39-91ba-22884edb5261

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
import Theorems.hex_c9.hex_01.Thm_GlobalTheory_Published_LandherrModel_three_not_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LandherrModel
namespace GlobalTheory.Published.LandherrModel
theorem _root_.solution :
    (∀ τ : Qi →+* ℂ, ∃ Q : Matrix (Fin 1) (Fin 1) ℂ, Q.det ≠ 0 ∧
      (!![3] : Matrix (Fin 1) (Fin 1) Qi).map τ =
        Qᵀ * (!![1] : Matrix (Fin 1) (Fin 1) Qi).map τ * Q.map conj) ∧
    ¬ ∃ P : Matrix (Fin 1) (Fin 1) Qi, P.det ≠ 0 ∧
      (!![3] : Matrix (Fin 1) (Fin 1) Qi) = Pᵀ * !![1] * P.map cc := by
  constructor
  · intro τ
    refine ⟨!![((Real.sqrt 3 : ℝ) : ℂ)], by simp, ?_⟩
    ext a b
    fin_cases a; fin_cases b
    have h3 : τ 3 = 3 := map_ofNat _ 3
    simp [Matrix.mul_apply, h3, ← Complex.ofReal_mul]
  · rintro ⟨P, -, h⟩
    refine three_not_norm ⟨P 0 0, ?_⟩
    simpa [Matrix.mul_apply] using congrFun (congrFun h 0) 0
end GlobalTheory.Published.LandherrModel
