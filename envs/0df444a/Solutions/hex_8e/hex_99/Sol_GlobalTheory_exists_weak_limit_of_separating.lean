-- Prove2me | solution 1 for GlobalTheory.exists_weak_limit_of_separating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:50:39.186407+00:00
-- url     : https://prove2.me/submissions/98a4a21e-2b13-4fea-ac03-405f31cda805

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (s : Set (V →ₗ[ℝ] ℝ)) (hs : ∀ z : V, z ≠ 0 → ∃ f ∈ s, f z ≠ 0)
    (G : ℝ → V) (hG : ∀ f ∈ s, ∃ L, Filter.Tendsto (fun R => f (G R)) Filter.atTop (nhds L)) :
    ∃ P : V, ∀ φ : V →ₗ[ℝ] ℝ, Filter.Tendsto (fun R => φ (G R)) Filter.atTop (nhds (φ P)) := by
  have hspan : Submodule.span ℝ s = ⊤ := Submodule.span_eq_top_of_ne_zero hs
  have hall : ∀ φ : V →ₗ[ℝ] ℝ, ∃ L, Filter.Tendsto (fun R => φ (G R)) Filter.atTop (nhds L) := by
    intro φ
    have hφ : φ ∈ Submodule.span ℝ s := by rw [hspan]; trivial
    induction hφ using Submodule.span_induction with
    | mem f hf => exact hG f hf
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨a + b, by simpa using ha.add hb⟩
    | smul c f _ hf =>
      obtain ⟨a, ha⟩ := hf
      exact ⟨c * a, by simpa using ha.const_mul c⟩
  let b := Module.finBasis ℝ V
  choose L hL using fun i => hall (b.coord i)
  refine ⟨∑ i, L i • b i, fun φ => ?_⟩
  have h1 : (fun R => φ (G R)) = fun R => ∑ i, b.coord i (G R) * φ (b i) := by
    funext R
    conv_lhs => rw [← b.sum_repr (G R), map_sum]
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [h1, map_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact (hL i).mul_const _
end GlobalTheory
