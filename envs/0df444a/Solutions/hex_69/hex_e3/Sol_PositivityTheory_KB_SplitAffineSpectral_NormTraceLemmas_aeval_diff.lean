-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.aeval_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:09:26.595111+00:00
-- url     : https://prove2.me/submissions/fba5b9e1-5bae-4329-b758-69c2f7d50f34

import Definitions.hex_13.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_HhZero
import Definitions.hex_3a.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_E2VanishingOtherColumnsOfColKillP
import Theorems.hex_bc.hex_2d.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_pow_diff
import Theorems.hex_fc.hex_e4.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_add
import Theorems.hex_a3.hex_f7.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_dv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
open PrismSpan
variable {P Q : Type} [Group P] [Group Q]
variable (pr : P →* Q) (s : Q →* P) (hs : ∀ g, pr (s g) = g) (u : Q) (hu : ∀ g, g * u = u * g)
include hs hu
namespace PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
theorem _root_.solution {a b : ℕ} {z : Bi P Q a (b + 2)} (hz : PInv pr z) (hdz : dv z = 0) (f : Polynomial ℝ) :
    ∃ E : Bi P Q a (b + 1), PInv pr E ∧
      Polynomial.aeval (RuL (P := P) u a (b + 2)) f z - Polynomial.aeval (TcL (s u) a (b + 2)) f z = dv E := by
  have hdvadd : ∀ A B : Bi P Q a (b + 1), dv (A + B) = dv A + dv B := by
    intro A B
    funext x y
    simp [dv, dc, Finset.sum_add_distrib, mul_add]
  have hdvsmul : ∀ (c : ℝ) (A : Bi P Q a (b + 1)), dv (c • A) = c • dv A := by
    intro c A
    funext x y
    simp [dv, dc, Finset.mul_sum, mul_left_comm]
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨E1, h1, e1⟩ := hp
    obtain ⟨E2, h2, e2⟩ := hq
    refine ⟨E1 + E2, ?_, ?_⟩
    · intro g x y
      simp only [Pi.add_apply]
      rw [h1 g x y, h2 g x y]
    · rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hdvadd, ← e1, ← e2]
      abel
  | monomial n c =>
    obtain ⟨E, hE, e⟩ := pow_diff pr s hs u hu hz hdz n
    refine ⟨c • E, ?_, ?_⟩
    · intro g x y
      simp only [Pi.smul_apply]
      rw [hE g x y]
    · rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
        Module.End.mul_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        ← smul_sub, e, hdvsmul]
end PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
