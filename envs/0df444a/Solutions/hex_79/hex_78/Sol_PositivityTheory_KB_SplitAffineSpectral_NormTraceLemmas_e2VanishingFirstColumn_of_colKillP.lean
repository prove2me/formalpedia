-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.e2VanishingFirstColumn_of_colKillP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:18:20.825666+00:00
-- url     : https://prove2.me/submissions/57f530ba-80ad-4098-b465-f41e61b8a28b

import Definitions.hex_13.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_HhZero
import Definitions.hex_3a.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_E2VanishingOtherColumnsOfColKillP
import Theorems.hex_69.hex_e3.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_aeval_diff
import Theorems.hex_fc.hex_e4.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_add
import Theorems.hex_a3.hex_f7.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_dv
import Theorems.hex_5b.hex_03.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_zero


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
namespace PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
theorem _root_.solution (hK : ColKillP) : E2VanishingFirstColumn := by
  intro P Q _ _ pr s hs u hu m hm q hq w hw hdw hdh
  have hdvadd : ∀ {a b : ℕ} (A B : Bi P Q a (b + 1)), dv (A + B) = dv A + dv B := by
    intro a b A B
    funext x y
    simp [dv, dc, Finset.sum_add_distrib, mul_add]
  have hdvsmul : ∀ {a b : ℕ} (c : ℝ) (A : Bi P Q a (b + 1)), dv (c • A) = c • dv A := by
    intro a b c A
    funext x y
    simp [dv, dc, Finset.mul_sum, mul_left_comm]
  obtain ⟨f, hf1, hf⟩ := hm q hq
  obtain ⟨E1, hE1, e1⟩ := hK P Q pr s hs u hu q f hf (a := 0) w hw hdw
  obtain ⟨E2, hE2, e2⟩ := aeval_diff pr s hs u hu hw hdw f
  have hfix : RuL (P := P) u 1 (q + 2) w = w := by
    funext x y
    have hsa : ∀ j : Fin 1, Fin.succAbove (1 : Fin 2) j = 0 := by
      intro j
      fin_cases j
      rfl
    have h := congrFun (congrFun hdh (fun i : Fin 2 => if i = 0 then x 0 * u else x 0)) y
    simp [dh, dc, Fin.sum_univ_two, hsa] at h
    change w (fun i => x i * u) y = w x y
    have hx1 : (fun i : Fin 1 => x i * u) = fun _ => x 0 * u := by
      funext i; rw [Subsingleton.elim i 0]
    have hx2 : x = fun _ => x 0 := by
      funext i; rw [Subsingleton.elim i 0]
    rw [hx1]
    conv_rhs => rw [hx2]
    linarith
  have hev : ∀ g : Polynomial ℝ, Polynomial.aeval (RuL (P := P) u 1 (q + 2)) g w = g.eval 1 • w := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add, LinearMap.add_apply, hp, hr, Polynomial.eval_add, add_smul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
        Polynomial.eval_monomial, one_pow, mul_one]
      congr 1
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, Module.End.mul_apply, hfix, ih]
  rw [hev, e1] at e2
  refine ⟨(f.eval 1)⁻¹ • (E2 + E1), ?_, ?_⟩
  · intro g x y
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hE1 g x y, hE2 g x y]
  · rw [hdvsmul, hdvadd, ← e2, sub_add_cancel, smul_smul, inv_mul_cancel₀ hf1, one_smul]
end PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
