-- Prove2me | solution 1 for PositivityTheory.Xgp.t_thma_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:37:44.601949+00:00
-- url     : https://prove2.me/submissions/b542c7f4-e737-4162-becb-da14d9660f66

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_41.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_SymExp
import Definitions.hex_1f.hex_96.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XThmaAlg
import Theorems.hex_74.hex_67.Thm_PositivityTheory_Xgp_thma_alg_eval_expand
import Theorems.hex_71.hex_7d.Thm_PositivityTheory_Xgp_thma_alg_linePoly_formPoly
import Theorems.hex_85.hex_c0.Thm_PositivityTheory_Xgp_thma_alg_int_to_real
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp.thma_alg
end PositivityTheory.Xgp.thma_alg
private theorem succ_mul_choose_odd_eq_choose_succ_mul (D m : ℕ) :
    ((D : ℝ) + 1) * (D.choose (2 * m + 1) : ℝ) = ((D + 1).choose (2 * m + 2) : ℝ) * (2 * m + 2) := by
  have h := Nat.add_one_mul_choose_eq D (2 * m + 1)
  have h' : (((D + 1) * D.choose (2 * m + 1) : ℕ) : ℝ) = (((D + 1).choose (2 * m + 1 + 1) * (2 * m + 1 + 1) : ℕ) : ℝ) := by
    rw [h]
  push_cast at h'
  linear_combination h'
end

set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (σ : Type) [Fintype σ] (D : ℕ) (a : (Fin (D + 1) → σ) → ℝ) (b : (Fin D → σ) → ℝ) (κ : ℕ → ℝ) (ε : σ → ℤ) (a₀ : σ), (∀ (π : Equiv.Perm (Fin (D + 1))) w, a (w ∘ π) = a w) → (∀ (π : Equiv.Perm (Fin D)) w, b (w ∘ π) = b w) → (∀ n : σ → ℤ, n a₀ = 0 → polar (D + 1) a (fun _ x => (n x : ℝ)) = 0 ∧ ∀ k : ℕ, 1 ≤ k → 2 * k ≤ D + 1 → polar (D + 1) a (mix (2 * k) (fun x => (ε x : ℝ)) fun x => (n x : ℝ)) = -(2 * κ k) * polar D b (mix (2 * k - 1) (fun x => (ε x : ℝ)) fun x => (n x : ℝ))) → ∀ (c : σ → ℝ), c a₀ = 0 → ∀ u : ℝ, eval (fun x => c x - u / 2 * ε x) (formPoly (D + 1) a) + eval (fun x => c x + u / 2 * ε x) (formPoly (D + 1) a) = (tsgPoly D κ (linePoly c ε (formPoly D b))).eval u := by
  intro σ _ D a b κ ε a₀ ha hb hint c hc u
  have hP0 : polar (D + 1) a (mix 0 (fun x => (ε x : ℝ)) c) = 0 := by
    have h := PositivityTheory.Xgp.thma_alg.int_to_real (D + 1) D a b 0 0 (fun x => (ε x : ℝ)) a₀ 0
      (fun z hz => by
        have h0 := (hint z hz).1
        rw [zero_mul]
        convert h0 using 2
        funext i
        simp [mix]) c hc
    simpa using h
  have hPk : ∀ m : ℕ, 2 * m + 1 < D + 1 →
      polar (D + 1) a (mix (2 * m + 2) (fun x => (ε x : ℝ)) c) =
        -(2 * κ (m + 1)) * polar D b (mix (2 * m + 1) (fun x => (ε x : ℝ)) c) := by
    intro m hm
    refine PositivityTheory.Xgp.thma_alg.int_to_real (D + 1) D a b (2 * m + 2) (2 * m + 1) (fun x => (ε x : ℝ)) a₀ _
      (fun z hz => ?_) c hc
    have h1 := (hint z hz).2 (m + 1) (by omega) (by omega)
    have e1 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e1] at h1
    have e2 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [e2] at h1
    exact h1
  have h1 : MvPolynomial.eval (fun x => c x + (-(u / 2)) * (ε x : ℝ)) (formPoly (D + 1) a) = _ :=
    PositivityTheory.Xgp.thma_alg.eval_expand (D + 1) a ha c (fun x => (ε x : ℝ)) (-(u / 2))
  have h2 : MvPolynomial.eval (fun x => c x + (u / 2) * (ε x : ℝ)) (formPoly (D + 1) a) = _ :=
    PositivityTheory.Xgp.thma_alg.eval_expand (D + 1) a ha c (fun x => (ε x : ℝ)) (u / 2)
  have e : (fun x => c x - u / 2 * (ε x : ℝ)) = fun x => c x + (-(u / 2)) * (ε x : ℝ) := by
    funext x
    ring
  rw [e, h1, h2, ← Finset.sum_add_distrib]
  have hx : ∀ j : ℕ, (-Polynomial.X : Polynomial ℝ) ^ j = Polynomial.C ((-1) ^ j) * Polynomial.X ^ j := by
    intro j
    rw [neg_pow]
    simp
  have hcoeff : ∀ n, (linePoly c ε (formPoly D b)).coeff n =
      if n < D + 1 then (D.choose n : ℝ) * ((1 / 2) ^ n * polar D b (mix n (fun x => (ε x : ℝ)) c)) * (-1) ^ n
      else 0 := by
    intro n
    rw [PositivityTheory.Xgp.thma_alg.linePoly_formPoly D b hb c ε]
    simp only [volPoly, Polynomial.finset_sum_coeff, hx, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Finset.mem_range]
  rw [tsgPoly, Polynomial.eval_finset_sum]
  set Pl := linePoly c ε (formPoly D b) with hPl
  have key : ∀ f : ℕ → ℝ, (∀ n, Pl.coeff n = 0 → f n = 0) →
      ∑ n ∈ Finset.range (Pl.natDegree + 1), f n = ∑ n ∈ Finset.range (D + 1), f n := by
    intro f hf
    have hbig : ∀ n, D + 1 ≤ n → Pl.coeff n = 0 := by
      intro n hn
      rw [hcoeff, if_neg (by omega)]
    rw [Finset.sum_subset (Finset.range_mono (Nat.le_add_right (Pl.natDegree + 1) (D + 1)))
        (fun n hn hn' => hf n (Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn hn'; omega))),
      Finset.sum_subset (Finset.range_mono (Nat.le_add_left (D + 1) (Pl.natDegree + 1)))
        (fun n hn hn' => hf n (hbig n (by simp at hn hn'; omega)))]
  rw [key]
  swap
  · intro n hn
    split_ifs <;> simp [hn]
  rw [Finset.sum_range_succ', hP0]
  simp only [mul_zero, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hno : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    rw [if_neg hno, Odd.neg_pow ⟨m, by ring⟩]
    simp
  · have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have e2 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
    rw [if_pos (odd_two_mul_add_one m), e1, hcoeff, if_pos hn, e2, hPk m hn, Even.neg_pow ⟨m + 1, by ring⟩]
    have hch := succ_mul_choose_odd_eq_choose_succ_mul D m
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast
    have hneg : ((-1 : ℝ)) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hh : (1 / 2 : ℝ) ^ (2 * m + 2) = (1 / 2) ^ (2 * m + 1) * (1 / 2) := pow_succ _ _
    have hu : (u / 2) ^ (2 * m + 2) = u ^ (2 * m + 2) * (1 / 2 : ℝ) ^ (2 * m + 2) := by
      rw [← mul_pow]
      ring
    rw [hu, hh, hneg]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    generalize (1 / 2 : ℝ) ^ (2 * m + 1) = h
    generalize u ^ (2 * m + 2) = U
    generalize polar D b (mix (2 * m + 1) (fun x => (ε x : ℝ)) c) = Q
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hm]
    linear_combination (κ (m + 1) * h * Q * U) * hch
end PositivityTheory.Xgp
