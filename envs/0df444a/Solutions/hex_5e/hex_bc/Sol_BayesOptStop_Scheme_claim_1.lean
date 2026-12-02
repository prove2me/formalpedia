-- Prove2me | solution 1 for BayesOptStop.Scheme.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:30:24.085916+00:00
-- url     : https://prove2.me/submissions/4fab3c5f-e353-435e-9e4d-6b9272d459f8

import Mathlib
import Definitions.hex_fc.hex_5a.Def_BayesOptStop_Scheme_Improvement

section
namespace BayesOptStop.Scheme.Dev.C1

variable {K m n : ℕ} (I : Instance K m n)

lemma Mseq_eq (α₀ : ℝ) (j : ℕ) : I.Mseq α₀ j = fun ω => I.pathMax ω * I.Wseq α₀ j ω := by
  induction j with
  | zero => funext ω; simp [Instance.Mseq, Instance.Wseq]
  | succ j ih =>
    funext ω
    have h1 : I.Mseq α₀ (j + 1) ω = I.Mseq α₀ j ω * max (I.rhoSeq α₀ j ω) (alphaSeq α₀ j) := rfl
    rw [h1, ih]
    unfold Instance.Wseq
    rw [Finset.prod_range_succ, max_comm]
    simp only [Instance.Wseq]
    ring

lemma cylProb_nonneg (hI : I.Valid) (t : ℕ) (ω : Fin n → Fin m) : 0 ≤ I.cylProb t ω := by
  classical
  unfold Instance.cylProb
  refine Finset.sum_nonneg fun ω' _ => ?_
  unfold Instance.prob
  obtain ⟨_, h2, _, h4, _⟩ := hI
  exact Finset.sum_nonneg fun h _ => mul_nonneg (h2 h) (h4 h ω')

end BayesOptStop.Scheme.Dev.C1

namespace BayesOptStop.Scheme

theorem chk_claim_1 {K m n : ℕ} (I : Instance K m n) (hI : I.Valid) (hS : I.Standing) (α₀ : ℝ)
    (j t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n) (ω : Fin n → Fin m) :
    I.Zseq α₀ j t ω = I.condExp (fun ω' => I.pathMax ω' * I.Wseq α₀ j ω') t ω ∧
      I.condExp (fun ω' => I.pathMax ω' * I.Wseq α₀ j ω') t ω =
        I.Zseq α₀ 0 t ω * I.biasedExp t ω (I.Wseq α₀ j) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold Instance.Zseq Instance.doob
    rw [Dev.C1.Mseq_eq]
  · have hC := Dev.C1.cylProb_nonneg I hI t ω
    have hZ0 : I.Zseq α₀ 0 t ω = I.condExp I.pathMax t ω := rfl
    rcases hC.eq_or_lt with h0 | hpos
    · unfold Instance.condExp
      rw [hZ0]
      unfold Instance.condExp
      rw [← h0]; simp
    · have hz := hS t ht1 htn ω hpos
      rw [hZ0]
      unfold Instance.biasedExp Instance.biasedProb
      set C := I.cylProb t ω with hCdef
      have hzc : I.condExp I.pathMax t ω ≠ 0 := hz.ne'
      unfold Instance.condExp at hzc ⊢
      simp only [← hCdef] at hzc ⊢
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
      have hS0 : (∑ x with (I.Agree t ω) x, I.prob x * I.pathMax x) ≠ 0 := by
        intro h; apply hzc; rw [h]; simp
      refine Finset.sum_congr rfl fun ω' _ => ?_
      have hCne : C ≠ 0 := hpos.ne'
      field_simp
end BayesOptStop.Scheme
end

theorem solution : type_of% @BayesOptStop.Scheme.chk_claim_1 := @BayesOptStop.Scheme.chk_claim_1
