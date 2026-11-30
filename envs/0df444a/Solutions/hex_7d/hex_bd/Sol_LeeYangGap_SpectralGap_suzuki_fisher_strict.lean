-- Prove2me | solution 1 for LeeYangGap.SpectralGap.suzuki_fisher_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:21:20.38564+00:00
-- url     : https://prove2.me/submissions/24199df0-de70-4930-b990-e02ffa612f3f

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

set_option linter.unusedSectionVars false
namespace SFAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mf (ψ : (ι → Fin 2) → ℂ) (s : ι → ℂ) : ℂ := ∑ x : ι → Fin 2, ψ x * ∏ i, s i ^ (x i).val

def flp (x : ι → Fin 2) : ι → Fin 2 := fun i => 1 - x i

lemma flp_invol : Function.Involutive (flp (ι := ι)) := by
  intro x; funext i; simp only [flp]; exact sub_sub_cancel 1 (x i)

def flpEquiv : (ι → Fin 2) ≃ (ι → Fin 2) := Equiv.ofBijective flp flp_invol.bijective

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

lemma pow_fin2 (c : ℂ) (a : Fin 2) : c ^ a.val = 0 ^ a.val + c * (1 ^ a.val - 0 ^ a.val) := by
  rcases fin2_cases a with h | h <;> subst h <;> simp

lemma prod_update (s : ι → ℂ) (j : ι) (c : ℂ) (x : ι → Fin 2) :
    ∏ i, Function.update s j c i ^ (x i).val =
      c ^ (x j).val * ∏ i ∈ Finset.univ.erase j, s i ^ (x i).val := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma mf_update (ψ : (ι → Fin 2) → ℂ) (s : ι → ℂ) (j : ι) (c : ℂ) :
    mf ψ (Function.update s j c) = mf ψ (Function.update s j 0) +
      c * (mf ψ (Function.update s j 1) - mf ψ (Function.update s j 0)) := by
  simp only [mf, prod_update]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [pow_fin2 c (x j)]
  ring

lemma norm_prod_le_one (t : ι → ℂ) (ht : ∀ i, ‖t i‖ ≤ 1) (x : ι → Fin 2) :
    ‖∏ i, t i ^ (x i).val‖ ≤ 1 := by
  rw [norm_prod]
  apply Finset.prod_le_one (fun i _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (ht i)

/-- torus identity -/
lemma torus (ψ : (ι → Fin 2) → ℂ) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (hsym : ∀ x, ψ (flp x) = σ * (starRingEnd ℂ) (ψ x))
    (s : ι → ℂ) (hs : ∀ i, ‖s i‖ = 1) :
    (∏ i, s i) * (starRingEnd ℂ) (mf ψ s) = σ * mf ψ s := by
  have hσc : (starRingEnd ℂ) σ = σ := by rcases hσ with h | h <;> subst h <;> simp
  have hloc : ∀ (i : ι) (a : Fin 2), s i * (starRingEnd ℂ) (s i) ^ a.val = s i ^ (1 - a).val := by
    intro i a
    have hn : s i * (starRingEnd ℂ) (s i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs i]; simp
    rcases fin2_cases a with h | h <;> subst h
    · simp
    · simp [hn]
  have h1 : (∏ i, s i) * (starRingEnd ℂ) (mf ψ s) =
      ∑ x, (starRingEnd ℂ) (ψ x) * ∏ i, s i ^ (flp x i).val := by
    simp only [mf, map_sum, map_mul, map_prod, map_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [flp]
    exact hloc i (x i)
  have h2 : σ * mf ψ s = ∑ x, (starRingEnd ℂ) (ψ (flp x)) * ∏ i, s i ^ (x i).val := by
    simp only [mf, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [hsym x, map_mul, hσc, Complex.conj_conj]
    ring
  rw [h1, h2]
  rw [← (flpEquiv (ι := ι)).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  simp only [flpEquiv, Equiv.ofBijective_apply, flp_invol x]


lemma generic (ψ : (ι → Fin 2) → ℂ) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (hsym : ∀ x, ψ (flp x) = σ * (starRingEnd ℂ) (ψ x))
    (hstrict : (1 / 4 : ℝ) * ∑ x, ‖ψ x‖ < ‖ψ 0‖) (s : ι → ℂ) (hs : ∀ i, ‖s i‖ < 1) :
    mf ψ s ≠ 0 := by
  have hσn : ‖σ‖ = 1 := by rcases hσ with h | h <;> subst h <;> simp
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j0⟩⟩
  · have hu : ∀ x : ι → Fin 2, x = 0 := fun x => funext fun i => isEmptyElim i
    have hsum : ∑ x : ι → Fin 2, ‖ψ x‖ = ‖ψ 0‖ := by
      rw [Fintype.sum_eq_single 0 (fun x hx => absurd (hu x) hx)]
    have hmf : mf ψ s = ψ 0 := by
      rw [mf, Fintype.sum_eq_single 0 (fun x hx => absurd (hu x) hx)]; simp
    rw [hmf]; intro h0; rw [hsum, h0] at hstrict; simp at hstrict
  -- weights
  set w : (ι → Fin 2) → ℝ := fun x => if x j0 = 0 then 1 else 0 with hw
  have hflipnorm : ∀ x, ‖ψ (flp x)‖ = ‖ψ x‖ := by
    intro x; rw [hsym, norm_mul, hσn, Complex.norm_conj, one_mul]
  have hwflip : ∀ x, 1 - w (flp x) = w x := by
    intro x
    simp only [hw, flp]
    rcases fin2_cases (x j0) with h | h <;> simp [h]
  have hsum2 : ∑ x, ‖ψ x‖ = 2 * ∑ x, w x * ‖ψ x‖ := by
    have e1 : ∑ x, ‖ψ x‖ = ∑ x, w x * ‖ψ x‖ + ∑ x, (1 - w x) * ‖ψ x‖ := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _; ring
    have e2 : ∑ x, (1 - w x) * ‖ψ x‖ = ∑ x, w x * ‖ψ x‖ := by
      rw [← (flpEquiv (ι := ι)).sum_comp]
      apply Finset.sum_congr rfl; intro x _
      simp only [flpEquiv, Equiv.ofBijective_apply]
      rw [hwflip, hflipnorm]
    rw [e1, e2]; ring
  have hT : ∑ x, w x * ‖ψ x‖ < 2 * ‖ψ 0‖ := by
    rw [hsum2] at hstrict; linarith
  have hw0 : w 0 = 1 := by simp [hw]
  set A0 : (ι → ℂ) → ℂ := fun t => mf ψ (Function.update t j0 0) with hA0
  set A1 : (ι → ℂ) → ℂ := fun t => mf ψ (Function.update t j0 1) - A0 t with hA1
  -- (F2) lower bound on A0
  have hA0bd : ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ 1) → 2 * ‖ψ 0‖ - ∑ x, w x * ‖ψ x‖ ≤ ‖A0 t‖ := by
    intro t ht
    set u := Function.update t j0 0 with hu
    have hu1 : ∀ i, ‖u i‖ ≤ 1 := by
      intro i; by_cases hi : i = j0
      · subst hi; simp [hu]
      · rw [hu, Function.update_of_ne hi]; exact ht i
    have hp : ∀ x : ι → Fin 2, ‖∏ i, u i ^ (x i).val‖ ≤ w x := by
      intro x
      rcases fin2_cases (x j0) with h | h
      · simp only [hw, h, if_true]; exact norm_prod_le_one u hu1 x
      · rw [hu, prod_update, h]; simp [hw, h]
    have hp0 : ∏ i, u i ^ ((0 : ι → Fin 2) i).val = 1 := by simp
    have hsplit : A0 t = ψ 0 + ∑ x ∈ Finset.univ.erase 0, ψ x * ∏ i, u i ^ (x i).val := by
      simp only [hA0, mf]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ι → Fin 2)), ← hu, hp0, mul_one]
    have hbd : ‖∑ x ∈ Finset.univ.erase 0, ψ x * ∏ i, u i ^ (x i).val‖ ≤
        ∑ x, w x * ‖ψ x‖ - ‖ψ 0‖ := by
      calc _ ≤ ∑ x ∈ Finset.univ.erase 0, ‖ψ x * ∏ i, u i ^ (x i).val‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ Finset.univ.erase 0, w x * ‖ψ x‖ := by
          apply Finset.sum_le_sum; intro x _
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hp x) (norm_nonneg _)
        _ = ∑ x, w x * ‖ψ x‖ - ‖ψ 0‖ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ι → Fin 2)), hw0]; ring
    rw [hsplit]
    have := norm_sub_le (ψ 0 + ∑ x ∈ Finset.univ.erase 0, ψ x * ∏ i, u i ^ (x i).val)
      (∑ x ∈ Finset.univ.erase 0, ψ x * ∏ i, u i ^ (x i).val)
    simp only [add_sub_cancel_right] at this
    linarith
  have hA0pos : ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ 1) → 0 < ‖A0 t‖ := by
    intro t ht; linarith [hA0bd t ht]
  -- affine forms
  have hmf1 : ∀ t, mf ψ (Function.update t j0 1) = A0 t + A1 t := by intro t; simp [hA1]
  have hmfm1 : ∀ t, mf ψ (Function.update t j0 (-1)) = A0 t - A1 t := by
    intro t
    have h0 : mf ψ (Function.update t j0 0) = A0 t := rfl
    rw [mf_update, hmf1, h0]; ring
  -- (F3) torus
  have htor : ∀ t : ι → ℂ, (∀ i, i ≠ j0 → ‖t i‖ = 1) → ‖A1 t‖ = ‖A0 t‖ := by
    intro t ht
    have hfull : ∀ c : ℂ, ‖c‖ = 1 → ∀ i, ‖Function.update t j0 c i‖ = 1 := by
      intro c hc i; by_cases hi : i = j0
      · subst hi; simpa using hc
      · rw [Function.update_of_ne hi]; exact ht i hi
    set P := ∏ i ∈ Finset.univ \ {j0}, t i with hP
    have hprod : ∀ c : ℂ, ∏ i, Function.update t j0 c i = c * P := by
      intro c; rw [Finset.prod_update_of_mem (Finset.mem_univ j0)]
    have hPn : ‖P‖ = 1 := by
      rw [hP, norm_prod]; apply Finset.prod_eq_one; intro i hi
      exact ht i (by simpa using hi)
    have e1 := torus ψ σ hσ hsym _ (hfull 1 (by simp))
    have e2 := torus ψ σ hσ hsym _ (hfull (-1) (by simp))
    rw [hprod, hmf1] at e1
    rw [hprod, hmfm1] at e2
    simp only [map_add, map_sub] at e1 e2
    have e3 : P * (starRingEnd ℂ) (A0 t) = σ * A1 t := by linear_combination (e1 - e2) / 2
    have := congrArg norm e3
    rw [norm_mul, norm_mul, hPn, Complex.norm_conj, hσn, one_mul, one_mul] at this
    exact this.symm
  -- affine in another coordinate
  have haff : ∀ (v : ℂ) (t : ι → ℂ) (j : ι), j ≠ j0 → ∀ c : ℂ,
      mf ψ (Function.update (Function.update t j c) j0 v) =
        mf ψ (Function.update (Function.update t j 0) j0 v) +
          c * (mf ψ (Function.update (Function.update t j 1) j0 v) -
            mf ψ (Function.update (Function.update t j 0) j0 v)) := by
    intro v t j hj c
    rw [Function.update_comm hj, Function.update_comm hj, Function.update_comm hj, mf_update]
  -- (F4) induction
  have hind : ∀ J : Finset ι, ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ 1) →
      (∀ i, i ∉ J → i ≠ j0 → ‖t i‖ = 1) → ‖A1 t‖ ≤ ‖A0 t‖ := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro t _ ht
      exact le_of_eq (htor t (fun i hi => ht i (Finset.notMem_empty i) hi))
    | insert j J hjJ IH =>
      intro t ht1 ht
      by_cases hj : j = j0
      · apply IH t ht1
        intro i hi hi0
        apply ht i _ hi0
        rw [Finset.mem_insert]; push Not; exact ⟨fun h => hi0 (h.trans hj), hi⟩
      · set a0 := A0 (Function.update t j 0)
        set b0 := A0 (Function.update t j 1) - a0
        set a1 := A1 (Function.update t j 0)
        set b1 := A1 (Function.update t j 1) - a1
        have hA0aff : ∀ c, A0 (Function.update t j c) = a0 + c * b0 := by
          intro c; simp only [hA0, a0, b0]; exact haff 0 t j hj c
        have hA1aff : ∀ c, A1 (Function.update t j c) = a1 + c * b1 := by
          intro c; simp only [hA1, hA0, a1, b1]
          rw [haff 1 t j hj c, haff 0 t j hj c]; ring
        have hupd1 : ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ i, ‖Function.update t j c i‖ ≤ 1 := by
          intro c hc i; by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact ht1 i
        have hden : ∀ c ∈ Metric.closedBall (0 : ℂ) 1, a0 + c * b0 ≠ 0 := by
          intro c hc
          rw [← hA0aff]
          exact norm_pos_iff.mp (hA0pos _ (hupd1 c (by simpa using hc)))
        set g : ℂ → ℂ := fun c => (a1 + c * b1) / (a0 + c * b0) with hg
        have hgd : DiffContOnCl ℂ g (Metric.ball 0 1) := by
          apply DifferentiableOn.diffContOnCl
          rw [closure_ball _ one_ne_zero]
          apply DifferentiableOn.div (by fun_prop) (by fun_prop) hden
        have hbdry : ∀ c ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g c‖ ≤ 1 := by
          intro c hc
          rw [frontier_ball _ one_ne_zero] at hc
          have hcn : ‖c‖ = 1 := by simpa using hc
          have hle := IH (Function.update t j c) (hupd1 c hcn.le) (by
            intro i hi hi0
            by_cases hij : i = j
            · subst hij; simpa using hcn
            · rw [Function.update_of_ne hij]
              apply ht i _ hi0
              rw [Finset.mem_insert]; push Not; exact ⟨hij, hi⟩)
          rw [hA0aff, hA1aff] at hle
          simp only [hg, norm_div]
          apply div_le_one_of_le₀ hle (norm_nonneg _)
        have hmem : t j ∈ closure (Metric.ball (0 : ℂ) 1) := by
          rw [closure_ball _ one_ne_zero]; simpa using ht1 j
        have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hgd hbdry hmem
        have e0 := hA0aff (t j)
        have e1 := hA1aff (t j)
        rw [Function.update_eq_self] at e0 e1
        simp only [hg, norm_div, ← e0, ← e1] at hmax
        have hpos := hA0pos t ht1
        rwa [div_le_one hpos] at hmax
  -- conclusion
  have hs1 : ∀ i, ‖s i‖ ≤ 1 := fun i => (hs i).le
  have hle := hind Finset.univ s hs1 (fun i hi => absurd (Finset.mem_univ i) hi)
  have hpos := hA0pos s hs1
  have hdecomp : mf ψ s = A0 s + s j0 * A1 s := by
    conv_lhs => rw [← Function.update_eq_self j0 s]
    rw [mf_update]
  rw [hdecomp]
  intro h0
  have h2 : ‖s j0 * A1 s‖ < ‖A0 s‖ := by
    rw [norm_mul]
    calc ‖s j0‖ * ‖A1 s‖ ≤ ‖s j0‖ * ‖A0 s‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ < 1 * ‖A0 s‖ := mul_lt_mul_of_pos_right (hs j0) hpos
      _ = ‖A0 s‖ := one_mul _
  have : A0 s = -(s j0 * A1 s) := by linear_combination h0
  rw [this, norm_neg] at h2
  exact lt_irrefl _ h2

end SFAux

lemma SF_reidx {k : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin k → Fin 2) → (Fin k → Fin 2) → M) :
    ∑ v : Fin k ⊕ Fin k → Fin 2, F (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (Fin 2) v).1
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (Fin 2) v).2 = ∑ x, ∑ x', F x x' := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (Fin 2)).sum_comp (fun p => F p.1 p.2)

theorem solution {k : ℕ} (K : QOp k) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (hsym : ∀ x x' : Config k, K (fun i => 1 - x i) (fun i => 1 - x' i) = σ * star (K x x'))
    (hstrict : (1 / 4 : ℝ) * ∑ x : Config k, ∑ x' : Config k, ‖K x x'‖ <
      ‖K (fun _ => 0) (fun _ => 0)‖) :
    IsLY K := by
  intro z w hz hw
  set e := Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (Fin 2) with he
  set ψ : (Fin k ⊕ Fin k → Fin 2) → ℂ := fun v => K (e v).1 (e v).2 with hψ
  have hprod : ∀ v : Fin k ⊕ Fin k → Fin 2, ∏ i, Sum.elim z w i ^ (v i).val =
      (∏ i, z i ^ ((e v).1 i).val) * ∏ i, w i ^ ((e v).2 i).val := by
    intro v; rw [Fintype.prod_sum_type]; rfl
  have key : genPoly K z w = SFAux.mf ψ (Sum.elim z w) := by
    rw [genPoly, ← SF_reidx (fun x x' => K x x' * (∏ i, z i ^ (x i).val) * ∏ i, w i ^ (x' i).val)]
    unfold SFAux.mf
    apply Finset.sum_congr rfl
    intro v _
    rw [hprod v]
    simp only [hψ]
    ring
  have hsym' : ∀ v, ψ (SFAux.flp v) = σ * (starRingEnd ℂ) (ψ v) := by
    intro v
    rw [starRingEnd_apply]
    exact hsym (e v).1 (e v).2
  have hstrict' : (1 / 4 : ℝ) * ∑ v, ‖ψ v‖ < ‖ψ 0‖ := by
    have : ∑ v, ‖ψ v‖ = ∑ x : Config k, ∑ x' : Config k, ‖K x x'‖ :=
      SF_reidx (fun x x' => ‖K x x'‖)
    rw [this]; exact hstrict
  have hs' : ∀ i, ‖Sum.elim z w i‖ < 1 := by
    rintro (i | i)
    · exact hz i
    · exact hw i
  rw [key]
  exact SFAux.generic ψ σ hσ hsym' hstrict' _ hs'
