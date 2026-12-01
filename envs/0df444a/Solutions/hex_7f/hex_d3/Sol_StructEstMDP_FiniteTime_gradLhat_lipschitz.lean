-- Prove2me | solution 1 for StructEstMDP.FiniteTime.gradLhat_lipschitz
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:32:17.72589+00:00
-- url     : https://prove2.me/submissions/843a7b4c-fc72-40e1-90cf-9cf213f1db40
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_93.hex_f3.Thm_StructEstMDP_FiniteTime_lemma_2
import Theorems.hex_32.hex_e7.Thm_StructEstMDP_FiniteTime_bias_48
import Theorems.hex_71.hex_12.Thm_StructEstMDP_FiniteTime_optQ_lipschitz

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

namespace Aux_gradLhat_lipschitz

theorem softmax_isPolicy {S A : Type*} [Fintype A] [Nonempty A] (w : S → A → ℝ) :
    IsPolicy (softmax w) := by
  intro s
  have hpos : 0 < ∑ b, Real.exp (w s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  simp only [softmax, ← Finset.sum_div]
  exact div_self hpos.ne'

theorem summable_geom_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (v : ℕ → E) (B : ℝ) (hv : ∀ t, ‖v t‖ ≤ B) :
    Summable (fun t : ℕ => γ ^ t • v t) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B) fun t => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 t)]
  exact mul_le_mul_of_nonneg_left (hv t) (pow_nonneg hγ0 t)

theorem norm_tsum_geom_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (v : ℕ → E) (B : ℝ) (hv : ∀ t, ‖v t‖ ≤ B) :
    ‖∑' t : ℕ, γ ^ t • v t‖ ≤ B / (1 - γ) := by
  have hgeo := summable_geometric_of_lt_one hγ0 hγ1
  have hs : Summable (fun t : ℕ => ‖γ ^ t • v t‖) := by
    refine Summable.of_nonneg_of_le (fun t => norm_nonneg _) (fun t => ?_) (hgeo.mul_right B)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (hv t) (pow_nonneg hγ0 t)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  calc ∑' t : ℕ, ‖γ ^ t • v t‖ ≤ ∑' t : ℕ, γ ^ t * B := by
        refine hs.tsum_le_tsum (fun t => ?_) (hgeo.mul_right B)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 t)]
        exact mul_le_mul_of_nonneg_left (hv t) (pow_nonneg hγ0 t)
    _ = B / (1 - γ) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_inv_mul]

theorem occ_prob {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A → ℝ) (hπ : IsPolicy π)
    (s0 : S) : ∀ t, (∀ s, 0 ≤ OccupationDist π P s0 t s) ∧ ∑ s, OccupationDist π P s0 t s = 1 := by
  have hIT0 : ∀ s s', 0 ≤ InducedTransition π P s s' := fun s s' =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 s')
  have hIT1 : ∀ s, ∑ s', InducedTransition π P s s' = 1 := by
    intro s
    unfold InducedTransition
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hP s _).2, mul_one]
    exact (hπ s).2
  intro t
  induction t with
  | zero =>
    refine ⟨fun s => ?_, ?_⟩
    · simp only [OccupationDist]
      split_ifs <;> norm_num
    · simp [OccupationDist]
  | succ t ih =>
    refine ⟨fun s' => ?_, ?_⟩
    · simp only [OccupationDist]
      exact Finset.sum_nonneg fun s _ => mul_nonneg (ih.1 s) (hIT0 s s')
    · simp only [OccupationDist]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hIT1, mul_one]
      exact ih.2

theorem stateDist_prob {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (ρ : S → ℝ) (hρ : IsDist ρ)
    (π : S → A → ℝ) (hπ : IsPolicy π) (t : ℕ) :
    (∀ s, 0 ≤ stateDist P ρ π t s) ∧ ∑ s, stateDist P ρ π t s = 1 := by
  refine ⟨fun s => Finset.sum_nonneg fun s0 _ =>
    mul_nonneg (hρ.1 s0) ((occ_prob P hP π hπ s0 t).1 s), ?_⟩
  unfold stateDist
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (occ_prob P hP π hπ _ t).2, mul_one]
  exact hρ.2

theorem polMean_inner_bound {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (ρ : S → ℝ) (hρ : IsDist ρ)
    (π : S → A → ℝ) (hπ : IsPolicy π) (f : S × A → E) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) (t : ℕ) :
    ‖∑ s, ∑ a, (stateDist P ρ π t s * π s a) • f (s, a)‖ ≤ B := by
  have hμ := stateDist_prob P hP ρ hρ π hπ t
  calc ‖∑ s, ∑ a, (stateDist P ρ π t s * π s a) • f (s, a)‖
      ≤ ∑ s, ∑ a, (stateDist P ρ π t s * π s a) * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hμ.1 s) ((hπ s).1 a))]
        exact mul_le_mul_of_nonneg_left (hf _) (mul_nonneg (hμ.1 s) ((hπ s).1 a))
    _ = B := by
        simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, (hπ _).2, one_mul]
        rw [hμ.2, one_mul]

theorem polMean_sub {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : S → ℝ) (hρ : IsDist ρ) (π : S → A → ℝ) (hπ : IsPolicy π)
    (f g : S × A → E) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) (hg : ∀ x, ‖g x‖ ≤ B) :
    polMean P γ ρ π f - polMean P γ ρ π g = polMean P γ ρ π (fun x => f x - g x) := by
  unfold polMean
  rw [← (summable_geom_smul γ hγ0 hγ1 _ B (polMean_inner_bound P hP ρ hρ π hπ f B hf)).tsum_sub
    (summable_geom_smul γ hγ0 hγ1 _ B (polMean_inner_bound P hP ρ hρ π hπ g B hg))]
  refine tsum_congr fun t => ?_
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_sub]

theorem polMean_norm_le {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : S → ℝ) (hρ : IsDist ρ) (π : S → A → ℝ) (hπ : IsPolicy π)
    (f : S × A → E) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖polMean P γ ρ π f‖ ≤ B / (1 - γ) :=
  norm_tsum_geom_le γ hγ0 hγ1 _ B (polMean_inner_bound P hP ρ hρ π hπ f B hf)

theorem dataMean_sub {S A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (D : Fin m → Traj S A)
    (f g : S × A → E) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) (hg : ∀ x, ‖g x‖ ≤ B) :
    dataMean γ D f - dataMean γ D g = dataMean γ D (fun x => f x - g x) := by
  unfold dataMean
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (summable_geom_smul γ hγ0 hγ1 _ B (fun t => hf _)).tsum_sub
    (summable_geom_smul γ hγ0 hγ1 _ B (fun t => hg _))]
  refine tsum_congr fun t => ?_
  rw [smul_sub]

theorem dataMean_norm_le {S A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (D : Fin m → Traj S A) (hm : 0 < m)
    (f : S × A → E) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖dataMean γ D f‖ ≤ B / (1 - γ) := by
  unfold dataMean
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm')]
  calc (m : ℝ)⁻¹ * ‖∑ j, ∑' t : ℕ, γ ^ t • f (D j t)‖
      ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, B / (1 - γ) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (inv_nonneg.mpr hm'.le)
        exact norm_tsum_geom_le γ hγ0 hγ1 _ B (fun t => hf _)
    _ = B / (1 - γ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end Aux_gradLhat_lipschitz

open Aux_gradLhat_lipschitz in
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg)
    {m : ℕ} (D : Fin m → Traj S A) (hm : 0 < m)
    (Cd : ℝ) (hCd0 : 0 < Cd)
    (hCd : ∀ w w' : S → A → ℝ,
      tvDist (visitation P γ ρ (softmax w)) (visitation P γ ρ (softmax w')) ≤
        Cd * frobNorm (w - w'))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) :
    ‖gradient (Lhat P γ ρ r D) θ₁ - gradient (Lhat P γ ρ r D) θ₂‖ ≤
      (2 * (Lr / (1 - γ)) * Lr * Cd * Real.sqrt (Fintype.card S * Fintype.card A) / (1 - γ)
        + 2 * Lg / (1 - γ)) * ‖θ₁ - θ₂‖ := by
  have h1γ : 0 < 1 - γ := by linarith
  set Lq := Lr / (1 - γ) with hLq
  set sq := Real.sqrt (Fintype.card S * Fintype.card A) with hsq
  set h := ‖θ₁ - θ₂‖ with hh
  have hgrad : ∀ θ', gradient (Lhat P γ ρ r D) θ' = dataMean γ D (fun x => gradient (r x.1 x.2) θ') -
      polMean P γ ρ (optPolicy P γ r θ') (fun x => gradient (r x.1 x.2) θ') := fun θ' =>
    ((lemma_2 P ρ γ hP hρ hγ0 hγ1 r Lr Lg h3 D hm (softmax (fun _ _ => (0 : ℝ)))
      (softmax_isPolicy _) θ').2).gradient
  set f1 : S × A → EuclideanSpace ℝ (Fin p) := fun x => gradient (r x.1 x.2) θ₁
  set f2 : S × A → EuclideanSpace ℝ (Fin p) := fun x => gradient (r x.1 x.2) θ₂
  have hf1 : ∀ x, ‖f1 x‖ ≤ Lr := fun x => (h3.2.2 x.1 x.2).2.1 θ₁
  have hf2 : ∀ x, ‖f2 x‖ ≤ Lr := fun x => (h3.2.2 x.1 x.2).2.1 θ₂
  have hf12 : ∀ x, ‖f1 x - f2 x‖ ≤ Lg * h := fun x => (h3.2.2 x.1 x.2).2.2 θ₁ θ₂
  set π1 := optPolicy P γ r θ₁
  set π2 := optPolicy P γ r θ₂
  have hπ1 : IsPolicy π1 := softmax_isPolicy _
  have hπ2 : IsPolicy π2 := softmax_isPolicy _
  rw [hgrad, hgrad]
  have e : dataMean γ D f1 - polMean P γ ρ π1 f1 - (dataMean γ D f2 - polMean P γ ρ π2 f2) =
      (dataMean γ D f1 - dataMean γ D f2) - (polMean P γ ρ π1 f1 - polMean P γ ρ π1 f2) +
        (polMean P γ ρ π2 f2 - polMean P γ ρ (softmax (optQ P γ r θ₁)) f2) := by
    simp only [π1, optPolicy]; abel
  rw [e, dataMean_sub γ hγ0 hγ1 D f1 f2 Lr hf1 hf2,
    polMean_sub P hP γ hγ0 hγ1 ρ hρ π1 hπ1 f1 f2 Lr hf1 hf2]
  have b1 := dataMean_norm_le γ hγ0 hγ1 D hm _ (Lg * h) hf12
  have b2 := polMean_norm_le P hP γ hγ0 hγ1 ρ hρ π1 hπ1 _ (Lg * h) hf12
  have b3 := bias_48 P ρ γ hP hρ hγ0 hγ1 r Lr Lg h3 Cd hCd0 hCd θ₂ (optQ P γ r θ₁)
    (optQ P γ r θ₁) 0 (by
      unfold supNorm
      refine Finset.sup'_le _ _ fun x _ => ?_
      simp)
  have hsupL : supNorm (optQ P γ r θ₂ - optQ P γ r θ₁) ≤ Lq * h := by
    unfold supNorm
    refine Finset.sup'_le _ _ fun x _ => ?_
    simp only [Pi.sub_apply]
    have := optQ_lipschitz P γ hP hγ0 hγ1 r Lr Lg h3 θ₂ θ₁ x.1 x.2
    rwa [norm_sub_rev] at this
  have hLq0 : 0 ≤ Lq := div_nonneg h3.1.le h1γ.le
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have b3' : ‖polMean P γ ρ π2 f2 - polMean P γ ρ (softmax (optQ P γ r θ₁)) f2‖ ≤
      2 * Lq * Cd * sq * (Lq * h) := by
    refine b3.trans ?_
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left hsupL (by positivity)
  calc ‖dataMean γ D (fun x => f1 x - f2 x) - polMean P γ ρ π1 (fun x => f1 x - f2 x) +
        (polMean P γ ρ π2 f2 - polMean P γ ρ (softmax (optQ P γ r θ₁)) f2)‖
      ≤ Lg * h / (1 - γ) + Lg * h / (1 - γ) + 2 * Lq * Cd * sq * (Lq * h) :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3')
    _ = (2 * Lq * Lr * Cd * sq / (1 - γ) + 2 * Lg / (1 - γ)) * h := by
        rw [hLq]; field_simp; ring
