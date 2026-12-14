-- Prove2me | solution 1 for StableVotingDistortion.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:13.655158+00:00
-- url     : https://prove2.me/submissions/aadf7c09-aa7a-41db-8743-bc8810d0a5f6

import Mathlib
import Definitions.hex_12.hex_27.Def_PctDistortion_Election
import Definitions.hex_af.hex_dc.Def_StableVotingDistortion_voterMean
import Definitions.hex_46.hex_8d.Def_StableVotingDistortion_activation
import Definitions.hex_ce.hex_02.Def_StableVotingDistortion_Supplement_IsMaximalLottery

set_option autoImplicit false

open PctDistortion StableVotingDistortion StableVotingDistortion.Supplement

section
variable {V C : Type}

open Classical in
private noncomputable def win (E : Election V C) (v : V) (a b : C) : ℝ :=
  (if E.prefers v a b then 1 else 0) + (if a = b then 1 / 2 else 0)

private lemma win_swap (E : Election V C) (v : V) (a b : C) :
    win E v a b + win E v b a = 1 := by
  classical
  let _ := E.isStrictTotalOrder v
  by_cases h : a = b
  · subst b
    norm_num [win, irrefl (r := E.prefers v) a]
  rcases trichotomous (r := E.prefers v) a b with hab | hab | hba
  · simp [win, h, Ne.symm h, hab, asymm hab]
  · exact (h hab).elim
  · simp [win, h, Ne.symm h, hba, asymm hba]

private noncomputable def wins [Fintype V] (E : Election V C) (a b : C) : ℝ :=
  voterMean (fun v => win E v a b)

private lemma wins_swap [Fintype V] [Nonempty V] (E : Election V C) (a b : C) :
    wins E a b + wins E b a = 1 := by
  unfold wins voterMean
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp [win_swap, hn]

variable [Fintype C]

private lemma activation_win (E : Election V C) (D : C → ℝ) (v : V) (a : C) :
    activation (fun r => r) E D v a = ∑ b, D b * win E v a b := by
  classical
  calc
    _ = leftRank E D v a + D a / 2 := by
      unfold activation
      split
      · rename_i h
        simp [h]
      · rename_i h
        rw [integral_id]
        field_simp
        ring
    _ = _ := by
      simp [win, leftRank, Finset.sum_filter, mul_add, mul_ite, Finset.sum_add_distrib,
        div_eq_mul_inv]

private lemma mean_activation [Fintype V] (E : Election V C) (D : C → ℝ) (a : C) :
    voterMean (fun v => activation (fun r => r) E D v a) = ∑ b, D b * wins E a b := by
  simp only [wins, voterMean, activation_win, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
  ring

-- The first argument after M is the defending lottery, the second the attacker.
private noncomputable def mixed (M : C → C → ℝ) (D A : C → ℝ) : ℝ :=
  ∑ a, ∑ b, A a * D b * M a b

private lemma mixed_self [Fintype V] [Nonempty V] (E : Election V C)
    (A : C → ℝ) (hA : A ∈ stdSimplex ℝ C) : mixed (wins E) A A = 1 / 2 := by
  have h : mixed (wins E) A A + mixed (wins E) A A = 1 := by
    unfold mixed
    conv_lhs => rhs; rw [Finset.sum_comm]
    calc
      _ = ∑ a, ∑ b, A a * A b := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm (A b) (A a), ← mul_add, wins_swap, mul_one]
      _ = 1 := by simp [← Finset.mul_sum, hA.2]
  linarith

private lemma mixed_saddle (M : C → C → ℝ) (hne : (stdSimplex ℝ C).Nonempty) :
    ∃ P ∈ stdSimplex ℝ C, ∃ Q ∈ stdSimplex ℝ C,
      IsSaddlePointOn (stdSimplex ℝ C) (stdSimplex ℝ C) (mixed M) P Q := by
  have hc := convex_stdSimplex ℝ C
  have hk := isCompact_stdSimplex ℝ C
  refine Sion.exists_isSaddlePointOn' (f := mixed M)
    (ne_X := hne) (kX := hk) (cX := hc) (ne_Y := hne) (kY := hk) (cY := hc) ?_ ?_ ?_ ?_
  · intro A _
    have h : Continuous (fun D => mixed M D A) := by unfold mixed; fun_prop
    exact h.continuousOn.lowerSemicontinuousOn
  · intro A _
    refine ConvexOn.quasiconvexOn ⟨hc, ?_⟩
    intro x _ y _ u v _ _ _
    simp only [mixed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply le_of_eq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · intro D _
    have h : Continuous (fun A => mixed M D A) := by unfold mixed; fun_prop
    exact h.continuousOn.upperSemicontinuousOn
  · intro D _
    refine ConcaveOn.quasiconcaveOn ⟨hc, ?_⟩
    intro x _ y _ u v _ _ _
    simp only [mixed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply le_of_eq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

end

theorem solution {V C : Type} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (E : Election V C) {D : C → ℝ} (hD : IsMaximalLottery E D) (a : C) :
    voterMean (fun v => activation (fun r => r) E D v a) ≤ 1 / 2 := by
  classical
  obtain ⟨P, hP, Q, hQ, hs⟩ := mixed_saddle (wins E) ⟨D, hD.1⟩
  refine le_trans (b := maxActivation (fun r => r) E D) ?_ ((hD.2 P hP).trans ?_)
  · exact Finset.le_sup' (f := fun c => voterMean (fun v => activation (fun r => r) E D v c))
      (Finset.mem_univ a)
  · apply Finset.sup'_le
    intro c _
    have h := hs Q hQ _ (ite_eq_mem_stdSimplex ℝ c)
    rw [mixed_self E Q hQ] at h
    rw [mean_activation]
    simpa [mixed, ite_mul, Finset.sum_ite_irrel] using h
