-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:39:20.889562+00:00
-- url     : https://prove2.me/submissions/b6384535-7f2d-4077-b711-d8b25ca206d8

import Mathlib
import Theorems.hex_01.hex_a5.Thm_IntroDelayAMDP_Infra_run_invariants
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy
import Definitions.hex_a9.hex_18.Def_IntroDelayAMDP_regTerm
import Definitions.hex_43.hex_d2.Def_IntroDelayAMDP_occS
import Definitions.hex_c0.hex_03.Def_IntroDelayAMDP_alg1Ind
import Definitions.hex_56.hex_01.Def_IntroDelayAMDP_alg1Conf
import Definitions.hex_f0.hex_85.Def_IntroDelayAMDP_occ
import Theorems.hex_0b.hex_24.Thm_IntroDelayAMDP_Infra_tape_measurability
import Theorems.hex_67.hex_7b.Thm_IntroDelayAMDP_Infra_traj_condExp
import Theorems.hex_41.hex_29.Thm_IntroDelayAMDP_Infra_trajProb_sums
import Definitions.hex_ca.hex_a0.Def_IntroDelayAMDP_tapeMeasure
import Definitions.hex_33.hex_b5.Def_IntroDelayAMDP_qLow
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Theorems.hex_6e.hex_d3.Thm_IntroDelayAMDP_lemma_D_1
import Definitions.hex_56.hex_ee.Def_IntroDelayAMDP_goodEvent
import Definitions.hex_9a.hex_c5.Def_IntroDelayAMDP_bonus1
import Definitions.hex_79.hex_8c.Def_IntroDelayAMDP_alg1QLow
import Theorems.hex_d0.hex_53.Thm_IntroDelayAMDP_Aux_A9_attempt_conc
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace IntroDelayAMDP.A11
open Finset
noncomputable def sm {A : Type} [Fintype A] (η : ℝ) (g : A → ℝ) (a : A) : ℝ :=
  Real.exp (-η * g a) / ∑ b, Real.exp (-η * g b)
lemma sumexp_pos {A : Type} [Fintype A] [Nonempty A] (η : ℝ) (g : A → ℝ) :
    0 < ∑ b, Real.exp (-η * g b) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
lemma sm_pos {A : Type} [Fintype A] [Nonempty A] (η : ℝ) (g : A → ℝ) (a : A) : 0 < sm η g a :=
  div_pos (Real.exp_pos _) (sumexp_pos η g)
lemma sm_sum {A : Type} [Fintype A] [Nonempty A] (η : ℝ) (g : A → ℝ) : ∑ a, sm η g a = 1 := by
  unfold sm; rw [← Finset.sum_div]; exact div_self (sumexp_pos η g).ne'
lemma sm_le_one {A : Type} [Fintype A] [Nonempty A] (η : ℝ) (g : A → ℝ) (a : A) : sm η g a ≤ 1 := by
  rw [← sm_sum η g]
  exact Finset.single_le_sum (fun b _ => (sm_pos η g b).le) (Finset.mem_univ a)
lemma exp_le_quad (y : ℝ) (hy : y ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 := by
  by_cases h : -1 ≤ y
  · have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_le]; constructor <;> linarith)
    have h2 := (abs_le.mp this).2
    nlinarith
  · push Not at h
    have : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
theorem eg_bound {A : Type} [Fintype A] [Nonempty A] (η : ℝ) (hη : 0 < η)
    (G : ℕ → A → ℝ) (hG0 : ∀ a, G 0 a = 0) (hz : ∀ t a, -1 ≤ η * (G (t + 1) a - G t a))
    (u : A → ℝ) (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∑ a, u a = 1) (T : ℕ) :
    ∑ t ∈ range T, ∑ a, (sm η (G t) a - u a) * (G (t + 1) a - G t a) ≤
      Real.log (Fintype.card A) / η +
        η * ∑ t ∈ range T, ∑ a, sm η (G t) a * (G (t + 1) a - G t a) ^ 2 := by
  set Z : ℕ → ℝ := fun t => ∑ b, Real.exp (-η * G t b) with hZ
  have Zpos : ∀ t, 0 < Z t := fun t => sumexp_pos η (G t)
  have step : ∀ t, Real.log (Z (t + 1)) - Real.log (Z t) ≤
      -η * ∑ a, sm η (G t) a * (G (t + 1) a - G t a) +
        η ^ 2 * ∑ a, sm η (G t) a * (G (t + 1) a - G t a) ^ 2 := by
    intro t
    have hratio : Z (t + 1) / Z t =
        ∑ a, sm η (G t) a * Real.exp (-η * (G (t + 1) a - G t a)) := by
      simp only [hZ, sm]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2; ring
    have hle : Z (t + 1) / Z t ≤ 1 + (-η * ∑ a, sm η (G t) a * (G (t + 1) a - G t a) +
        η ^ 2 * ∑ a, sm η (G t) a * (G (t + 1) a - G t a) ^ 2) := by
      rw [hratio]
      have : ∑ a, sm η (G t) a * Real.exp (-η * (G (t + 1) a - G t a)) ≤
          ∑ a, sm η (G t) a * (1 + (-η * (G (t + 1) a - G t a)) +
            (-η * (G (t + 1) a - G t a)) ^ 2) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        exact mul_le_mul_of_nonneg_left (exp_le_quad _ (by linarith [hz t a]))
          (sm_pos η (G t) a).le
      refine this.trans (le_of_eq ?_)
      have hs := sm_sum η (G t)
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have e1 : ∑ x, sm η (G t) x * 1 = 1 := by simp [hs]
      rw [e1, add_assoc]; congr 2
      · refine Finset.sum_congr rfl (fun a _ => ?_); ring
      · refine Finset.sum_congr rfl (fun a _ => ?_); ring
    rw [← Real.log_div (Zpos _).ne' (Zpos _).ne']
    have hpos : 0 < Z (t + 1) / Z t := div_pos (Zpos _) (Zpos _)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have tele : Real.log (Z T) - Real.log (Z 0) ≤
      ∑ t ∈ range T, (-η * ∑ a, sm η (G t) a * (G (t + 1) a - G t a) +
        η ^ 2 * ∑ a, sm η (G t) a * (G (t + 1) a - G t a) ^ 2) := by
    rw [← Finset.sum_range_sub (fun t => Real.log (Z t))]
    exact Finset.sum_le_sum (fun t _ => step t)
  have hZ0 : Z 0 = Fintype.card A := by simp [hZ, hG0]
  have hlow : -η * ∑ a, u a * G T a ≤ Real.log (Z T) := by
    have : ∀ a, -η * G T a ≤ Real.log (Z T) := by
      intro a
      rw [← Real.log_exp (-η * G T a)]
      exact Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun b => Real.exp (-η * G T b))
          (fun b _ => (Real.exp_pos _).le) (Finset.mem_univ a))
    calc -η * ∑ a, u a * G T a = ∑ a, u a * (-η * G T a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
      _ ≤ ∑ a, u a * Real.log (Z T) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (this a) (hu0 a))
      _ = Real.log (Z T) := by rw [← Finset.sum_mul, hu1, one_mul]
  have hGT : ∑ a, u a * G T a = ∑ t ∈ range T, ∑ a, u a * (G (t + 1) a - G t a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun t => G t a), hG0, sub_zero]
  rw [hZ0] at tele
  have key : η * (∑ t ∈ range T, ∑ a, (sm η (G t) a - u a) * (G (t + 1) a - G t a)) ≤
      Real.log (Fintype.card A) +
        η * (η * ∑ t ∈ range T, ∑ a, sm η (G t) a * (G (t + 1) a - G t a) ^ 2) := by
    have e1 : ∑ t ∈ range T, ∑ a, (sm η (G t) a - u a) * (G (t + 1) a - G t a) =
        ∑ t ∈ range T, ∑ a, sm η (G t) a * (G (t + 1) a - G t a) -
          ∑ t ∈ range T, ∑ a, u a * (G (t + 1) a - G t a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_); ring
    rw [e1, ← hGT]
    have e2 : ∑ t ∈ range T, (-η * ∑ a, sm η (G t) a * (G (t + 1) a - G t a) +
        η ^ 2 * ∑ a, sm η (G t) a * (G (t + 1) a - G t a) ^ 2) =
        -η * ∑ t ∈ range T, ∑ a, sm η (G t) a * (G (t + 1) a - G t a) +
          η * (η * ∑ t ∈ range T, ∑ a, sm η (G t) a * (G (t + 1) a - G t a) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [e2] at tele
    nlinarith
  rw [div_add' _ _ _ hη.ne', le_div_iff₀ hη]
  linarith [key]
lemma sm_step {A : Type} [Fintype A] [Nonempty A] (η : ℝ) (hη : 0 ≤ η) (g z : A → ℝ)
    (lo hi : ℝ) (hz : ∀ a, lo ≤ z a ∧ z a ≤ hi) (a : A) :
    Real.exp (-(η * (hi - lo))) * sm η g a ≤ sm η (fun b => g b + z b) a ∧
      sm η (fun b => g b + z b) a ≤ Real.exp (η * (hi - lo)) * sm η g a := by
  have hS := sumexp_pos η g
  have hS' := sumexp_pos η (fun b => g b + z b)
  have hden1 : ∑ b, Real.exp (-η * (g b + z b)) ≤ Real.exp (-η * lo) * ∑ b, Real.exp (-η * g b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [(hz b).1]
  have hden2 : Real.exp (-η * hi) * ∑ b, Real.exp (-η * g b) ≤ ∑ b, Real.exp (-η * (g b + z b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [(hz b).2]
  have hnum1 : Real.exp (-η * hi) * Real.exp (-η * g a) ≤ Real.exp (-η * (g a + z a)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [(hz a).2]
  have hnum2 : Real.exp (-η * (g a + z a)) ≤ Real.exp (-η * lo) * Real.exp (-η * g a) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [(hz a).1]
  unfold sm
  constructor
  · rw [le_div_iff₀ hS']
    calc Real.exp (-(η * (hi - lo))) * (Real.exp (-η * g a) / ∑ b, Real.exp (-η * g b)) *
          ∑ b, Real.exp (-η * (g b + z b))
        ≤ Real.exp (-(η * (hi - lo))) * (Real.exp (-η * g a) / ∑ b, Real.exp (-η * g b)) *
          (Real.exp (-η * lo) * ∑ b, Real.exp (-η * g b)) :=
          mul_le_mul_of_nonneg_left hden1 (by positivity)
      _ = Real.exp (-η * hi) * Real.exp (-η * g a) := by
          field_simp; (try simp only [← Real.exp_add]); congr 1; ring
      _ ≤ _ := hnum1
  · rw [div_le_iff₀ hS']
    calc Real.exp (-η * (g a + z a)) ≤ Real.exp (-η * lo) * Real.exp (-η * g a) := hnum2
      _ = Real.exp (η * (hi - lo)) * (Real.exp (-η * g a) / ∑ b, Real.exp (-η * g b)) *
          (Real.exp (-η * hi) * ∑ b, Real.exp (-η * g b)) := by
          field_simp; (try simp only [← Real.exp_add]); congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden2 (by positivity)
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open Classical Finset IntroDelayAMDP
section occ
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
lemma row_le_one (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (s : St) (a : A) : ∑ s', P s a s' ≤ 1 := by
  by_cases h : L.layer s + 1 < H
  · exact (hP.2.2 s a h).le
  · have : ∀ s', P s a s' = 0 := by
      intro s'; by_contra hne
      have := hP.2.1 s a s' hne
      have := L.layer_lt s'; omega
    simp [this]
lemma occIter_nonneg (P : St → A → St → ℝ) (hP : ∀ s a s', 0 ≤ P s a s') (π : St → A → ℝ)
    (hπ : ∀ s a, 0 ≤ π s a) (s0 : St) : ∀ n s, 0 ≤ occIter P π s0 n s := by
  intro n; induction n with
  | zero => intro s; simp only [occIter]; split_ifs <;> norm_num
  | succ n ih =>
    intro s'; simp only [occIter]
    exact Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun a _ =>
      mul_nonneg (mul_nonneg (ih s) (hπ s a)) (hP s a s')))
lemma occIter_sum_le (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) (s0 : St) : ∀ n, ∑ s, occIter P π s0 n s ≤ 1 := by
  intro n; induction n with
  | zero => simp [occIter]
  | succ n ih =>
    simp only [occIter]
    rw [Finset.sum_comm]
    calc ∑ s, ∑ s', ∑ a, occIter P π s0 n s * π s a * P s a s'
        = ∑ s, occIter P π s0 n s * ∑ a, π s a * ∑ s', P s a s' := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s' _ => ?_); ring
      _ ≤ ∑ s, occIter P π s0 n s * 1 := by
          refine Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left ?_
            (occIter_nonneg P hP.1 π (fun s a => (hπ s).1 a) s0 n s))
          calc ∑ a, π s a * ∑ s', P s a s' ≤ ∑ a, π s a * 1 :=
                Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                  (row_le_one L P hP s a) ((hπ s).1 a))
            _ = 1 := by simp [(hπ s).2]
      _ ≤ 1 := by simpa using ih
lemma occS_nonneg (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) : 0 ≤ occS L P π s :=
  occIter_nonneg P hP.1 π (fun s a => (hπ s).1 a) _ _ _
lemma occS_le_one (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) : occS L P π s ≤ 1 := by
  unfold occS
  have h1 : occIter P π L.s0 (L.layer s) s ≤ ∑ s', occIter P π L.s0 (L.layer s) s' :=
    Finset.single_le_sum (f := fun s' => occIter P π L.s0 (L.layer s) s')
      (fun s' _ => occIter_nonneg P hP.1 π (fun s a => (hπ s).1 a) _ _ _) (Finset.mem_univ s)
  exact h1.trans (occIter_sum_le L P hP π hπ L.s0 (L.layer s))
lemma occS_sum_le (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) : ∑ s, occS L P π s ≤ H := by
  have hnn := occIter_nonneg P hP.1 π (fun s a => (hπ s).1 a) L.s0
  calc ∑ s, occS L P π s ≤ ∑ s, ∑ h ∈ range H, occIter P π L.s0 h s := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        exact Finset.single_le_sum (f := fun h => occIter P π L.s0 h s) (fun h _ => hnn h s)
          (Finset.mem_range.mpr (L.layer_lt s))
    _ = ∑ h ∈ range H, ∑ s, occIter P π L.s0 h s := Finset.sum_comm
    _ ≤ ∑ h ∈ range H, (1 : ℝ) := Finset.sum_le_sum (fun h _ => occIter_sum_le L P hP π hπ _ h)
    _ = H := by simp
end occ
section bonus
variable {St A : Type} [Fintype St] [Fintype A] {H : ℕ}
lemma bonus_bounds (c1 η θ : ℝ) (π : St → A → ℝ) (hπ : IsPolicy π) (q : St → A → ℝ)
    (hθ : 0 < θ) (hc0 : 0 ≤ c1 * η * (H : ℝ) ^ 3) (hc : c1 * η * (H : ℝ) ^ 3 ≤ H * θ) (s : St) :
    0 ≤ bonus c1 η θ H π q s ∧ bonus c1 η θ H π q s ≤ H := by
  have hterm : ∀ a, 0 ≤ (if θ ≤ q s a then c1 * η * (H : ℝ) ^ 3 / q s a else (H : ℝ)) ∧
      (if θ ≤ q s a then c1 * η * (H : ℝ) ^ 3 / q s a else (H : ℝ)) ≤ H := by
    intro a
    split_ifs with h
    · have hq : 0 < q s a := lt_of_lt_of_le hθ h
      refine ⟨div_nonneg hc0 hq.le, ?_⟩
      rw [div_le_iff₀ hq]
      calc c1 * η * (H : ℝ) ^ 3 ≤ H * θ := hc
        _ ≤ H * q s a := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    · exact ⟨Nat.cast_nonneg _, le_refl _⟩
  unfold bonus
  constructor
  · exact Finset.sum_nonneg (fun a _ => mul_nonneg ((hπ s).1 a) (hterm a).1)
  · calc ∑ a, π s a * _ ≤ ∑ a, π s a * (H : ℝ) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hterm a).2 ((hπ s).1 a))
      _ = H := by rw [← Finset.sum_mul, (hπ s).2, one_mul]
lemma bonusIter_bounds [DecidableEq St] (L : LayeredSpace St H) (cs : Set (St → A → St → ℝ))
    (hcs : ∀ P' ∈ cs, IsTransition L P') (π : St → A → ℝ) (hπ : IsPolicy π) (b : St → ℝ)
    (hb : ∀ s, 0 ≤ b s ∧ b s ≤ H) :
    ∀ n s a, 0 ≤ bonusIter cs π b n s a ∧ bonusIter cs π b n s a ≤ n * H := by
  intro n; induction n with
  | zero => intro s a; simp [bonusIter]
  | succ n ih =>
    intro s a
    simp only [bonusIter]
    have hf : ∀ P' : cs, 0 ≤ ∑ s', (P' : St → A → St → ℝ) s a s' *
        ∑ a', π s' a' * bonusIter cs π b n s' a' ∧
        ∑ s', (P' : St → A → St → ℝ) s a s' * ∑ a', π s' a' * bonusIter cs π b n s' a' ≤ n * H := by
      intro P'
      have hT := hcs P'.1 P'.2
      have hin : ∀ s', 0 ≤ ∑ a', π s' a' * bonusIter cs π b n s' a' ∧
          ∑ a', π s' a' * bonusIter cs π b n s' a' ≤ n * H := by
        intro s'
        refine ⟨Finset.sum_nonneg (fun a' _ => mul_nonneg ((hπ s').1 a') (ih s' a').1), ?_⟩
        calc ∑ a', π s' a' * bonusIter cs π b n s' a' ≤ ∑ a', π s' a' * (n * H) :=
              Finset.sum_le_sum (fun a' _ => mul_le_mul_of_nonneg_left (ih s' a').2 ((hπ s').1 a'))
          _ = n * H := by rw [← Finset.sum_mul, (hπ s').2, one_mul]
      refine ⟨Finset.sum_nonneg (fun s' _ => mul_nonneg (hT.1 s a s') (hin s').1), ?_⟩
      calc ∑ s', (P' : St → A → St → ℝ) s a s' * ∑ a', π s' a' * bonusIter cs π b n s' a'
          ≤ ∑ s', (P' : St → A → St → ℝ) s a s' * (n * H) :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hin s').2 (hT.1 s a s'))
        _ = (∑ s', (P' : St → A → St → ℝ) s a s') * (n * H) := by rw [Finset.sum_mul]
        _ ≤ 1 * (n * H) := mul_le_mul_of_nonneg_right (row_le_one L _ hT s a) (by positivity)
        _ = n * H := one_mul _
    have h1 : 0 ≤ ⨆ P' : cs, ∑ s', (P' : St → A → St → ℝ) s a s' *
        ∑ a', π s' a' * bonusIter cs π b n s' a' := Real.iSup_nonneg (fun P' => (hf P').1)
    have h2 : (⨆ P' : cs, ∑ s', (P' : St → A → St → ℝ) s a s' *
        ∑ a', π s' a' * bonusIter cs π b n s' a') ≤ n * H :=
      Real.iSup_le (fun P' => (hf P').2) (by positivity)
    constructor
    · linarith [(hb s).1]
    · push_cast; linarith [(hb s).2]
lemma bonusQ_bounds [DecidableEq St] (L : LayeredSpace St H) (cs : Set (St → A → St → ℝ))
    (hcs : ∀ P' ∈ cs, IsTransition L P') (π : St → A → ℝ) (hπ : IsPolicy π) (b : St → ℝ)
    (hb : ∀ s, 0 ≤ b s ∧ b s ≤ H) (s : St) (a : A) :
    0 ≤ bonusQ L cs π b s a ∧ bonusQ L cs π b s a ≤ (H : ℝ) ^ 2 := by
  have := bonusIter_bounds L cs hcs π hπ b hb (H - L.layer s) s a
  refine ⟨this.1, this.2.trans ?_⟩
  have : ((H - L.layer s : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le _ _
  nlinarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
end bonus
section run
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
  (ω : Tape St A K H)
lemma rs_succ (κ : ℕ) : runState L P ℓ p ω (κ + 1) =
    algStep L P ℓ p (Classical.arbitrary A) (runState L P ℓ p ω κ) κ (coins ω κ) := rfl
lemma w_count : ∀ κ k s a, k < κ → (runState L P ℓ p ω κ).w k s a =
    ((Finset.Ioo k κ).filter (fun κ' => (runState L P ℓ p ω κ').active k s a)).card := by
  intro κ; induction κ with
  | zero => intro k s a h; omega
  | succ κ ih =>
    intro k s a hk
    rw [rs_succ]
    show (if k = κ then 0 else (if (runState L P ℓ p ω κ).active k s a then
      (runState L P ℓ p ω κ).w k s a + 1 else (runState L P ℓ p ω κ).w k s a)) = _
    by_cases hkk : k = κ
    · subst hkk; rw [if_pos rfl]
      have : Finset.Ioo k (k + 1) = ∅ := by ext x; simp
      rw [this]; rfl
    · rw [if_neg hkk]
      have hlt : k < κ := by omega
      have hset : Finset.Ioo k (κ + 1) = insert κ (Finset.Ioo k κ) := by
        ext x; simp; omega
      rw [hset, Finset.filter_insert, ih k s a hlt]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
lemma alg1Policy_eq (k : ℕ) (s : St) (a : A) :
    alg1Policy L P ℓ p ω k s a = sm p.eta ((runState L P ℓ p ω k).cumG s) a := rfl
lemma alg1Policy_isPolicy (k : ℕ) : IsPolicy (alg1Policy L P ℓ p ω k) := fun s =>
  ⟨fun a => (sm_pos _ _ a).le, sm_sum _ _⟩
lemma alg1Policy_pos (k : ℕ) (s : St) (a : A) : 0 < alg1Policy L P ℓ p ω k s a := sm_pos _ _ a
lemma lossToGo_bounds (k : ℕ) (hk : k < K) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (τ : ℕ → St × A) (h : ℕ) : 0 ≤ lossToGo (ℓ k) H τ h ∧ lossToGo (ℓ k) H τ h ≤ H := by
  unfold lossToGo
  refine ⟨Finset.sum_nonneg (fun i _ => (hℓ k hk _ _).1), ?_⟩
  calc ∑ h' ∈ Finset.Ico h H, ℓ k (τ h').1 (τ h').2 ≤ ∑ h' ∈ Finset.Ico h H, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => (hℓ k hk _ _).2)
    _ = (Finset.Ico h H).card := by simp
    _ ≤ H := by exact_mod_cast (Nat.card_Ico h H).le.trans (Nat.sub_le _ _)
end run
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open Classical Finset IntroDelayAMDP
structure PH (p : AlgParams) (H : ℕ) : Prop where
  eta_pos : 0 < p.eta
  theta_pos : 0 < p.theta
  nu_nonneg : 0 ≤ p.nu
  M_pos : 1 ≤ p.M
  c1_nonneg : 0 ≤ p.c1 * p.eta * (H : ℝ) ^ 3
  c1_le : p.c1 * p.eta * (H : ℝ) ^ 3 ≤ H * p.theta
  etaH : p.eta * (H : ℝ) ^ 2 ≤ 1
  stab : Real.exp (p.M * (p.eta * ((p.nu + 1) * H / 2 + (H : ℝ) ^ 2))) ≤ 2
section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
  (ω : Tape St A K H)
noncomputable def gfun (t : ℕ) (s : St) (a : A) : ℝ :=
  (runState L P ℓ p ω (t + 1)).cumG s a - (runState L P ℓ p ω t).cumG s a
noncomputable def Xfun (t : ℕ) (s : St) (a : A) : ℝ :=
  ∑ k ∈ range t, if (runState L P ℓ p ω t).active k s a then (runState L P ℓ p ω K).piece k s a
    else 0
lemma gfun_eq (hp : PH p H) (t : ℕ) (ht : t < K) (s : St) (a : A) :
    gfun L P ℓ p ω t s a = -alg1BonusQ L P ℓ p ω t s a + Xfun L P ℓ p ω t s a := by
  have := (Infra.run_invariants L P ℓ p hp.M_pos hp.nu_nonneg ω).2.2.2.2.2.2.2.2.1 t s a ht
  unfold gfun Xfun; rw [this]; ring
lemma bonusQ_bd (hp : PH p H) (t : ℕ) (s : St) (a : A) :
    0 ≤ alg1BonusQ L P ℓ p ω t s a ∧ alg1BonusQ L P ℓ p ω t s a ≤ (H : ℝ) ^ 2 :=
  bonusQ_bounds L _ (fun P' h => h.1) _ (alg1Policy_isPolicy L P ℓ p ω t) _
    (fun s => bonus_bounds _ _ _ _ (alg1Policy_isPolicy L P ℓ p ω t) _ hp.theta_pos
      hp.c1_nonneg hp.c1_le s) s a
lemma piece_bd (hp : PH p H) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (k : ℕ) (hk : k < K) (s : St) (a : A) :
    0 ≤ (runState L P ℓ p ω K).piece k s a ∧ (runState L P ℓ p ω K).piece k s a ≤ H / 2 := by
  rw [(Infra.run_invariants L P ℓ p hp.M_pos hp.nu_nonneg ω).2.2.2.2.2.2.1 k s a hk]
  split_ifs
  · have := lossToGo_bounds (H := H) ℓ k hk hℓ (alg1Traj L P ℓ p ω k) (L.layer s)
    constructor <;> linarith
  · constructor <;> positivity
lemma act_lt (hp : PH p H) {κ k : ℕ} {s : St} {a : A}
    (h : (runState L P ℓ p ω κ).active k s a) : k < κ :=
  ((Infra.run_invariants L P ℓ p hp.M_pos hp.nu_nonneg ω).1 κ k s a h).1
lemma Xfun_bd (hp : PH p H) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (t : ℕ) (ht : t < K) (s : St) (a : A) :
    0 ≤ Xfun L P ℓ p ω t s a ∧ Xfun L P ℓ p ω t s a ≤ (p.nu + 1) * H / 2 := by
  unfold Xfun
  rw [← Finset.sum_filter]
  have hpc : ∀ k ∈ (range t).filter (fun k => (runState L P ℓ p ω t).active k s a),
      0 ≤ (runState L P ℓ p ω K).piece k s a ∧ (runState L P ℓ p ω K).piece k s a ≤ H / 2 := by
    intro k hk
    have : k < t := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact piece_bd L P ℓ p ω hp hℓ k (by omega) s a
  refine ⟨Finset.sum_nonneg (fun k hk => (hpc k hk).1), ?_⟩
  have hcard := (Infra.run_invariants L P ℓ p hp.M_pos hp.nu_nonneg ω).2.1 t s a
  calc ∑ k ∈ (range t).filter (fun k => (runState L P ℓ p ω t).active k s a),
        (runState L P ℓ p ω K).piece k s a
      ≤ ∑ k ∈ (range t).filter (fun k => (runState L P ℓ p ω t).active k s a), ((H : ℝ) / 2) :=
        Finset.sum_le_sum (fun k hk => (hpc k hk).2)
    _ = (((range t).filter (fun k => (runState L P ℓ p ω t).active k s a)).card : ℝ) * (H / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p.nu + 1) * (H / 2) := mul_le_mul_of_nonneg_right hcard.le (by positivity)
    _ = (p.nu + 1) * H / 2 := by ring
lemma gfun_bd (hp : PH p H) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (t : ℕ) (ht : t < K) (s : St) (a : A) :
    -((H : ℝ) ^ 2) ≤ gfun L P ℓ p ω t s a ∧ gfun L P ℓ p ω t s a ≤ (p.nu + 1) * H / 2 := by
  rw [gfun_eq L P ℓ p ω hp t ht]
  have h1 := bonusQ_bd L P ℓ p ω hp t s a
  have h2 := Xfun_bd L P ℓ p ω hp hℓ t ht s a
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
lemma pol_stab (hp : PH p H) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (t : ℕ) (s : St) (a : A) : ∀ n, t + n ≤ K →
    Real.exp (-(n * (p.eta * ((p.nu + 1) * H / 2 + (H : ℝ) ^ 2)))) *
        alg1Policy L P ℓ p ω t s a ≤ alg1Policy L P ℓ p ω (t + n) s a ∧
      alg1Policy L P ℓ p ω (t + n) s a ≤
        Real.exp (n * (p.eta * ((p.nu + 1) * H / 2 + (H : ℝ) ^ 2))) * alg1Policy L P ℓ p ω t s a := by
  set R := p.eta * ((p.nu + 1) * H / 2 + (H : ℝ) ^ 2) with hR
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hpos := alg1Policy_pos L P ℓ p ω t s a
    have key : alg1Policy L P ℓ p ω (t + (n + 1)) s a =
        sm p.eta (fun b => (runState L P ℓ p ω (t + n)).cumG s b + gfun L P ℓ p ω (t + n) s b) a := by
      rw [alg1Policy_eq]; congr 1; funext b; unfold gfun
      rw [show t + n + 1 = t + (n + 1) by omega]; ring
    have hst := sm_step p.eta hp.eta_pos.le ((runState L P ℓ p ω (t + n)).cumG s)
      (gfun L P ℓ p ω (t + n) s) (-((H : ℝ) ^ 2)) ((p.nu + 1) * H / 2)
      (fun b => gfun_bd L P ℓ p ω hp hℓ (t + n) (by omega) s b) a
    rw [← alg1Policy_eq] at hst
    rw [key]
    have e : p.eta * ((p.nu + 1) * H / 2 - -((H : ℝ) ^ 2)) = R := by rw [hR]; ring
    rw [e] at hst
    rw [Nat.cast_succ]
    constructor
    · calc Real.exp (-((n + 1) * R)) * alg1Policy L P ℓ p ω t s a
          = Real.exp (-R) * (Real.exp (-(n * R)) * alg1Policy L P ℓ p ω t s a) := by
            rw [show Real.exp (-(((n : ℝ) + 1) * R)) = Real.exp (-R) * Real.exp (-(n * R)) by
              rw [← Real.exp_add]; congr 1; ring]; ring
        _ ≤ Real.exp (-R) * alg1Policy L P ℓ p ω (t + n) s a :=
            mul_le_mul_of_nonneg_left ih1 (Real.exp_pos _).le
        _ ≤ _ := hst.1
    · calc _ ≤ Real.exp R * alg1Policy L P ℓ p ω (t + n) s a := hst.2
        _ ≤ Real.exp R * (Real.exp (n * R) * alg1Policy L P ℓ p ω t s a) :=
            mul_le_mul_of_nonneg_left ih2 (Real.exp_pos _).le
        _ = Real.exp ((n + 1) * R) * alg1Policy L P ℓ p ω t s a := by
            rw [show Real.exp (((n : ℝ) + 1) * R) = Real.exp R * Real.exp (n * R) by
              rw [← Real.exp_add]; congr 1; ring]; ring
noncomputable def Aset (k : ℕ) (s : St) (a : A) : Finset ℕ :=
  (range K).filter (fun t => (runState L P ℓ p ω t).active k s a)
lemma card_Aset (hp : PH p H) (k : ℕ) (hk : k < K) (s : St) (a : A) :
    (Aset L P ℓ p ω k s a).card = alg1WHat L P ℓ p ω k s a := by
  unfold alg1WHat Aset
  rw [w_count L P ℓ p ω K k s a hk]
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨act_lt L P ℓ p ω hp h2, h1⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3⟩
lemma mem_Aset (hp : PH p H) {k t : ℕ} {s : St} {a : A}
    (ht : t ∈ Aset L P ℓ p ω k s a) :
    k < t ∧ t < K ∧ t ≤ k + p.M ∧ t ≤ k + alg1WHat L P ℓ p ω k s a := by
  simp only [Aset, Finset.mem_filter, Finset.mem_range] at ht
  have h1 := (Infra.run_invariants L P ℓ p hp.M_pos hp.nu_nonneg ω).1 t k s a ht.2
  have h3 := ((Infra.run_invariants L P ℓ p hp.M_pos hp.nu_nonneg ω).2.2.1 t k s a h1.1 ht.1).mp ht.2
  exact ⟨h1.1, ht.1, h1.2.1, h3.2⟩
lemma swap_sum (hp : PH p H) (s : St) (a : A) (f : ℕ → ℝ) :
    ∑ t ∈ range K, f t * (∑ k ∈ range t, if (runState L P ℓ p ω t).active k s a then
        (runState L P ℓ p ω K).piece k s a else 0) =
      ∑ k ∈ range K, (runState L P ℓ p ω K).piece k s a *
        ∑ t ∈ Aset L P ℓ p ω k s a, f t := by
  have h1 : ∀ t ∈ range K, (∑ k ∈ range t, if (runState L P ℓ p ω t).active k s a then
      (runState L P ℓ p ω K).piece k s a else 0) =
      ∑ k ∈ range K, if (runState L P ℓ p ω t).active k s a then
        (runState L P ℓ p ω K).piece k s a else 0 := by
    intro t ht
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_range] at *; omega
    · intro x _ hx
      have : ¬ (runState L P ℓ p ω t).active x s a := by
        intro h; have := act_lt L P ℓ p ω hp h; simp only [Finset.mem_range] at hx; omega
      simp [this]
  rw [Finset.sum_congr rfl (fun t ht => by rw [h1 t ht])]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold Aset
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split_ifs <;> ring
end
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open Classical Finset IntroDelayAMDP
section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
  (ω : Tape St A K H)
lemma state_ident (hp : PH p H) (s : St) (u : A → ℝ) :
    ∑ k ∈ range K, ∑ a, (alg1Policy L P ℓ p ω k s a - u a) *
        (alg1QHat L P ℓ p ω k s a - alg1BonusQ L P ℓ p ω k s a) =
      ∑ t ∈ range K, ∑ a, (alg1Policy L P ℓ p ω t s a - u a) * gfun L P ℓ p ω t s a +
      ∑ k ∈ range K, ∑ a, (runState L P ℓ p ω K).piece k s a *
        ∑ t ∈ Aset L P ℓ p ω k s a, (alg1Policy L P ℓ p ω k s a - alg1Policy L P ℓ p ω t s a) := by
  set π := alg1Policy L P ℓ p ω with hπ
  set pc := fun k a => (runState L P ℓ p ω K).piece k s a with hpc
  have hg : ∀ t ∈ range K, ∑ a, (π t s a - u a) * gfun L P ℓ p ω t s a =
      ∑ a, (π t s a - u a) * (-alg1BonusQ L P ℓ p ω t s a) +
        ∑ a, (π t s a - u a) * Xfun L P ℓ p ω t s a := by
    intro t ht
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [gfun_eq L P ℓ p ω hp t (Finset.mem_range.mp ht)]; ring
  rw [Finset.sum_congr rfl hg, Finset.sum_add_distrib]
  have hX : ∑ t ∈ range K, ∑ a, (π t s a - u a) * Xfun L P ℓ p ω t s a =
      ∑ k ∈ range K, ∑ a, pc k a * ((alg1WHat L P ℓ p ω k s a : ℝ) * (π k s a - u a) -
        ∑ t ∈ Aset L P ℓ p ω k s a, (π k s a - π t s a)) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := range K) (t := univ)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold Xfun
    rw [swap_sum L P ℓ p ω hp s a (fun t => π t s a - u a)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    congr 1
    rw [← card_Aset L P ℓ p ω hp k (Finset.mem_range.mp hk) s a]
    have : ∑ t ∈ Aset L P ℓ p ω k s a, (π t s a - u a) =
        ∑ t ∈ Aset L P ℓ p ω k s a, ((π k s a - u a) - (π k s a - π t s a)) :=
      Finset.sum_congr rfl (fun t _ => by ring)
    rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hX]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  show (π k s a - u a) * ((runState L P ℓ p ω K).piece k s a * (alg1WHat L P ℓ p ω k s a : ℝ) -
    alg1BonusQ L P ℓ p ω k s a) = _
  simp only [hpc]; ring
lemma state_bound (hp : PH p H) (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (s : St) (u : A → ℝ) (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∑ a, u a = 1) :
    ∑ k ∈ range K, ∑ a, (alg1Policy L P ℓ p ω k s a - u a) *
        (alg1QHat L P ℓ p ω k s a - alg1BonusQ L P ℓ p ω k s a) ≤
      Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 4 * K +
      p.eta * (H : ℝ) ^ 2 * ∑ k ∈ range K, ∑ a, alg1Policy L P ℓ p ω k s a *
        ((p.nu + 1) * (alg1WHat L P ℓ p ω k s a : ℝ) +
          ((p.nu + 1) + 2 * H) / 4 * (alg1WHat L P ℓ p ω k s a : ℝ) ^ 2) := by
  set π := alg1Policy L P ℓ p ω with hπ
  set R := p.eta * ((p.nu + 1) * H / 2 + (H : ℝ) ^ 2) with hR
  have hη := hp.eta_pos
  have hRnn : 0 ≤ R := by rw [hR]; have := hp.nu_nonneg; positivity
  rw [state_ident L P ℓ p ω hp s u]
  have hup : ∀ k ∈ range K, ∀ a, ∀ t ∈ Aset L P ℓ p ω k s a, π t s a ≤ 2 * π k s a := by
    intro k hk a t ht
    obtain ⟨h1, h2, h3, h4⟩ := mem_Aset L P ℓ p ω hp ht
    have := (pol_stab L P ℓ p ω hp hℓ k s a (t - k) (by omega)).2
    rw [show k + (t - k) = t by omega] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (alg1Policy_pos L P ℓ p ω k s a).le)
    refine le_trans (Real.exp_le_exp.mpr ?_) hp.stab
    have : ((t - k : ℕ) : ℝ) ≤ p.M := by exact_mod_cast (by omega : t - k ≤ p.M)
    exact mul_le_mul_of_nonneg_right this hRnn
  have hdown : ∀ k ∈ range K, ∀ a, ∀ t ∈ Aset L P ℓ p ω k s a,
      π k s a - π t s a ≤ (alg1WHat L P ℓ p ω k s a : ℝ) * R * π k s a := by
    intro k hk a t ht
    obtain ⟨h1, h2, h3, h4⟩ := mem_Aset L P ℓ p ω hp ht
    have := (pol_stab L P ℓ p ω hp hℓ k s a (t - k) (by omega)).1
    rw [show k + (t - k) = t by omega] at this
    have hw : ((t - k : ℕ) : ℝ) ≤ alg1WHat L P ℓ p ω k s a := by
      exact_mod_cast (by omega : t - k ≤ alg1WHat L P ℓ p ω k s a)
    have hexp := Real.add_one_le_exp (-(((t - k : ℕ) : ℝ) * R))
    have hpk := alg1Policy_pos L P ℓ p ω k s a
    have : (1 - ((t - k : ℕ) : ℝ) * R) * π k s a ≤ π t s a := by
      refine le_trans ?_ this
      exact mul_le_mul_of_nonneg_right (by linarith) hpk.le
    nlinarith [mul_le_mul_of_nonneg_right hw hRnn]
  set G : ℕ → A → ℝ := fun t a => (runState L P ℓ p ω (min t K)).cumG s a with hG
  have hG0 : ∀ a, G 0 a = 0 := fun a => by
    simp only [hG, Nat.zero_min]
    exact (Infra.run_invariants L P ℓ p hp.M_pos hp.nu_nonneg ω).2.2.2.2.2.2.2.2.2.1 s a
  have hGd : ∀ t < K, ∀ a, G (t + 1) a - G t a = gfun L P ℓ p ω t s a := by
    intro t ht a; simp only [hG, gfun]
    rw [Nat.min_eq_left (by omega : t + 1 ≤ K), Nat.min_eq_left (by omega : t ≤ K)]
  have hGs : ∀ t < K, ∀ a, sm p.eta (G t) a = π t s a := by
    intro t ht a; simp only [hG]; rw [Nat.min_eq_left (by omega : t ≤ K)]; rfl
  have hz : ∀ t a, -1 ≤ p.eta * (G (t + 1) a - G t a) := by
    intro t a
    by_cases ht : t < K
    · rw [hGd t ht a]
      have := (gfun_bd L P ℓ p ω hp hℓ t ht s a).1
      have := hp.etaH
      nlinarith
    · simp only [hG]
      rw [Nat.min_eq_right (by omega : K ≤ t + 1), Nat.min_eq_right (by omega : K ≤ t)]
      simp
  have hEG := eg_bound p.eta hη G hG0 hz u hu0 hu1 K
  have hEG' : ∑ t ∈ range K, ∑ a, (π t s a - u a) * gfun L P ℓ p ω t s a ≤
      Real.log (Fintype.card A) / p.eta +
        p.eta * ∑ t ∈ range K, ∑ a, π t s a * gfun L P ℓ p ω t s a ^ 2 := by
    have e1 : ∑ t ∈ range K, ∑ a, (π t s a - u a) * gfun L P ℓ p ω t s a =
        ∑ t ∈ range K, ∑ a, (sm p.eta (G t) a - u a) * (G (t + 1) a - G t a) := by
      refine Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (fun a _ => ?_))
      rw [hGs t (Finset.mem_range.mp ht), hGd t (Finset.mem_range.mp ht)]
    have e2 : ∑ t ∈ range K, ∑ a, π t s a * gfun L P ℓ p ω t s a ^ 2 =
        ∑ t ∈ range K, ∑ a, sm p.eta (G t) a * (G (t + 1) a - G t a) ^ 2 := by
      refine Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (fun a _ => ?_))
      rw [hGs t (Finset.mem_range.mp ht), hGd t (Finset.mem_range.mp ht)]
    rw [e1, e2]; exact hEG
  have hsq : ∀ t ∈ range K, ∀ a, gfun L P ℓ p ω t s a ^ 2 ≤
      2 * (H : ℝ) ^ 4 + (p.nu + 1) * H * Xfun L P ℓ p ω t s a := by
    intro t ht a
    have ht' := Finset.mem_range.mp ht
    rw [gfun_eq L P ℓ p ω hp t ht']
    have h1 := bonusQ_bd L P ℓ p ω hp t s a
    have h2 := Xfun_bd L P ℓ p ω hp hℓ t ht' s a
    have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    nlinarith [h1.1, h1.2, h2.1, h2.2, mul_nonneg h1.1 h2.1]
  have hXsum : ∀ a, ∑ t ∈ range K, π t s a * Xfun L P ℓ p ω t s a ≤
      H * ∑ k ∈ range K, π k s a * (alg1WHat L P ℓ p ω k s a : ℝ) := by
    intro a
    unfold Xfun
    rw [swap_sum L P ℓ p ω hp s a (fun t => π t s a), Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hpb := piece_bd L P ℓ p ω hp hℓ k (Finset.mem_range.mp hk) s a
    calc (runState L P ℓ p ω K).piece k s a * ∑ t ∈ Aset L P ℓ p ω k s a, π t s a
        ≤ (runState L P ℓ p ω K).piece k s a * ∑ t ∈ Aset L P ℓ p ω k s a, 2 * π k s a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t ht => hup k hk a t ht)) hpb.1
      _ = (runState L P ℓ p ω K).piece k s a * ((alg1WHat L P ℓ p ω k s a : ℝ) * (2 * π k s a)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_Aset L P ℓ p ω hp k (Finset.mem_range.mp hk)]
      _ ≤ (H / 2) * ((alg1WHat L P ℓ p ω k s a : ℝ) * (2 * π k s a)) :=
          mul_le_mul_of_nonneg_right hpb.2
            (mul_nonneg (Nat.cast_nonneg _) (by linarith [alg1Policy_pos L P ℓ p ω k s a]))
      _ = H * (π k s a * (alg1WHat L P ℓ p ω k s a : ℝ)) := by ring
  have hmom : p.eta * ∑ t ∈ range K, ∑ a, π t s a * gfun L P ℓ p ω t s a ^ 2 ≤
      2 * p.eta * (H : ℝ) ^ 4 * K +
        p.eta * (H : ℝ) ^ 2 * ∑ k ∈ range K, ∑ a, π k s a * ((p.nu + 1) * (alg1WHat L P ℓ p ω k s a : ℝ)) := by
    have h1 : ∑ t ∈ range K, ∑ a, π t s a * gfun L P ℓ p ω t s a ^ 2 ≤
        ∑ t ∈ range K, ∑ a, π t s a * (2 * (H : ℝ) ^ 4 + (p.nu + 1) * H * Xfun L P ℓ p ω t s a) :=
      Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_left (hsq t ht a) (alg1Policy_pos L P ℓ p ω t s a).le))
    have h2 : ∑ t ∈ range K, ∑ a, π t s a * (2 * (H : ℝ) ^ 4 + (p.nu + 1) * H * Xfun L P ℓ p ω t s a) =
        2 * (H : ℝ) ^ 4 * K + (p.nu + 1) * H * ∑ a, ∑ t ∈ range K, π t s a * Xfun L P ℓ p ω t s a := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · have : ∀ t, ∑ a, π t s a * (2 * (H : ℝ) ^ 4) = 2 * (H : ℝ) ^ 4 := fun t => by
          rw [← Finset.sum_mul, (alg1Policy_isPolicy L P ℓ p ω t s).2, one_mul]
        simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      · rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => ?_); ring
    have h3 : ∑ a, ∑ t ∈ range K, π t s a * Xfun L P ℓ p ω t s a ≤
        H * ∑ a, ∑ k ∈ range K, π k s a * (alg1WHat L P ℓ p ω k s a : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun a _ => hXsum a)
    have h4 : ∑ k ∈ range K, ∑ a, π k s a * ((p.nu + 1) * (alg1WHat L P ℓ p ω k s a : ℝ)) =
        (p.nu + 1) * ∑ a, ∑ k ∈ range K, π k s a * (alg1WHat L P ℓ p ω k s a : ℝ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_); ring
    rw [h4]
    have hν := hp.nu_nonneg
    have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    have : 0 ≤ (p.nu + 1) * H := by positivity
    calc p.eta * ∑ t ∈ range K, ∑ a, π t s a * gfun L P ℓ p ω t s a ^ 2
        ≤ p.eta * (2 * (H : ℝ) ^ 4 * K + (p.nu + 1) * H *
            (H * ∑ a, ∑ k ∈ range K, π k s a * (alg1WHat L P ℓ p ω k s a : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hη.le
          have := mul_le_mul_of_nonneg_left h3 this
          linarith [h1, h2]
      _ = _ := by ring
  have hdelay : ∑ k ∈ range K, ∑ a, (runState L P ℓ p ω K).piece k s a *
      ∑ t ∈ Aset L P ℓ p ω k s a, (π k s a - π t s a) ≤
      p.eta * (H : ℝ) ^ 2 * ∑ k ∈ range K, ∑ a, π k s a *
        (((p.nu + 1) + 2 * H) / 4 * (alg1WHat L P ℓ p ω k s a : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    have hpb := piece_bd L P ℓ p ω hp hℓ k (Finset.mem_range.mp hk) s a
    have hpk := alg1Policy_pos L P ℓ p ω k s a
    have hwn : (0 : ℝ) ≤ alg1WHat L P ℓ p ω k s a := Nat.cast_nonneg _
    have hS : ∑ t ∈ Aset L P ℓ p ω k s a, (π k s a - π t s a) ≤
        (alg1WHat L P ℓ p ω k s a : ℝ) * ((alg1WHat L P ℓ p ω k s a : ℝ) * R * π k s a) := by
      calc ∑ t ∈ Aset L P ℓ p ω k s a, (π k s a - π t s a)
          ≤ ∑ t ∈ Aset L P ℓ p ω k s a, ((alg1WHat L P ℓ p ω k s a : ℝ) * R * π k s a) :=
            Finset.sum_le_sum (fun t ht => hdown k hk a t ht)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul,
              card_Aset L P ℓ p ω hp k (Finset.mem_range.mp hk)]
    have hS0 : 0 ≤ (alg1WHat L P ℓ p ω k s a : ℝ) * ((alg1WHat L P ℓ p ω k s a : ℝ) * R * π k s a) := by
      positivity
    calc (runState L P ℓ p ω K).piece k s a * ∑ t ∈ Aset L P ℓ p ω k s a, (π k s a - π t s a)
        ≤ (runState L P ℓ p ω K).piece k s a *
            ((alg1WHat L P ℓ p ω k s a : ℝ) * ((alg1WHat L P ℓ p ω k s a : ℝ) * R * π k s a)) :=
          mul_le_mul_of_nonneg_left hS hpb.1
      _ ≤ (H / 2) * ((alg1WHat L P ℓ p ω k s a : ℝ) * ((alg1WHat L P ℓ p ω k s a : ℝ) * R * π k s a)) :=
          mul_le_mul_of_nonneg_right hpb.2 hS0
      _ = _ := by rw [hR]; ring
  have hsplit : ∑ k ∈ range K, ∑ a, π k s a *
      ((p.nu + 1) * (alg1WHat L P ℓ p ω k s a : ℝ) +
        ((p.nu + 1) + 2 * H) / 4 * (alg1WHat L P ℓ p ω k s a : ℝ) ^ 2) =
      ∑ k ∈ range K, ∑ a, π k s a * ((p.nu + 1) * (alg1WHat L P ℓ p ω k s a : ℝ)) +
      ∑ k ∈ range K, ∑ a, π k s a * (((p.nu + 1) + 2 * H) / 4 * (alg1WHat L P ℓ p ω k s a : ℝ) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_); ring
  rw [hsplit]
  linarith [hEG', hmom, hdelay]
theorem pathwise (hP : IsTransition L P) (hp : PH p H)
    (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) :
    regTerm L P ℓ p ω πstar ≤
      (H : ℝ) * Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K +
      p.eta * ∑ k ∈ range K, ∑ s, ∑ a, occS L P πstar s * alg1Policy L P ℓ p ω k s a *
        (H : ℝ) ^ 2 * ((p.nu + 1) * (alg1WHat L P ℓ p ω k s a : ℝ) +
          ((p.nu + 1) + 2 * H) / 4 * (alg1WHat L P ℓ p ω k s a : ℝ) ^ 2) := by
  have hreg : regTerm L P ℓ p ω πstar = ∑ s, occS L P πstar s *
      ∑ k ∈ range K, ∑ a, (alg1Policy L P ℓ p ω k s a - πstar s a) *
        (alg1QHat L P ℓ p ω k s a - alg1BonusQ L P ℓ p ω k s a) := by
    unfold regTerm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_); ring
  rw [hreg]
  have hocc := occS_nonneg L P hP πstar hπ
  have hsum := occS_sum_le L P hP πstar hπ
  have hlog : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hη := hp.eta_pos
  set W := fun k s a => (p.nu + 1) * (alg1WHat L P ℓ p ω k s a : ℝ) +
          ((p.nu + 1) + 2 * H) / 4 * (alg1WHat L P ℓ p ω k s a : ℝ) ^ 2 with hW
  have hb : ∀ s, occS L P πstar s * ∑ k ∈ range K, ∑ a, (alg1Policy L P ℓ p ω k s a - πstar s a) *
        (alg1QHat L P ℓ p ω k s a - alg1BonusQ L P ℓ p ω k s a) ≤
      occS L P πstar s * (Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 4 * K) +
      p.eta * ∑ k ∈ range K, ∑ a, occS L P πstar s * alg1Policy L P ℓ p ω k s a *
        (H : ℝ) ^ 2 * W k s a := by
    intro s
    have := state_bound L P ℓ p ω hp hℓ s (πstar s) (hπ s).1 (hπ s).2
    have e : p.eta * ∑ k ∈ range K, ∑ a, occS L P πstar s * alg1Policy L P ℓ p ω k s a *
        (H : ℝ) ^ 2 * W k s a = occS L P πstar s * (p.eta * (H : ℝ) ^ 2 *
          ∑ k ∈ range K, ∑ a, alg1Policy L P ℓ p ω k s a * W k s a) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ => ?_)); ring
    rw [e, ← mul_add]
    exact mul_le_mul_of_nonneg_left this (hocc s)
  refine (Finset.sum_le_sum (fun s _ => hb s)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have e2 : ∑ s, p.eta * ∑ k ∈ range K, ∑ a, occS L P πstar s * alg1Policy L P ℓ p ω k s a *
        (H : ℝ) ^ 2 * W k s a =
      p.eta * ∑ k ∈ range K, ∑ s, ∑ a, occS L P πstar s * alg1Policy L P ℓ p ω k s a *
        (H : ℝ) ^ 2 * W k s a := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [e2]
  have hpos : 0 ≤ Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 4 * K := by positivity
  have := mul_le_mul_of_nonneg_right hsum hpos
  have e3 : (H : ℝ) * (Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 4 * K) =
      (H : ℝ) * Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K := by ring
  linarith
end
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open Classical Finset IntroDelayAMDP
lemma sum_Ioc_shift (k : ℕ) (g : ℕ → ℝ) : ∀ w : ℕ,
    ∑ κ ∈ Ioc k (k + w), g (κ - k) = ∑ n ∈ range w, g (n + 1) := by
  intro w
  induction w with
  | zero => simp
  | succ w ih =>
    rw [show k + (w + 1) = (k + w) + 1 by ring, Finset.sum_Ioc_succ_top (by omega), ih,
      Finset.sum_range_succ]
    congr 2; omega
lemma sum_range_succ_id (w : ℕ) : ∑ n ∈ range w, ((n : ℝ) + 1) = (w : ℝ) * (w + 1) / 2 := by
  induction w with
  | zero => simp
  | succ w ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
  (ω : Tape St A K H)
noncomputable def prf (k : ℕ) (s : St) (a : A) : ℝ :=
  p.gamma + (1 - p.gamma) * occ L P (alg1Policy L P ℓ p ω k) s a / 2
noncomputable def coef (πstar : St → A → ℝ) (k : ℕ) (s : St) (a : A) (κ : ℕ) : ℝ :=
  occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 *
    ((p.nu + 1) + 2 * (((p.nu + 1) + 2 * H) / 4) * (((κ - k : ℕ) : ℝ) + 2 / prf L P ℓ p ω k s a))
lemma prf_pos (hP : IsTransition L P) (hγ0 : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (k : ℕ) (s : St) (a : A) :
    p.gamma ≤ prf L P ℓ p ω k s a := by
  unfold prf occ
  have h1 := occS_nonneg L P hP (alg1Policy L P ℓ p ω k) (alg1Policy_isPolicy L P ℓ p ω k) s
  have h2 := (alg1Policy_pos L P ℓ p ω k s a).le
  have : 0 ≤ (1 - p.gamma) * (occS L P (alg1Policy L P ℓ p ω k) s * alg1Policy L P ℓ p ω k s a) :=
    mul_nonneg (by linarith) (mul_nonneg h1 h2)
  linarith
lemma att_term (hp : PH p H) (hP : IsTransition L P) (hγ0 : 0 < p.gamma) (hγ1 : p.gamma ≤ 1)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (k : ℕ) (hk : k < K) (s : St) (a : A)
    (hE : P ∈ alg1Conf L P ℓ p ω k) :
    occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 *
        ((p.nu + 1) * (alg1WHat L P ℓ p ω k s a : ℝ) +
          ((p.nu + 1) + 2 * H) / 4 * (alg1WHat L P ℓ p ω k s a : ℝ) ^ 2) -
      (if (runState L P ℓ p ω K).started k s a then
        occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 *
          (2 * (p.nu + 1) / prf L P ℓ p ω k s a +
            8 * (((p.nu + 1) + 2 * H) / 4) / prf L P ℓ p ω k s a ^ 2) else 0) ≤
      ∑ κ ∈ range K, (if P ∈ alg1Conf L P ℓ p ω k ∧ (runState L P ℓ p ω κ).active k s a then
        coef L P ℓ p ω πstar k s a κ *
          (1 - (if alg1Ind L P ℓ p ω k κ s a then 1 else 0) / ((1 - 1 / 2) * prf L P ℓ p ω k s a))
        else 0) := by
  set w := alg1WHat L P ℓ p ω k s a with hw
  set pr := prf L P ℓ p ω k s a with hpr
  set D := ((p.nu + 1) + 2 * (H : ℝ)) / 4 with hD
  set q := occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 with hq
  have hq0 : 0 ≤ q := by
    rw [hq]
    have := occS_nonneg L P hP πstar hπ s
    have := (alg1Policy_pos L P ℓ p ω k s a).le
    positivity
  have hprpos : 0 < pr := lt_of_lt_of_le hγ0 (prf_pos L P ℓ p ω hP hγ0 hγ1 k s a)
  have hD0 : 0 ≤ D := by rw [hD]; have := hp.nu_nonneg; positivity
  have hν := hp.nu_nonneg
  have hRI := Infra.run_invariants L P ℓ p hp.M_pos hp.nu_nonneg ω
  rw [Finset.sum_congr rfl (fun κ _ => by rw [if_congr (and_iff_right hE) rfl rfl])]
  rw [← Finset.sum_filter]
  change _ ≤ ∑ κ ∈ Aset L P ℓ p ω k s a, _
  have hcard := card_Aset L P ℓ p ω hp k hk s a
  by_cases hst : (runState L P ℓ p ω K).started k s a
  · rw [if_pos hst]
    have hAset : Aset L P ℓ p ω k s a = Ioc k (k + w) := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        have := mem_Aset L P ℓ p ω hp ht
        simp only [Finset.mem_Ioc]; exact ⟨this.1, this.2.2.2⟩
      · rw [hcard, Nat.card_Ioc]; omega
    have hcoef : ∀ κ, coef L P ℓ p ω πstar k s a κ = q * ((p.nu + 1) + 2 * D * (((κ - k : ℕ) : ℝ) + 2 / pr)) := by
      intro κ; rfl
    have hsplit : ∑ κ ∈ Aset L P ℓ p ω k s a, coef L P ℓ p ω πstar k s a κ *
          (1 - (if alg1Ind L P ℓ p ω k κ s a then 1 else 0) / ((1 - 1 / 2) * pr)) =
        ∑ κ ∈ Aset L P ℓ p ω k s a, coef L P ℓ p ω πstar k s a κ -
          (∑ κ ∈ Aset L P ℓ p ω k s a, coef L P ℓ p ω πstar k s a κ *
            (if alg1Ind L P ℓ p ω k κ s a then 1 else 0)) * (2 / pr) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun κ _ => ?_)
      field_simp; ring
    rw [hsplit]
    have hmain : ∑ κ ∈ Aset L P ℓ p ω k s a, coef L P ℓ p ω πstar k s a κ =
        q * ((p.nu + 1) * w + 2 * D * ((w : ℝ) * (w + 1) / 2 + w * (2 / pr))) := by
      rw [hAset, Finset.sum_congr rfl (fun κ _ => hcoef κ), ← Finset.mul_sum]
      rw [sum_Ioc_shift k (fun n => (p.nu + 1) + 2 * D * ((n : ℝ) + 2 / pr)) w]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [sum_range_succ_id w]; ring
    have hind : ∑ κ ∈ Aset L P ℓ p ω k s a, coef L P ℓ p ω πstar k s a κ *
          (if alg1Ind L P ℓ p ω k κ s a then 1 else 0) ≤
        q * ((p.nu + 1) + 2 * D * ((w : ℝ) + 2 / pr)) := by
      have hb : ∀ κ ∈ Aset L P ℓ p ω k s a, coef L P ℓ p ω πstar k s a κ *
          (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) ≤
          q * ((p.nu + 1) + 2 * D * ((w : ℝ) + 2 / pr)) * (if alg1Ind L P ℓ p ω k κ s a then 1 else 0) := by
        intro κ hκ
        have hm := mem_Aset L P ℓ p ω hp hκ
        refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
        rw [hcoef]
        refine mul_le_mul_of_nonneg_left ?_ hq0
        have : ((κ - k : ℕ) : ℝ) ≤ w := by exact_mod_cast (by omega : κ - k ≤ w)
        nlinarith
      refine (Finset.sum_le_sum hb).trans ?_
      rw [← Finset.mul_sum]
      have hc0 : 0 ≤ q * ((p.nu + 1) + 2 * D * ((w : ℝ) + 2 / pr)) := by
        have : 0 ≤ 2 / pr := by positivity
        positivity
      have hsum1 : ∑ κ ∈ Aset L P ℓ p ω k s a, (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) ≤ 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h6 := hRI.2.2.2.2.2.1 k s a
        have : ((Aset L P ℓ p ω k s a).filter (fun κ => alg1Ind L P ℓ p ω k κ s a)).card ≤
            ((range K).filter (fun κ => alg1Ind L P ℓ p ω k κ s a)).card := by
          apply Finset.card_le_card
          intro t ht
          simp only [Finset.mem_filter, Aset] at ht ⊢
          exact ⟨ht.1.1, ht.2⟩
        exact_mod_cast this.trans h6
      calc q * ((p.nu + 1) + 2 * D * ((w : ℝ) + 2 / pr)) *
            ∑ κ ∈ Aset L P ℓ p ω k s a, (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0)
          ≤ q * ((p.nu + 1) + 2 * D * ((w : ℝ) + 2 / pr)) * 1 :=
            mul_le_mul_of_nonneg_left hsum1 hc0
        _ = _ := mul_one _
    rw [hmain]
    have h2pr : 0 ≤ 2 / pr := by positivity
    have := mul_le_mul_of_nonneg_right hind h2pr
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    have e : q * ((p.nu + 1) * w + 2 * D * ((w : ℝ) * (w + 1) / 2 + w * (2 / pr))) -
        q * ((p.nu + 1) + 2 * D * ((w : ℝ) + 2 / pr)) * (2 / pr) =
        q * ((p.nu + 1) * w + D * (w : ℝ) ^ 2) - q * (2 * (p.nu + 1) / pr + 8 * D / pr ^ 2) +
          q * D * w := by
      field_simp; ring
    have : 0 ≤ q * D * w := by positivity
    linarith
  · rw [if_neg hst]
    have hw0 : w = 0 := (hRI.2.2.2.1 k s a).2 hst
    have hA0 : Aset L P ℓ p ω k s a = ∅ := by
      rw [← Finset.card_eq_zero, hcard]; exact hw0
    rw [hA0, hw0]; simp
end
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open MeasureTheory IntroDelayAMDP
instance tape_prob (St A : Type) [Fintype St] [Fintype A] (K H : ℕ) :
    IsProbabilityMeasure (tapeMeasure St A K H) := by
  unfold tapeMeasure; infer_instance
theorem meas_factor {Ω D β : Type*} [MeasurableSpace Ω] [Countable D] [MeasurableSpace β]
    (d : Ω → D) (hd : ∀ x, MeasurableSet {ω | d ω = x}) (g : D → β) :
    Measurable (fun ω => g (d ω)) := by
  intro S _
  have : (fun ω => g (d ω)) ⁻¹' S = ⋃ x ∈ (g ⁻¹' S), {ω | d ω = x} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun x _ => hd x)
theorem qLow_le {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (cs : Set (St → A → St → ℝ)) (P : St → A → St → ℝ) (hcs : P ∈ cs)
    (π : St → A → ℝ) (s : St) (a : A) (θ : ℝ) (hθ : 0 < θ) (h : θ ≤ qLow L cs π s a) :
    qLow L cs π s a ≤ occ L P π s a := by
  unfold qLow at *
  by_cases hb : BddBelow (Set.range fun P' : cs => occ L (P' : St → A → St → ℝ) π s a)
  · exact ciInf_le hb ⟨P, hcs⟩
  · rw [Real.iInf_of_not_bddBelow hb] at h; linarith
section run
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
include hP in
theorem runState_meas (κ : ℕ) {β : Type*} [MeasurableSpace β] (g : AlgState St A → β) :
    Measurable[tapeFilt St A K H κ] (fun ω => g (runState L P ℓ p ω κ)) := by
  obtain ⟨D, hD, d, Φ, hd, hΦ⟩ := (Infra.tape_measurability (K := K) L P hP ℓ p).2.2.1 κ
  have : (fun ω => g (runState L P ℓ p ω κ)) = fun ω => (g ∘ Φ) (d ω) := by
    funext ω; simp [hΦ ω]
  rw [this]
  exact @meas_factor _ _ _ (tapeFilt St A K H κ) hD _ d hd _
include hP in
theorem runState_measSet (κ : ℕ) (Q : AlgState St A → Prop) :
    MeasurableSet[tapeFilt St A K H κ] {ω | Q (runState L P ℓ p ω κ)} := by
  classical
  have h := runState_meas (K := K) L P hP ℓ p κ (β := Prop) (fun σ => Q σ)
  have : {ω : Tape St A K H | Q (runState L P ℓ p ω κ)} =
      (fun ω : Tape St A K H => Q (runState L P ℓ p ω κ)) ⁻¹' {True} := by
    ext ω; simp
  rw [this]
  exact h (measurableSet_singleton _)
include hP ℓ p in
theorem filt_le (κ : ℕ) : tapeFilt St A K H κ ≤ (inferInstance : MeasurableSpace (Tape St A K H)) :=
  (Infra.tape_measurability (K := K) L P hP ℓ p).1 κ
include hP ℓ p in
theorem filt_mono {κ κ' : ℕ} (h : κ ≤ κ') : tapeFilt St A K H κ ≤ tapeFilt St A K H κ' :=
  (Infra.tape_measurability (K := K) L P hP ℓ p).2.1 κ κ' h
noncomputable def filt (hP : IsTransition L P) : Filtration ℕ (inferInstance : MeasurableSpace (Tape St A K H)) where
  seq := tapeFilt St A K H
  mono' := fun _ _ h => filt_mono L P hP ℓ p h
  le' := fun κ => filt_le L P hP ℓ p κ
end run
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open IntroDelayAMDP
structure ParamFacts (C : ℝ) (S A H K : ℕ) (δ : ℝ) : Prop where
  iota_ge : 1 ≤ (tabParams C 0 S A H K δ).iota
  nu_eq : (tabParams C 0 S A H K δ).nu = 10 * (tabParams C 0 S A H K δ).iota ^ 2
  nu_ge : 10 ≤ (tabParams C 0 S A H K δ).nu
  eta_pos : 0 < (tabParams C 0 S A H K δ).eta
  eta_le : (tabParams C 0 S A H K δ).eta ≤
    1 / (C ^ 3 * (H : ℝ) ^ 2 * ((tabParams C 0 S A H K δ).nu + H) * (tabParams C 0 S A H K δ).iota)
  gamma_eq : (tabParams C 0 S A H K δ).gamma = (tabParams C 0 S A H K δ).eta * (H : ℝ) ^ 2
  gamma_pos : 0 < (tabParams C 0 S A H K δ).gamma
  gamma_le : (tabParams C 0 S A H K δ).gamma ≤ 1
  theta_eq : (tabParams C 0 S A H K δ).theta = C ^ 2 * (tabParams C 0 S A H K δ).eta * (H : ℝ) ^ 2 *
    ((tabParams C 0 S A H K δ).nu + H) * (tabParams C 0 S A H K δ).iota
  theta_pos : 0 < (tabParams C 0 S A H K δ).theta
  M_ge : 1 ≤ (tabParams C 0 S A H K δ).M
  M_le : ((tabParams C 0 S A H K δ).M : ℝ) ≤ 4 * (tabParams C 0 S A H K δ).iota /
    (tabParams C 0 S A H K δ).theta + 1
  c1_eq : (tabParams C 0 S A H K δ).c1 = C * (tabParams C 0 S A H K δ).nu
  log_le : Real.log (32 / δ) ≤ (tabParams C 0 S A H K δ).iota
theorem log32_aux (C δ X : ℝ) (hC : 40 ≤ C) (hδ : 0 < δ) (hδ1 : δ < 1) (hX : C / δ ≤ X) :
    Real.log (32 / δ) ≤ 2 * Real.log X := by
  have hCδ : 32 / δ ≤ C / δ := by gcongr; linarith
  have hX1 : 1 ≤ X := by
    have : 1 ≤ C / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    linarith
  have hXX : X ≤ X ^ 2 := le_self_pow₀ hX1 (by norm_num)
  have h32 : Real.log (32 / δ) ≤ Real.log (X ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_pow] at h32
  push_cast at h32
  linarith
theorem paramFacts (C : ℝ) (hC : 40 ≤ C) (S A H K : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : ParamFacts C S A H K δ := by
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hC0 : 0 < C := by linarith
  set X : ℝ := C * S * A * H * K / δ with hX
  have hSAHK : (1 : ℝ) ≤ S * A * H * K := by
    have := mul_le_mul hS' hA' zero_le_one (by linarith)
    have := mul_le_mul this hH' zero_le_one (by positivity)
    have := mul_le_mul this hK' zero_le_one (by positivity)
    simpa using this
  have hXC : C ≤ X := by
    rw [hX, le_div_iff₀ hδ]
    calc C * δ ≤ C * 1 := by gcongr
      _ = C * 1 := rfl
      _ ≤ C * (S * A * H * K) := by gcongr
      _ = C * S * A * H * K := by ring
  have hlogC : 3 ≤ Real.log C := by
    have : Real.exp 3 ≤ C := by
      have : Real.exp 3 < 21 := by
        have := Real.exp_one_lt_d9
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        have h4 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ this (Real.exp_pos 1).le (by norm_num)
        norm_num at h4; linarith
      linarith
    rw [← Real.log_exp 3]
    exact Real.log_le_log (Real.exp_pos 3) this
  have hlogX : Real.log C ≤ Real.log X := Real.log_le_log hC0 hXC
  set ι := (tabParams C 0 S A H K δ).iota with hι
  have hιdef : ι = 2 * Real.log X := by rw [hι, hX]; rfl
  have hι1 : 1 ≤ ι := by rw [hιdef]; linarith
  have hι0 : 0 < ι := by linarith
  set ν := (tabParams C 0 S A H K δ).nu with hν
  have hνdef : ν = 10 * ι ^ 2 := rfl
  have hν10 : 10 ≤ ν := by rw [hνdef]; nlinarith
  set η := (tabParams C 0 S A H K δ).eta with hη
  have hηdef : η = min (1 / (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * (ι + ((0 : ℕ) : ℝ))))
      (Real.sqrt ((H * Real.log A + ι ^ 3) / ((H : ℝ) ^ 3 * (ν + H) * ι * S * A * K))) := rfl
  have hden : 0 < C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * ι := by positivity
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA'
  have hη0 : 0 < η := by
    rw [hηdef]
    apply lt_min
    · simp only [Nat.cast_zero, add_zero]; positivity
    · apply Real.sqrt_pos.2
      apply div_pos
      · have : 0 < ι ^ 3 := by positivity
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ H) hlogA]
      · positivity
  have hηle : η ≤ 1 / (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * ι) := by
    rw [hηdef]; simp only [Nat.cast_zero, add_zero]; exact min_le_left _ _
  have hγ : (tabParams C 0 S A H K δ).gamma = η * (H : ℝ) ^ 2 := rfl
  have hθ : (tabParams C 0 S A H K δ).theta = C ^ 2 * η * (H : ℝ) ^ 2 * (ν + H) * ι := rfl
  have hθ0 : 0 < (tabParams C 0 S A H K δ).theta := by rw [hθ]; positivity
  have hM : (tabParams C 0 S A H K δ).M = Nat.ceil (4 * ι / (tabParams C 0 S A H K δ).theta) := rfl
  refine ⟨hι1, hνdef, hν10, hη0, hηle, hγ, by rw [hγ]; positivity, ?_, hθ, hθ0, ?_, ?_, rfl, ?_⟩
  · 
    rw [hγ]
    have h1 : η * (H : ℝ) ^ 2 ≤ 1 / (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * ι) * (H : ℝ) ^ 2 := by
      gcongr
    refine le_trans h1 ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_one hden]
    have : (H : ℝ) ^ 2 * 1 ≤ C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * ι := by
      have h3 : 1 ≤ C ^ 3 * (ν + H) * ι := by
        have : 1 ≤ C ^ 3 := one_le_pow₀ (by linarith)
        have h4 : 1 ≤ (ν + H) * ι := by nlinarith
        nlinarith
      nlinarith [sq_nonneg (H : ℝ)]
    linarith
  · rw [hM]; exact Nat.one_le_iff_ne_zero.2 (by
      intro h0; rw [Nat.ceil_eq_zero] at h0
      have : 0 < 4 * ι / (tabParams C 0 S A H K δ).theta := by positivity
      linarith)
  · rw [hM]; exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  · show Real.log (32 / δ) ≤ ι
    rw [hιdef]
    have hCd : C / δ ≤ X := by
      rw [hX]
      apply div_le_div_of_nonneg_right _ hδ.le
      calc C = C * 1 * 1 * 1 * 1 := by ring
        _ ≤ C * S * A * H * K := by gcongr
    exact log32_aux C δ X hC hδ hδ1 hCd
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open IntroDelayAMDP
structure DF (C : ℝ) (S A H K : ℕ) (δ : ℝ) : Prop where
  ph : PH (tabParams C 0 S A H K δ) H
  gam_pos : 0 < (tabParams C 0 S A H K δ).gamma
  gam_le : (tabParams C 0 S A H K δ).gamma ≤ 1 / 2
  theta_le : (tabParams C 0 S A H K δ).theta ≤ 1
  iota_ge : 1 ≤ (tabParams C 0 S A H K δ).iota
  M_le : ((tabParams C 0 S A H K δ).M : ℝ) ≤ 4 * (tabParams C 0 S A H K δ).iota /
    (tabParams C 0 S A H K δ).theta + 1
  log_le : Real.log (32 / δ) ≤ (tabParams C 0 S A H K δ).iota
  lam_bd : (tabParams C 0 S A H K δ).eta * (tabParams C 0 S A H K δ).iota *
      (64 * (tabParams C 0 S A H K δ).iota * (1 + ((tabParams C 0 S A H K δ).nu + 1) * H) * (H : ℝ) ^ 2 *
        (((tabParams C 0 S A H K δ).nu + 1) + 2 * H)) / (tabParams C 0 S A H K δ).theta ^ 2 ≤
      1 / (tabParams C 0 S A H K δ).eta
  R_bd : (tabParams C 0 S A H K δ).eta * (H : ℝ) ^ 3 *
      (8 * ((tabParams C 0 S A H K δ).nu + 1) / (tabParams C 0 S A H K δ).theta +
        128 * ((((tabParams C 0 S A H K δ).nu + 1) + 2 * H) / 4) / (tabParams C 0 S A H K δ).theta ^ 2) *
      (tabParams C 0 S A H K δ).iota ≤ H + 1 / (tabParams C 0 S A H K δ).eta
  bon_bd : (Real.exp 1 - 1) * ((H : ℝ) ^ 2 * (8 * ((tabParams C 0 S A H K δ).nu + 1) +
      128 * ((((tabParams C 0 S A H K δ).nu + 1) + 2 * H) / 4))) ≤
      1 / 2 * ((tabParams C 0 S A H K δ).c1 * (H : ℝ) ^ 3)
theorem derived_abs (C ι ν η θ γ c1 H : ℝ) (M : ℕ) (hC : 1000 ≤ C) (hH' : 1 ≤ H) (hι : 1 ≤ ι)
    (hν : 10 ≤ ν) (hη : 0 < η) (hηle : η ≤ 1 / (C ^ 3 * H ^ 2 * (ν + H) * ι)) (hγ : γ = η * H ^ 2)
    (hθ : θ = C ^ 2 * η * H ^ 2 * (ν + H) * ι) (hM : (M : ℝ) ≤ 4 * ι / θ + 1) (hc1 : c1 = C * ν) :
    0 < θ ∧ 0 ≤ c1 * η * H ^ 3 ∧ c1 * η * H ^ 3 ≤ H * θ ∧ η * H ^ 2 ≤ 1 ∧
    Real.exp (M * (η * ((ν + 1) * H / 2 + H ^ 2))) ≤ 2 ∧ 0 < γ ∧ γ ≤ 1 / 2 ∧ θ ≤ 1 ∧
    η * ι * (64 * ι * (1 + (ν + 1) * H) * H ^ 2 * ((ν + 1) + 2 * H)) / θ ^ 2 ≤ 1 / η ∧
    η * H ^ 3 * (8 * (ν + 1) / θ + 128 * (((ν + 1) + 2 * H) / 4) / θ ^ 2) * ι ≤ H + 1 / η ∧
    (Real.exp 1 - 1) * (H ^ 2 * (8 * (ν + 1) + 128 * (((ν + 1) + 2 * H) / 4))) ≤ 1 / 2 * (c1 * H ^ 3) := by
  have hC0 : 0 < C := by linarith
  have hC1 : 1 ≤ C := by linarith
  have hpow : ∀ n : ℕ, n ≠ 0 → 1000 ≤ C ^ n := fun n hn => le_trans hC (le_self_pow₀ hC1 hn)
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hden : 0 < C ^ 3 * H ^ 2 * (ν + H) * ι := by positivity
  have hηle' : η * (C ^ 3 * H ^ 2 * (ν + H) * ι) ≤ 1 := by
    rw [le_div_iff₀ hden] at hηle; linarith
  have hθC : θ * C ≤ 1 := by
    rw [hθ]
    have : C ^ 2 * η * H ^ 2 * (ν + H) * ι * C = η * (C ^ 3 * H ^ 2 * (ν + H) * ι) := by ring
    linarith
  have hθ1 : θ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hC1 hθ0.le
    linarith
  have hνH : 1 ≤ ν + H := by linarith
  have hC3 : 1000 ≤ C ^ 3 := hpow 3 (by norm_num)
  have hγle : γ ≤ 1 / 2 := by
    rw [hγ]
    have hνι : 1 ≤ (ν + H) * ι := one_le_mul_of_one_le_of_one_le hνH hι
    have h2 : 2 ≤ C ^ 3 * (ν + H) * ι := by
      have := mul_le_mul hC3 hνι (by norm_num) (by positivity)
      rw [show C ^ 3 * (ν + H) * ι = C ^ 3 * ((ν + H) * ι) by ring]; linarith
    have : η * H ^ 2 * (C ^ 3 * (ν + H) * ι) ≤ 1 := by
      have e : η * H ^ 2 * (C ^ 3 * (ν + H) * ι) = η * (C ^ 3 * H ^ 2 * (ν + H) * ι) := by ring
      linarith
    have h0 : 0 ≤ η * H ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h2 h0
    linarith
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hid : ι * η * H * (ν + H) * (C ^ 2 * H) = θ := by rw [hθ]; ring
  refine ⟨hθ0, by rw [hc1]; positivity, ?_, by rw [← hγ]; linarith, ?_, hγ0, hγle, hθ1, ?_, ?_, ?_⟩
  · rw [hc1, hθ]
    have : ν ≤ C * (ν + H) * ι := by
      have h1 : ν + H ≤ (ν + H) * ι := le_mul_of_one_le_right (by linarith) hι
      have h2 : (ν + H) * ι ≤ C * ((ν + H) * ι) := le_mul_of_one_le_left (by positivity) hC1
      rw [show C * (ν + H) * ι = C * ((ν + H) * ι) by ring]; linarith
    have h3 : 0 ≤ C * η * H ^ 3 := by positivity
    have e1 : C * ν * η * H ^ 3 = (C * η * H ^ 3) * ν := by ring
    have e2 : H * (C ^ 2 * η * H ^ 2 * (ν + H) * ι) = (C * η * H ^ 3) * (C * (ν + H) * ι) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left this h3
  · set x := (M : ℝ) * (η * ((ν + 1) * H / 2 + H ^ 2)) with hx
    have hb1 : (ν + 1) * H / 2 + H ^ 2 ≤ H * (ν + H) := by
      have := mul_nonneg (by linarith : (0:ℝ) ≤ ν - 1) (by linarith : (0:ℝ) ≤ H)
      have e : H * (ν + H) - ((ν + 1) * H / 2 + H ^ 2) = (ν - 1) * H / 2 := by ring
      linarith
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ (4 * ι / θ + 1) * (η * (H * (ν + H))) := by
      rw [hx]
      apply mul_le_mul hM (mul_le_mul_of_nonneg_left hb1 hη.le) (by positivity) (by positivity)
    have e1 : 4 * ι / θ * (η * (H * (ν + H))) = 4 / (C ^ 2 * H) := by
      rw [← hid]; field_simp
    have hC2 : 1000 ≤ C ^ 2 := hpow 2 (by norm_num)
    have hC2H : 1000 ≤ C ^ 2 * H := le_trans hC2 (le_mul_of_one_le_right (by positivity) hH')
    have e2 : η * (H * (ν + H)) ≤ θ := by
      rw [← hid]
      have : 1 ≤ ι * (C ^ 2 * H) := one_le_mul_of_one_le_of_one_le hι (by linarith)
      have h0 : 0 ≤ η * (H * (ν + H)) := by positivity
      have := mul_le_mul_of_nonneg_left this h0
      rw [show ι * η * H * (ν + H) * (C ^ 2 * H) = η * (H * (ν + H)) * (ι * (C ^ 2 * H)) by ring]
      linarith
    have e3 : 4 / (C ^ 2 * H) ≤ 4 / 1000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hC2H
    have hxle : x ≤ 1 / 2 := by
      have hsp : (4 * ι / θ + 1) * (η * (H * (ν + H))) = 4 / (C ^ 2 * H) + η * (H * (ν + H)) := by
        rw [add_mul, e1, one_mul]
      have h1C : θ ≤ 1 / 1000 := by
        have : θ * 1000 ≤ θ * C := mul_le_mul_of_nonneg_left hC hθ0.le
        linarith
      linarith
    have hq := exp_le_quad x (by linarith)
    have hx2 : x * x ≤ 1 / 2 * (1 / 2) := mul_le_mul hxle hxle hx0 (by norm_num)
    have hx2' : x ^ 2 = x * x := sq x
    linarith
  · rw [div_le_div_iff₀ (by positivity) hη]
    rw [hθ]
    have h1 : 1 + (ν + 1) * H ≤ 2 * H * (ν + H) := by
      have a := mul_nonneg (by linarith : (0:ℝ) ≤ H) (by linarith : (0:ℝ) ≤ ν)
      have b := mul_nonneg (by linarith : (0:ℝ) ≤ 2 * H + 1) (by linarith : (0:ℝ) ≤ H - 1)
      have e : 2 * H * (ν + H) - (1 + (ν + 1) * H) = H * ν + (2 * H + 1) * (H - 1) := by ring
      linarith
    have h2 : (ν + 1) + 2 * H ≤ 3 * (ν + H) := by linarith
    have h12 : (1 + (ν + 1) * H) * ((ν + 1) + 2 * H) ≤ 6 * H * (ν + H) ^ 2 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity)
      have e : 2 * H * (ν + H) * (3 * (ν + H)) = 6 * H * (ν + H) ^ 2 := by ring
      linarith
    have hC4 : 384 ≤ C ^ 4 := le_trans (by norm_num) (hpow 4 (by norm_num))
    have hk : 0 ≤ η ^ 2 * ι ^ 2 * H ^ 2 := by positivity
    have : 64 * ((1 + (ν + 1) * H) * ((ν + 1) + 2 * H)) ≤ C ^ 4 * H ^ 2 * (ν + H) ^ 2 := by
      have hX : 0 ≤ H * (ν + H) ^ 2 := by positivity
      have h3 : 384 * (H * (ν + H) ^ 2) ≤ C ^ 4 * (H * (ν + H) ^ 2) := mul_le_mul_of_nonneg_right hC4 hX
      have hY : 0 ≤ C ^ 4 * H * (ν + H) ^ 2 := by positivity
      have h4 : C ^ 4 * H * (ν + H) ^ 2 * 1 ≤ C ^ 4 * H * (ν + H) ^ 2 * H := mul_le_mul_of_nonneg_left hH' hY
      have e : C ^ 4 * H ^ 2 * (ν + H) ^ 2 = C ^ 4 * H * (ν + H) ^ 2 * H := by ring
      have e' : C ^ 4 * (H * (ν + H) ^ 2) = C ^ 4 * H * (ν + H) ^ 2 := by ring
      rw [e]; linarith
    have e1 : η * ι * (64 * ι * (1 + (ν + 1) * H) * H ^ 2 * ((ν + 1) + 2 * H)) * η =
        (η ^ 2 * ι ^ 2 * H ^ 2) * (64 * ((1 + (ν + 1) * H) * ((ν + 1) + 2 * H))) := by ring
    have e2 : 1 * (C ^ 2 * η * H ^ 2 * (ν + H) * ι) ^ 2 =
        (η ^ 2 * ι ^ 2 * H ^ 2) * (C ^ 4 * H ^ 2 * (ν + H) ^ 2) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left this hk
  · have hA1 : η * H ^ 3 * (8 * (ν + 1) / θ) * ι ≤ H := by
      rw [show η * H ^ 3 * (8 * (ν + 1) / θ) * ι = η * H ^ 3 * (8 * (ν + 1)) * ι / θ by ring]
      rw [div_le_iff₀ hθ0, hθ]
      have : 8 * (ν + 1) ≤ C ^ 2 * (ν + H) := by
        have hC2 : 8 ≤ C ^ 2 := le_trans (by norm_num) (hpow 2 (by norm_num))
        have := mul_le_mul_of_nonneg_right hC2 (by linarith : (0:ℝ) ≤ ν + H)
        linarith
      have h0 : 0 ≤ η * H ^ 3 * ι := by positivity
      have e1 : η * H ^ 3 * (8 * (ν + 1)) * ι = (η * H ^ 3 * ι) * (8 * (ν + 1)) := by ring
      have e2 : H * (C ^ 2 * η * H ^ 2 * (ν + H) * ι) = (η * H ^ 3 * ι) * (C ^ 2 * (ν + H)) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left this h0
    have hA2 : η * H ^ 3 * (128 * (((ν + 1) + 2 * H) / 4) / θ ^ 2) * ι ≤ 1 / η := by
      rw [show η * H ^ 3 * (128 * (((ν + 1) + 2 * H) / 4) / θ ^ 2) * ι =
        η * H ^ 3 * (32 * ((ν + 1) + 2 * H)) * ι / θ ^ 2 by ring]
      rw [div_le_div_iff₀ (by positivity) hη, hθ]
      have h2 : (ν + 1) + 2 * H ≤ 3 * (ν + H) := by linarith
      have h3 : 96 * (ν + H) ≤ C ^ 4 * H * (ν + H) ^ 2 * ι := by
        have hC4 : 96 ≤ C ^ 4 := le_trans (by norm_num) (hpow 4 (by norm_num))
        have : 1 ≤ H * (ν + H) * ι :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH' hνH) hι
        have h0 : 0 ≤ ν + H := by linarith
        have := mul_le_mul hC4 this (by norm_num) (by positivity)
        have e1 : C ^ 4 * H * (ν + H) ^ 2 * ι = (ν + H) * (C ^ 4 * (H * (ν + H) * ι)) := by ring
        rw [e1]
        have := mul_le_mul_of_nonneg_left this h0
        linarith
      have h4 : 32 * ((ν + 1) + 2 * H) ≤ C ^ 4 * H * (ν + H) ^ 2 * ι := by linarith
      have hk : 0 ≤ η ^ 2 * H ^ 3 * ι := by positivity
      have e1 : η * H ^ 3 * (32 * ((ν + 1) + 2 * H)) * ι * η =
          (η ^ 2 * H ^ 3 * ι) * (32 * ((ν + 1) + 2 * H)) := by ring
      have e2 : 1 * (C ^ 2 * η * H ^ 2 * (ν + H) * ι) ^ 2 =
          (η ^ 2 * H ^ 3 * ι) * (C ^ 4 * H * (ν + H) ^ 2 * ι) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left h4 hk
    have : η * H ^ 3 * (8 * (ν + 1) / θ + 128 * (((ν + 1) + 2 * H) / 4) / θ ^ 2) * ι =
        η * H ^ 3 * (8 * (ν + 1) / θ) * ι +
          η * H ^ 3 * (128 * (((ν + 1) + 2 * H) / 4) / θ ^ 2) * ι := by ring
    rw [this]; linarith
  · rw [hc1]
    have he : Real.exp 1 - 1 ≤ 2 := by have := Real.exp_one_lt_d9; linarith
    have hin : 8 * (ν + 1) + 128 * (((ν + 1) + 2 * H) / 4) ≤ 250 * (ν * H) := by
      have a : ν ≤ ν * H := le_mul_of_one_le_right (by linarith) hH'
      have b : 10 * H ≤ ν * H := mul_le_mul_of_nonneg_right hν (by linarith)
      linarith
    have h0 : 0 ≤ 8 * (ν + 1) + 128 * (((ν + 1) + 2 * H) / 4) := by positivity
    have hH2 : (0 : ℝ) ≤ H ^ 2 := by positivity
    have h1 : (Real.exp 1 - 1) * (8 * (ν + 1) + 128 * (((ν + 1) + 2 * H) / 4)) ≤ 500 * (ν * H) := by
      have := mul_le_mul he hin h0 (by norm_num)
      linarith
    have h5 : 500 * (ν * H) ≤ 1 / 2 * C * (ν * H) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have := mul_le_mul_of_nonneg_left (h1.trans h5) hH2
    have e1 : (Real.exp 1 - 1) * (H ^ 2 * (8 * (ν + 1) + 128 * (((ν + 1) + 2 * H) / 4))) =
        H ^ 2 * ((Real.exp 1 - 1) * (8 * (ν + 1) + 128 * (((ν + 1) + 2 * H) / 4))) := by ring
    have e2 : 1 / 2 * (C * ν * H ^ 3) = H ^ 2 * (1 / 2 * C * (ν * H)) := by ring
    rw [e1, e2]; exact this
theorem derived (C : ℝ) (hC : 1000 ≤ C) (S A H K : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : DF C S A H K δ := by
  have pf := paramFacts C (by linarith) S A H K hS hA hH hK δ hδ hδ1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := derived_abs C _ _ _ _ _ _ (H : ℝ) _ hC
    (by exact_mod_cast hH) pf.iota_ge (by linarith [pf.nu_ge]) pf.eta_pos pf.eta_le pf.gamma_eq
    pf.theta_eq pf.M_le pf.c1_eq
  exact ⟨⟨pf.eta_pos, h1, by linarith [pf.nu_ge], pf.M_ge, h2, h3, h4, h5⟩, h6, h7, h8, pf.iota_ge,
    pf.M_le, pf.log_le, h9, h10, h11⟩
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open Classical Finset IntroDelayAMDP MeasureTheory
lemma cond_arith (H ι ν θ M pr qs pi n : ℝ) (hH : 1 ≤ H) (hι : 1 ≤ ι) (hν : 0 ≤ ν) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hM : M ≤ 4 * ι / θ + 1) (hn0 : 0 ≤ n) (hn : n ≤ M) (hpr : θ / 4 ≤ pr)
    (hq0 : 0 ≤ qs) (hq1 : qs ≤ 1) (hp0 : 0 ≤ pi) (hp1 : pi ≤ 1) :
    (1 + (ν + 1) * H) * (θ ^ 2 / (64 * ι * (1 + (ν + 1) * H) * H ^ 2 * ((ν + 1) + 2 * H))) *
      (qs * pi * H ^ 2 * ((ν + 1) + 2 * (((ν + 1) + 2 * H) / 4) * (n + 2 / pr))) ≤ 1 / 2 * pr := by
  set B := (ν + 1) + 2 * H with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  have hprpos : 0 < pr := by linarith [div_pos hθ0 (by norm_num : (0:ℝ) < 4)]
  have hr : 1 ≤ ι / θ := by rw [le_div_iff₀ hθ0]; linarith
  have h2pr : 2 / pr ≤ 8 / θ := by
    rw [div_le_div_iff₀ hprpos hθ0]; linarith
  have h8 : 8 / θ ≤ 8 * (ι / θ) := by
    rw [show 8 / θ = 8 * (1 / θ) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_right hι hθ0.le
  have h4 : 4 * ι / θ = 4 * (ι / θ) := by ring
  have hn' : n + 2 / pr ≤ 13 * (ι / θ) := by linarith
  have hbr0 : 0 ≤ (ν + 1) + 2 * (B / 4) * (n + 2 / pr) := by
    have : 0 ≤ 2 / pr := by positivity
    positivity
  have hbr : (ν + 1) + 2 * (B / 4) * (n + 2 / pr) ≤ B * (8 * (ι / θ)) := by
    have h1 : ν + 1 ≤ B := by rw [hB]; linarith
    have : 2 * (B / 4) * (n + 2 / pr) ≤ 2 * (B / 4) * (13 * (ι / θ)) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    nlinarith
  have hqp : qs * pi ≤ 1 := by nlinarith
  have hX : qs * pi * H ^ 2 * ((ν + 1) + 2 * (B / 4) * (n + 2 / pr)) ≤ H ^ 2 * (B * (8 * (ι / θ))) := by
    have hH2 : 0 ≤ H ^ 2 := by positivity
    calc qs * pi * H ^ 2 * ((ν + 1) + 2 * (B / 4) * (n + 2 / pr))
        ≤ 1 * H ^ 2 * ((ν + 1) + 2 * (B / 4) * (n + 2 / pr)) := by
          apply mul_le_mul_of_nonneg_right _ hbr0
          exact mul_le_mul_of_nonneg_right hqp hH2
      _ ≤ H ^ 2 * (B * (8 * (ι / θ))) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hbr hH2
  have hc : 0 ≤ (1 + (ν + 1) * H) * (θ ^ 2 / (64 * ι * (1 + (ν + 1) * H) * H ^ 2 * B)) := by positivity
  calc (1 + (ν + 1) * H) * (θ ^ 2 / (64 * ι * (1 + (ν + 1) * H) * H ^ 2 * B)) *
        (qs * pi * H ^ 2 * ((ν + 1) + 2 * (B / 4) * (n + 2 / pr)))
      ≤ (1 + (ν + 1) * H) * (θ ^ 2 / (64 * ι * (1 + (ν + 1) * H) * H ^ 2 * B)) *
        (H ^ 2 * (B * (8 * (ι / θ)))) := mul_le_mul_of_nonneg_left hX hc
    _ = θ / 8 := by
        have : 0 < 1 + (ν + 1) * H := by positivity
        field_simp; ring
    _ ≤ 1 / 2 * pr := by linarith
section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
noncomputable def gfn (πstar : St → A → ℝ) (k : ℕ) (s : St) (a : A) (ω : Tape St A K H) : ℝ :=
  if P ∈ alg1Conf L P ℓ p ω k ∧ p.theta ≤ alg1QLow L P ℓ p ω k s a then
    p.eta * (occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 *
      (2 * (p.nu + 1) / prf L P ℓ p ω k s a +
        8 * (((p.nu + 1) + 2 * H) / 4) / prf L P ℓ p ω k s a ^ 2))
  else 0
noncomputable def Fx (πstar : St → A → ℝ) (k : ℕ) (x : St × A) (ω : Tape St A K H) : ℝ :=
  gfn L P ℓ p πstar k x.1 x.2 ω * (if alg1Traj L P ℓ p ω k (L.layer x.1) = x then 1 else 0)
noncomputable def Zk (πstar : St → A → ℝ) (k : ℕ) (ω : Tape St A K H) : ℝ :=
  ∑ x : St × A, Fx L P ℓ p πstar k x ω
noncomputable def mk (πstar : St → A → ℝ) (k : ℕ) (ω : Tape St A K H) : ℝ :=
  p.eta * (H : ℝ) ^ 2 * (8 * (p.nu + 1) + 128 * (((p.nu + 1) + 2 * H) / 4)) *
    ∑ s, occS L P πstar s * ∑ a, alg1Policy L P ℓ p ω k s a *
      (if p.theta ≤ alg1QLow L P ℓ p ω k s a then 1 / alg1QLow L P ℓ p ω k s a else 0)
noncomputable def S1 (πstar : St → A → ℝ) (ω : Tape St A K H) : ℝ :=
  ∑ κ ∈ range K, ∑ k ∈ range K, ∑ s, ∑ a,
    (if P ∈ alg1Conf L P ℓ p ω k ∧ (runState L P ℓ p ω κ).active k s a then
      coef L P ℓ p ω πstar k s a κ *
        (1 - (if alg1Ind L P ℓ p ω k κ s a then 1 else 0) / ((1 - 1 / 2) * prf L P ℓ p ω k s a))
      else 0)
variable (hP : IsTransition L P)
include hP
lemma occ_bounds (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) (a : A) :
    0 ≤ occ L P π s a ∧ occ L P π s a ≤ 1 := by
  unfold occ
  have h1 := occS_nonneg L P hP π hπ s
  have h2 := occS_le_one L P hP π hπ s
  have h3 := (hπ s).1 a
  have h4 : π s a ≤ 1 := by
    rw [← (hπ s).2]; exact Finset.single_le_sum (fun b _ => (hπ s).1 b) (Finset.mem_univ a)
  exact ⟨mul_nonneg h1 h3, by nlinarith⟩
lemma prf_ge (hγ0 : 0 ≤ p.gamma) (hγ : p.gamma ≤ 1 / 2) (hθ : 0 < p.theta) (ω : Tape St A K H)
    (k : ℕ) (s : St) (a : A) (hc : P ∈ alg1Conf L P ℓ p ω k)
    (hq : p.theta ≤ alg1QLow L P ℓ p ω k s a) :
    alg1QLow L P ℓ p ω k s a ≤ occ L P (alg1Policy L P ℓ p ω k) s a ∧
    occ L P (alg1Policy L P ℓ p ω k) s a / 4 ≤ prf L P ℓ p ω k s a := by
  have h1 : alg1QLow L P ℓ p ω k s a ≤ occ L P (alg1Policy L P ℓ p ω k) s a :=
    qLow_le L _ P hc _ s a p.theta hθ hq
  refine ⟨h1, ?_⟩
  have h0 := (occ_bounds L P hP _ (alg1Policy_isPolicy L P ℓ p ω k) s a).1
  unfold prf
  nlinarith
lemma gfn_nonneg (hγ0 : 0 < p.gamma) (hγ : p.gamma ≤ 1 / 2) (hη : 0 < p.eta) (hν : 0 ≤ p.nu)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (k : ℕ) (s : St) (a : A) (ω : Tape St A K H) :
    0 ≤ gfn L P ℓ p πstar k s a ω := by
  unfold gfn
  split_ifs
  · have := prf_pos L P ℓ p ω hP hγ0 (by linarith) k s a
    have hpr : 0 < prf L P ℓ p ω k s a := by linarith
    have := occS_nonneg L P hP πstar hπ s
    have := (alg1Policy_pos L P ℓ p ω k s a).le
    positivity
  · exact le_refl _
lemma gfn_le_gam (hγ0 : 0 < p.gamma) (hγ : p.gamma ≤ 1 / 2) (hη : 0 < p.eta) (hν : 0 ≤ p.nu)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (k : ℕ) (s : St) (a : A) (ω : Tape St A K H) :
    gfn L P ℓ p πstar k s a ω ≤ p.eta * ((H : ℝ) ^ 2 * (2 * (p.nu + 1) / p.gamma +
        8 * (((p.nu + 1) + 2 * H) / 4) / p.gamma ^ 2)) := by
  have hB : 0 ≤ p.eta * ((H : ℝ) ^ 2 * (2 * (p.nu + 1) / p.gamma +
        8 * (((p.nu + 1) + 2 * H) / 4) / p.gamma ^ 2)) := by positivity
  unfold gfn
  split_ifs
  · have hpr := prf_pos L P ℓ p ω hP hγ0 (by linarith) k s a
    have hqs := occS_le_one L P hP πstar hπ s
    have hqs0 := occS_nonneg L P hP πstar hπ s
    have hpi := (alg1Policy_pos L P ℓ p ω k s a).le
    have hpi1 := sm_le_one p.eta ((runState L P ℓ p ω k).cumG s) a
    have hpi1' : alg1Policy L P ℓ p ω k s a ≤ 1 := hpi1
    apply mul_le_mul_of_nonneg_left _ hη.le
    have hy : 2 * (p.nu + 1) / prf L P ℓ p ω k s a + 8 * (((p.nu + 1) + 2 * H) / 4) / prf L P ℓ p ω k s a ^ 2 ≤
        2 * (p.nu + 1) / p.gamma + 8 * (((p.nu + 1) + 2 * H) / 4) / p.gamma ^ 2 := by
      gcongr
    have hy0 : 0 ≤ 2 * (p.nu + 1) / prf L P ℓ p ω k s a + 8 * (((p.nu + 1) + 2 * H) / 4) / prf L P ℓ p ω k s a ^ 2 := by
      have : 0 < prf L P ℓ p ω k s a := by linarith
      positivity
    have hq1 : occS L P πstar s * alg1Policy L P ℓ p ω k s a ≤ 1 := by nlinarith
    have hq0 : 0 ≤ occS L P πstar s * alg1Policy L P ℓ p ω k s a := mul_nonneg hqs0 hpi
    have hH2 : (0 : ℝ) ≤ (H : ℝ) ^ 2 := by positivity
    calc occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 *
          (2 * (p.nu + 1) / prf L P ℓ p ω k s a + 8 * (((p.nu + 1) + 2 * H) / 4) / prf L P ℓ p ω k s a ^ 2)
        ≤ 1 * (H : ℝ) ^ 2 * (2 * (p.nu + 1) / p.gamma + 8 * (((p.nu + 1) + 2 * H) / 4) / p.gamma ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hq1 hH2) hy hy0 (by positivity)
      _ = _ := by ring
  · exact hB
lemma Zk_le (hγ0 : 0 < p.gamma) (hγ : p.gamma ≤ 1 / 2) (hη : 0 < p.eta) (hν : 0 ≤ p.nu)
    (hθ : 0 < p.theta) (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (k : ℕ) (ω : Tape St A K H) :
    0 ≤ Zk L P ℓ p πstar k ω ∧ Zk L P ℓ p πstar k ω ≤
      p.eta * (H : ℝ) ^ 3 * (8 * (p.nu + 1) / p.theta + 128 * (((p.nu + 1) + 2 * H) / 4) / p.theta ^ 2) := by
  set c0 := 8 * (p.nu + 1) / p.theta + 128 * (((p.nu + 1) + 2 * H) / 4) / p.theta ^ 2 with hc0
  have hc00 : 0 ≤ c0 := by positivity
  have hind : ∀ (x : St × A), (0 : ℝ) ≤ (if alg1Traj L P ℓ p ω k (L.layer x.1) = x then 1 else 0) ∧
      (if alg1Traj L P ℓ p ω k (L.layer x.1) = x then (1 : ℝ) else 0) ≤ 1 := by
    intro x; split_ifs <;> norm_num
  have hF : ∀ x : St × A, 0 ≤ Fx L P ℓ p πstar k x ω ∧
      Fx L P ℓ p πstar k x ω ≤ p.eta * (occS L P πstar x.1 * alg1Policy L P ℓ p ω k x.1 x.2 * (H : ℝ) ^ 2 * c0) := by
    rintro ⟨s, a⟩
    have hg0 := gfn_nonneg L P ℓ p hP hγ0 hγ hη hν πstar hπ k s a ω
    have hgle : gfn L P ℓ p πstar k s a ω ≤
        p.eta * (occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 * c0) := by
      unfold gfn
      split_ifs with hcnd
      · obtain ⟨h1, h2⟩ := prf_ge L P ℓ p hP hγ0.le hγ hθ ω k s a hcnd.1 hcnd.2
        have hpr : p.theta / 4 ≤ prf L P ℓ p ω k s a := by linarith [hcnd.2]
        have hprpos : 0 < prf L P ℓ p ω k s a := by linarith [div_pos hθ (by norm_num : (0:ℝ) < 4)]
        apply mul_le_mul_of_nonneg_left _ hη.le
        have hq0 : 0 ≤ occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 := by
          have := occS_nonneg L P hP πstar hπ s
          have := (alg1Policy_pos L P ℓ p ω k s a).le
          positivity
        apply mul_le_mul_of_nonneg_left _ hq0
        rw [hc0]
        have e1 : 2 * (p.nu + 1) / prf L P ℓ p ω k s a ≤ 8 * (p.nu + 1) / p.theta := by
          rw [div_le_div_iff₀ hprpos hθ]; nlinarith
        have e2 : 8 * (((p.nu + 1) + 2 * H) / 4) / prf L P ℓ p ω k s a ^ 2 ≤
            128 * (((p.nu + 1) + 2 * H) / 4) / p.theta ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : p.theta ^ 2 ≤ 16 * prf L P ℓ p ω k s a ^ 2 := by nlinarith
          have hD : 0 ≤ ((p.nu + 1) + 2 * (H : ℝ)) / 4 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this hD]
        linarith
      · have := occS_nonneg L P hP πstar hπ s
        have := (alg1Policy_pos L P ℓ p ω k s a).le
        positivity
    obtain ⟨hi0, hi1⟩ := hind (s, a)
    refine ⟨mul_nonneg hg0 hi0, ?_⟩
    unfold Fx
    calc gfn L P ℓ p πstar k s a ω * (if alg1Traj L P ℓ p ω k (L.layer s) = (s, a) then 1 else 0)
        ≤ gfn L P ℓ p πstar k s a ω * 1 := mul_le_mul_of_nonneg_left hi1 hg0
      _ ≤ _ := by rw [mul_one]; exact hgle
  unfold Zk
  refine ⟨Finset.sum_nonneg (fun x _ => (hF x).1), ?_⟩
  refine (Finset.sum_le_sum (fun x _ => (hF x).2)).trans ?_
  rw [Fintype.sum_prod_type]
  have e : ∑ s, ∑ a, p.eta * (occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 * c0) =
      p.eta * (H : ℝ) ^ 2 * c0 * ∑ s, occS L P πstar s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hs := (alg1Policy_isPolicy L P ℓ p ω k s).2
    have : ∑ a, p.eta * (occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 * c0) =
        p.eta * (H : ℝ) ^ 2 * c0 * occS L P πstar s * ∑ a, alg1Policy L P ℓ p ω k s a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
    rw [this, hs]; ring
  rw [e]
  have := occS_sum_le L P hP πstar hπ
  have h0 : 0 ≤ p.eta * (H : ℝ) ^ 2 * c0 := by positivity
  calc p.eta * (H : ℝ) ^ 2 * c0 * ∑ s, occS L P πstar s ≤ p.eta * (H : ℝ) ^ 2 * c0 * H :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring
lemma gfn_occ_le (hγ0 : 0 < p.gamma) (hγ : p.gamma ≤ 1 / 2) (hη : 0 < p.eta) (hν : 0 ≤ p.nu)
    (hθ : 0 < p.theta) (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (k : ℕ) (s : St) (a : A)
    (ω : Tape St A K H) :
    gfn L P ℓ p πstar k s a ω * occ L P (alg1Policy L P ℓ p ω k) s a ≤
      p.eta * (H : ℝ) ^ 2 * (8 * (p.nu + 1) + 128 * (((p.nu + 1) + 2 * H) / 4)) *
        (occS L P πstar s * (alg1Policy L P ℓ p ω k s a *
          (if p.theta ≤ alg1QLow L P ℓ p ω k s a then 1 / alg1QLow L P ℓ p ω k s a else 0))) := by
  have hqs0 := occS_nonneg L P hP πstar hπ s
  have hpi := (alg1Policy_pos L P ℓ p ω k s a).le
  unfold gfn
  split_ifs with hc hq hq2
  · obtain ⟨h1, h2⟩ := prf_ge L P ℓ p hP hγ0.le hγ hθ ω k s a hc.1 hc.2
    set o := occ L P (alg1Policy L P ℓ p ω k) s a
    set ql := alg1QLow L P ℓ p ω k s a
    set pr := prf L P ℓ p ω k s a
    set D := ((p.nu + 1) + 2 * (H : ℝ)) / 4 with hD
    have hql : p.theta ≤ ql := hc.2
    have hql0 : 0 < ql := lt_of_lt_of_le hθ hql
    have ho1 : o ≤ 1 := (occ_bounds L P hP _ (alg1Policy_isPolicy L P ℓ p ω k) s a).2
    have ho0 : 0 < o := lt_of_lt_of_le hql0 h1
    have hpr0 : 0 < pr := by linarith [div_pos ho0 (by norm_num : (0:ℝ) < 4)]
    have hD0 : 0 ≤ D := by rw [hD]; positivity
    have hql1 : ql ≤ 1 := le_trans h1 ho1
    have key : o * (2 * (p.nu + 1) / pr + 8 * D / pr ^ 2) ≤ (8 * (p.nu + 1) + 128 * D) * (1 / ql) := by
      have a1 : o * (2 * (p.nu + 1) / pr) ≤ 8 * (p.nu + 1) * (1 / ql) := by
        have : o * (2 * (p.nu + 1) / pr) ≤ 8 * (p.nu + 1) := by
          rw [mul_div_assoc', div_le_iff₀ hpr0]; nlinarith
        have h1q : 1 ≤ 1 / ql := by rw [le_div_iff₀ hql0]; linarith
        nlinarith
      have a2 : o * (8 * D / pr ^ 2) ≤ 128 * D * (1 / ql) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        rw [show 128 * D * (1 / ql) * pr ^ 2 = 128 * D * pr ^ 2 / ql by ring, le_div_iff₀ hql0]
        have : o * ql ≤ 16 * pr ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hD0]
      linarith
    have hfac : 0 ≤ p.eta * (occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2) := by positivity
    calc p.eta * (occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 *
          (2 * (p.nu + 1) / pr + 8 * D / pr ^ 2)) * o
        = p.eta * (occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2) *
          (o * (2 * (p.nu + 1) / pr + 8 * D / pr ^ 2)) := by ring
      _ ≤ p.eta * (occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2) *
          ((8 * (p.nu + 1) + 128 * D) * (1 / ql)) := mul_le_mul_of_nonneg_left key hfac
      _ = _ := by ring
  · exact absurd hc.2 hq
  · rw [zero_mul]
    have h0 : 0 < alg1QLow L P ℓ p ω k s a := lt_of_lt_of_le hθ hq2
    have : 0 ≤ (8 * (p.nu + 1) + 128 * (((p.nu + 1) + 2 * (H : ℝ)) / 4)) := by positivity
    positivity
  · rw [zero_mul, mul_zero, mul_zero, mul_zero]
end
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open Classical Finset IntroDelayAMDP MeasureTheory
lemma sum_Icc_one (K : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Icc 1 K, f j = ∑ k ∈ range K, f (k + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
noncomputable def gfnS (πstar : St → A → ℝ) (s : St) (a : A) (σ : AlgState St A) : ℝ :=
  if P ∈ confSet L p.beta σ.obs ∧
      p.theta ≤ qLow L (confSet L p.beta σ.obs) (expPolicy p.eta σ.cumG) s a then
    p.eta * (occS L P πstar s * expPolicy p.eta σ.cumG s a * (H : ℝ) ^ 2 *
      (2 * (p.nu + 1) / (p.gamma + (1 - p.gamma) * occ L P (expPolicy p.eta σ.cumG) s a / 2) +
        8 * (((p.nu + 1) + 2 * H) / 4) /
          (p.gamma + (1 - p.gamma) * occ L P (expPolicy p.eta σ.cumG) s a / 2) ^ 2))
  else 0
noncomputable def mkS (πstar : St → A → ℝ) (σ : AlgState St A) : ℝ :=
  p.eta * (H : ℝ) ^ 2 * (8 * (p.nu + 1) + 128 * (((p.nu + 1) + 2 * H) / 4)) *
    ∑ s, occS L P πstar s * ∑ a, expPolicy p.eta σ.cumG s a *
      (if p.theta ≤ qLow L (confSet L p.beta σ.obs) (expPolicy p.eta σ.cumG) s a then
        1 / qLow L (confSet L p.beta σ.obs) (expPolicy p.eta σ.cumG) s a else 0)
noncomputable def coefS (πstar : St → A → ℝ) (k : ℕ) (s : St) (a : A) (κ : ℕ) (σ : AlgState St A) : ℝ :=
  occS L P πstar s * expPolicy p.eta σ.cumG s a * (H : ℝ) ^ 2 *
    ((p.nu + 1) + 2 * (((p.nu + 1) + 2 * H) / 4) * (((κ - k : ℕ) : ℝ) +
      2 / (p.gamma + (1 - p.gamma) * occ L P (expPolicy p.eta σ.cumG) s a / 2)))
variable (hP : IsTransition L P)
include hP
lemma gfn_meas (πstar : St → A → ℝ) (k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H k] (gfn L P ℓ p πstar k s a) :=
  runState_meas (K := K) L P hP ℓ p k (gfnS L P p πstar s a)
lemma mk_meas (πstar : St → A → ℝ) (k : ℕ) :
    Measurable[tapeFilt St A K H k] (mk L P ℓ p πstar k) :=
  runState_meas (K := K) L P hP ℓ p k (mkS L P p πstar)
lemma coef_meas (πstar : St → A → ℝ) (k : ℕ) (s : St) (a : A) (κ : ℕ) (hk : k < κ) :
    Measurable[tapeFilt St A K H κ] (fun ω => coef L P ℓ p ω πstar k s a κ) :=
  (runState_meas (K := K) L P hP ℓ p k (coefS L P p πstar k s a κ)).mono
    (filt_mono L P hP ℓ p hk.le) le_rfl
lemma conf_measSet (k : ℕ) :
    MeasurableSet[tapeFilt St A K H (k + 1)] {ω : Tape St A K H | P ∈ alg1Conf L P ℓ p ω k} :=
  (filt_mono L P hP ℓ p (Nat.le_succ k)) _
    (runState_measSet (K := K) L P hP ℓ p k (fun σ => P ∈ confSet L p.beta σ.obs))
lemma Fx_meas (πstar : St → A → ℝ) (k : ℕ) (x : St × A) :
    Measurable[tapeFilt St A K H (k + 1)] (Fx L P ℓ p πstar k x) := by
  unfold Fx
  refine Measurable.mul ((gfn_meas L P ℓ p hP πstar k x.1 x.2).mono
    (filt_mono L P hP ℓ p (Nat.le_succ k)) le_rfl) ?_
  exact Measurable.ite ((Infra.tape_measurability (K := K) L P hP ℓ p).2.2.2.1 k (L.layer x.1) x)
    measurable_const measurable_const
lemma Zk_meas (πstar : St → A → ℝ) (k : ℕ) :
    Measurable[tapeFilt St A K H (k + 1)] (Zk L P ℓ p πstar k) := by
  unfold Zk
  exact Finset.measurable_sum _ (fun x _ => Fx_meas L P ℓ p hP πstar k x)
lemma condExp_Zk (hγ0 : 0 < p.gamma) (hγ : p.gamma ≤ 1 / 2) (hη : 0 < p.eta) (hν : 0 ≤ p.nu)
    (hθ : 0 < p.theta) (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (k : ℕ) (hk : k < K) :
    (tapeMeasure St A K H)[Zk L P ℓ p πstar k | tapeFilt St A K H k] ≤ᵐ[tapeMeasure St A K H]
      mk L P ℓ p πstar k := by
  set μ := tapeMeasure St A K H
  set Bg := p.eta * ((H : ℝ) ^ 2 * (2 * (p.nu + 1) / p.gamma +
        8 * (((p.nu + 1) + 2 * H) / 4) / p.gamma ^ 2))
  have hint : ∀ x : St × A, Integrable (Fx L P ℓ p πstar k x) μ := by
    intro x
    refine Integrable.of_bound (((Fx_meas L P ℓ p hP πstar k x).mono
      (filt_le (K := K) L P hP ℓ p (k + 1)) le_rfl).aestronglyMeasurable) Bg
      (Filter.Eventually.of_forall (fun ω => ?_))
    have h0 := gfn_nonneg L P ℓ p hP hγ0 hγ hη hν πstar hπ k x.1 x.2 ω
    have h1 := gfn_le_gam L P ℓ p hP hγ0 hγ hη hν πstar hπ k x.1 x.2 ω
    unfold Fx
    rw [Real.norm_eq_abs, abs_le]
    split_ifs <;> constructor <;> nlinarith
  have hZ : Zk (K := K) L P ℓ p πstar k = ∑ x : St × A, Fx (K := K) L P ℓ p πstar k x := by
    funext ω; simp [Zk, Finset.sum_apply]
  have h1 := condExp_finsetSum (μ := μ) (s := Finset.univ) (fun x _ => hint x) (tapeFilt St A K H k)
  have h2 : ∀ x : St × A, μ[Fx L P ℓ p πstar k x | tapeFilt St A K H k] =ᵐ[μ]
      fun ω => gfn L P ℓ p πstar k x.1 x.2 ω * occ L P (alg1Policy L P ℓ p ω k) x.1 x.2 := by
    rintro ⟨s, a⟩
    have hf : ∀ t : Fin (L.layer s + 1) → St × A, Measurable[tapeFilt St A K H k]
        (fun ω => gfn L P ℓ p πstar k s a ω * (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0)) :=
      fun t => (gfn_meas L P ℓ p hP πstar k s a).mul measurable_const
    have hfb : ∃ B : ℝ, ∀ (ω : Tape St A K H) (t : Fin (L.layer s + 1) → St × A),
        |gfn L P ℓ p πstar k s a ω * (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0)| ≤ B := by
      refine ⟨Bg, fun ω t => ?_⟩
      have h0 := gfn_nonneg L P ℓ p hP hγ0 hγ hη hν πstar hπ k s a ω
      have h1 := gfn_le_gam L P ℓ p hP hγ0 hγ hη hν πstar hπ k s a ω
      rw [abs_le]
      split_ifs <;> constructor <;> nlinarith
    have hc := Infra.traj_condExp L P hP ℓ p k hk (L.layer s) (L.layer_lt s)
      (fun (ω : Tape St A K H) t => gfn L P ℓ p πstar k s a ω * (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0)) hf hfb
    have he : Fx (K := K) L P ℓ p πstar k (s, a) = fun ω =>
        gfn L P ℓ p πstar k s a ω *
          (if (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω k i) (Fin.last (L.layer s)) = (s, a)
            then 1 else 0) := by
      funext ω; simp [Fx]
    rw [he]
    refine hc.trans (Filter.Eventually.of_forall (fun ω => ?_))
    simp only
    have hsum := (Infra.trajProb_sums L P hP (alg1Policy L P ℓ p ω k)
      (alg1Policy_isPolicy L P ℓ p ω k)).2.1 (L.layer s) (L.layer_lt s) s a rfl
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs <;> ring
  have h2' := ae_all_iff.2 h2
  filter_upwards [h1, h2'] with ω h1ω h2ω
  rw [hZ, h1ω, Finset.sum_apply]
  simp only [h2ω]
  have : ∀ x : St × A, gfn L P ℓ p πstar k x.1 x.2 ω * occ L P (alg1Policy L P ℓ p ω k) x.1 x.2 ≤
      p.eta * (H : ℝ) ^ 2 * (8 * (p.nu + 1) + 128 * (((p.nu + 1) + 2 * H) / 4)) *
        (occS L P πstar x.1 * (alg1Policy L P ℓ p ω k x.1 x.2 *
          (if p.theta ≤ alg1QLow L P ℓ p ω k x.1 x.2 then 1 / alg1QLow L P ℓ p ω k x.1 x.2 else 0))) :=
    fun x => gfn_occ_le L P ℓ p hP hγ0 hγ hη hν hθ πstar hπ k x.1 x.2 ω
  refine (Finset.sum_le_sum (fun x _ => this x)).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  unfold mk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
end
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open Classical Finset IntroDelayAMDP MeasureTheory
section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
variable (hP : IsTransition L P)
include hP
lemma cond_holds (hph : PH p H) (hγ0 : 0 < p.gamma) (hγ : p.gamma ≤ 1 / 2) (hθ1 : p.theta ≤ 1)
    (hι : 1 ≤ p.iota) (hMle : (p.M : ℝ) ≤ 4 * p.iota / p.theta + 1) (hH : 1 ≤ H)
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (k : ℕ) (s : St) (a : A) (κ : ℕ)
    (ω : Tape St A K H) (hκ : κ < K)
    (hatt : P ∈ alg1Conf L P ℓ p ω k ∧ (runState L P ℓ p ω κ).active k s a) :
    (1 + (p.nu + 1) * H) * (p.theta ^ 2 / (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 *
      ((p.nu + 1) + 2 * H))) * coef L P ℓ p ω πstar k s a κ ≤ 1 / 2 * prf L P ℓ p ω k s a := by
  have hRI := Infra.run_invariants L P ℓ p hph.M_pos hph.nu_nonneg ω
  obtain ⟨h1, h2, -⟩ := hRI.1 κ k s a hatt.2
  have hst := ((hRI.2.2.1 κ k s a h1 hκ).mp hatt.2).1
  have hkK : k < K := lt_trans h1 hκ
  have hq := ((hRI.2.2.2.2.2.2.2.1 k s a hkK).mp hst).2.1
  obtain ⟨hq1, hq2⟩ := prf_ge L P ℓ p hP hγ0.le hγ hph.theta_pos ω k s a hatt.1 hq
  have hpr : p.theta / 4 ≤ prf L P ℓ p ω k s a := by linarith
  have hn : ((κ - k : ℕ) : ℝ) ≤ p.M := by exact_mod_cast (by omega : κ - k ≤ p.M)
  have hpi1 : alg1Policy L P ℓ p ω k s a ≤ 1 := sm_le_one _ _ _
  exact cond_arith (H : ℝ) p.iota p.nu p.theta p.M (prf L P ℓ p ω k s a) (occS L P πstar s)
    (alg1Policy L P ℓ p ω k s a) ((κ - k : ℕ) : ℝ) (by exact_mod_cast hH) hι hph.nu_nonneg
    hph.theta_pos hθ1 hMle (Nat.cast_nonneg _) hn hpr (occS_nonneg L P hP πstar hπ s)
    (occS_le_one L P hP πstar hπ s) (alg1Policy_pos L P ℓ p ω k s a).le hpi1
lemma S1_reorder (F : ℕ → ℕ → St → A → ℝ) :
    ∑ κ ∈ range K, ∑ k ∈ range K, ∑ s, ∑ a, F κ k s a =
      ∑ k ∈ range K, ∑ s, ∑ a, ∑ κ ∈ range K, F κ k s a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
lemma chain (hph : PH p H) (hγ0 : 0 < p.gamma) (hγ : p.gamma ≤ 1 / 2) (hH : 1 ≤ H)
    (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (δ : ℝ)
    (hlog : Real.log (32 / δ) ≤ p.iota) (hι : 1 ≤ p.iota)
    (hlam : p.eta * p.iota *
      (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H)) / p.theta ^ 2 ≤
      1 / p.eta)
    (hR : p.eta * (H : ℝ) ^ 3 *
      (8 * (p.nu + 1) / p.theta + 128 * (((p.nu + 1) + 2 * H) / 4) / p.theta ^ 2) * p.iota ≤
      H + 1 / p.eta)
    (hbon : (Real.exp 1 - 1) * ((H : ℝ) ^ 2 * (8 * (p.nu + 1) + 128 * (((p.nu + 1) + 2 * H) / 4))) ≤
      1 / 2 * (p.c1 * (H : ℝ) ^ 3))
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar) (ω : Tape St A K H)
    (hgood : ω ∈ goodEvent K L P ℓ p (K - 1))
    (hS1 : S1 L P ℓ p πstar ω ≤ Real.log (32 / δ) /
      (p.theta ^ 2 / (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H))))
    (hZ : ∑ k ∈ range K, Zk L P ℓ p πstar k ω ≤
      (Real.exp 1 - 1) * ∑ k ∈ range K, mk L P ℓ p πstar k ω +
        p.eta * (H : ℝ) ^ 3 *
          (8 * (p.nu + 1) / p.theta + 128 * (((p.nu + 1) + 2 * H) / 4) / p.theta ^ 2) *
          Real.log (32 / δ)) :
    regTerm L P ℓ p ω πstar ≤
      (H : ℝ) * Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K +
        1 / 2 * ∑ k ∈ range K, ∑ s, occS L P πstar s *
          bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
        2 * (1 / p.eta + H) := by
  have hη := hph.eta_pos
  have hθ := hph.theta_pos
  have hν := hph.nu_nonneg
  have hE : ∀ k < K, P ∈ alg1Conf L P ℓ p ω k := fun k hk => hgood k (by omega)
  have hRI := Infra.run_invariants L P ℓ p hph.M_pos hph.nu_nonneg ω
  have hpath := pathwise L P ℓ p ω hP hph hℓ πstar hπ
  set Y : ℕ → St → A → ℝ := fun k s a =>
    if (runState L P ℓ p ω K).started k s a then
      occS L P πstar s * alg1Policy L P ℓ p ω k s a * (H : ℝ) ^ 2 *
        (2 * (p.nu + 1) / prf L P ℓ p ω k s a + 8 * (((p.nu + 1) + 2 * H) / 4) / prf L P ℓ p ω k s a ^ 2) else 0 with hY
  have hQ : ∑ k ∈ range K, ∑ s, ∑ a, occS L P πstar s * alg1Policy L P ℓ p ω k s a *
        (H : ℝ) ^ 2 * ((p.nu + 1) * (alg1WHat L P ℓ p ω k s a : ℝ) +
          ((p.nu + 1) + 2 * H) / 4 * (alg1WHat L P ℓ p ω k s a : ℝ) ^ 2) ≤
      S1 L P ℓ p πstar ω + ∑ k ∈ range K, ∑ s, ∑ a, Y k s a := by
    unfold S1
    rw [S1_reorder L P hP]
    rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact att_term L P ℓ p ω hph hP hγ0 (by linarith) πstar hπ k (Finset.mem_range.mp hk) s a
      (hE k (Finset.mem_range.mp hk))
  have hYZ : p.eta * ∑ k ∈ range K, ∑ s, ∑ a, Y k s a ≤ ∑ k ∈ range K, Zk L P ℓ p πstar k ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hkK := Finset.mem_range.mp hk
    unfold Zk
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    have hF0 : 0 ≤ Fx L P ℓ p πstar k (s, a) ω := by
      unfold Fx
      have := gfn_nonneg L P ℓ p hP hγ0 hγ hη hν πstar hπ k s a ω
      split_ifs <;> simp [this]
    simp only [hY]
    split_ifs with hst
    · have h8 := (hRI.2.2.2.2.2.2.2.1 k s a hkK).mp hst
      unfold Fx gfn
      simp only
      rw [if_pos ⟨hE k hkK, h8.2.1⟩, if_pos h8.1, mul_one]
    · simpa using hF0
  have hm : (Real.exp 1 - 1) * ∑ k ∈ range K, mk L P ℓ p πstar k ω ≤
      1 / 2 * ∑ k ∈ range K, ∑ s, occS L P πstar s *
        bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    set T := ∑ s, occS L P πstar s * ∑ a, alg1Policy L P ℓ p ω k s a *
      (if p.theta ≤ alg1QLow L P ℓ p ω k s a then 1 / alg1QLow L P ℓ p ω k s a else 0) with hT
    have hT0 : 0 ≤ T := by
      refine Finset.sum_nonneg (fun s _ => mul_nonneg (occS_nonneg L P hP πstar hπ s) ?_)
      refine Finset.sum_nonneg (fun a _ => mul_nonneg (alg1Policy_pos L P ℓ p ω k s a).le ?_)
      split_ifs with h
      · have : 0 < alg1QLow L P ℓ p ω k s a := lt_of_lt_of_le hθ h
        positivity
      · exact le_refl _
    have e1 : mk L P ℓ p πstar k ω =
        p.eta * ((H : ℝ) ^ 2 * (8 * (p.nu + 1) + 128 * (((p.nu + 1) + 2 * H) / 4))) * T := by
      unfold mk; rw [hT]; ring
    have e2 : ∑ s, occS L P πstar s *
        bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s =
        p.eta * (p.c1 * (H : ℝ) ^ 3) * T := by
      unfold bonus1; rw [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_); ring
    rw [e1, e2]
    have hk0 : 0 ≤ p.eta * T := mul_nonneg hη.le hT0
    have := mul_le_mul_of_nonneg_left hbon hk0
    nlinarith
  set Λ := 64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H) with hΛ
  have hΛ0 : 0 < Λ := by
    rw [hΛ]
    have : (0 : ℝ) < H := by exact_mod_cast hH
    have : 0 < p.iota := by linarith
    positivity
  have hS1' : p.eta * S1 L P ℓ p πstar ω ≤ 1 / p.eta := by
    have e : p.eta * (Real.log (32 / δ) / (p.theta ^ 2 / Λ)) = p.eta * Real.log (32 / δ) * Λ / p.theta ^ 2 := by
      field_simp
    have h1 := mul_le_mul_of_nonneg_left hS1 hη.le
    rw [e] at h1
    have h2 : p.eta * Real.log (32 / δ) * Λ / p.theta ^ 2 ≤ p.eta * p.iota * Λ / p.theta ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hη.le) hΛ0.le
    linarith
  set R := p.eta * (H : ℝ) ^ 3 *
    (8 * (p.nu + 1) / p.theta + 128 * (((p.nu + 1) + 2 * H) / 4) / p.theta ^ 2) with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  have hRl : R * Real.log (32 / δ) ≤ H + 1 / p.eta :=
    le_trans (mul_le_mul_of_nonneg_left hlog hR0) hR
  have hQ' := mul_le_mul_of_nonneg_left hQ hη.le
  rw [mul_add] at hQ'
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  linarith
end
end IntroDelayAMDP.A11
namespace IntroDelayAMDP.A11
open Classical Finset IntroDelayAMDP MeasureTheory
section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
noncomputable def Xseq (πstar : St → A → ℝ) (j : ℕ) : Tape St A K H → ℝ :=
  if 1 ≤ j ∧ j ≤ K then Zk L P ℓ p πstar (j - 1) else 0
noncomputable def mseq (πstar : St → A → ℝ) (j : ℕ) : Tape St A K H → ℝ :=
  if 1 ≤ j ∧ j ≤ K then mk L P ℓ p πstar (j - 1) else 0
variable (hP : IsTransition L P)
include hP
theorem core_meas (hph : PH p H) (hγ0 : 0 < p.gamma) (hγ : p.gamma ≤ 1 / 2) (hH : 1 ≤ H)
    (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hlog : Real.log (32 / δ) ≤ p.iota) (hι : 1 ≤ p.iota)
    (hlam : p.eta * p.iota *
      (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H)) / p.theta ^ 2 ≤
      1 / p.eta)
    (hR : p.eta * (H : ℝ) ^ 3 *
      (8 * (p.nu + 1) / p.theta + 128 * (((p.nu + 1) + 2 * H) / 4) / p.theta ^ 2) * p.iota ≤
      H + 1 / p.eta)
    (hbon : (Real.exp 1 - 1) * ((H : ℝ) ^ 2 * (8 * (p.nu + 1) + 128 * (((p.nu + 1) + 2 * H) / 4))) ≤
      1 / 2 * (p.c1 * (H : ℝ) ^ 3))
    (πstar : St → A → ℝ) (hπ : IsPolicy πstar)
    (hB1 : tapeMeasure St A K H {ω | Real.log (1 / (δ / 32)) /
      (p.theta ^ 2 / (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H))) <
        S1 L P ℓ p πstar ω} ≤ ENNReal.ofReal (δ / 32)) :
    tapeMeasure St A K H (goodEvent K L P ℓ p (K - 1) ∩
        {ω | (H : ℝ) * Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K +
            1 / 2 * ∑ k ∈ Finset.range K, ∑ s, occS L P πstar s *
              bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
            2 * (1 / p.eta + H) < regTerm L P ℓ p ω πstar}) ≤ ENNReal.ofReal (δ / 16) := by
  have hη := hph.eta_pos
  have hθ := hph.theta_pos
  have hν := hph.nu_nonneg
  set μ := tapeMeasure St A K H
  set ℱ := filt (K := K) L P ℓ p hP
  set R := p.eta * (H : ℝ) ^ 3 *
    (8 * (p.nu + 1) / p.theta + 128 * (((p.nu + 1) + 2 * H) / 4) / p.theta ^ 2) with hRdef
  have hXa : Adapted ℱ (Xseq (K := K) L P ℓ p πstar) := by
    intro j
    show Measurable[tapeFilt St A K H j] (Xseq (K := K) L P ℓ p πstar j)
    unfold Xseq
    split_ifs with hj
    · have := Zk_meas (K := K) L P ℓ p hP πstar (j - 1)
      rw [show j - 1 + 1 = j by omega] at this
      exact this
    · exact measurable_const
  have hXb : ∀ j ω, 0 ≤ Xseq (K := K) L P ℓ p πstar j ω ∧ Xseq (K := K) L P ℓ p πstar j ω ≤ R := by
    intro j ω
    have hR0 : 0 ≤ R := by rw [hRdef]; positivity
    unfold Xseq
    split_ifs with hj
    · exact Zk_le L P ℓ p hP hγ0 hγ hη hν hθ πstar hπ (j - 1) ω
    · exact ⟨le_refl _, hR0⟩
  have hmm : ∀ j, 1 ≤ j → Measurable[ℱ (j - 1)] (mseq (K := K) L P ℓ p πstar j) := by
    intro j hj
    show Measurable[tapeFilt St A K H (j - 1)] (mseq (K := K) L P ℓ p πstar j)
    unfold mseq
    split_ifs with hj'
    · exact mk_meas L P ℓ p hP πstar (j - 1)
    · exact measurable_const
  have hmX : ∀ j, 1 ≤ j → μ[Xseq (K := K) L P ℓ p πstar j | ℱ (j - 1)] ≤ᵐ[μ] mseq (K := K) L P ℓ p πstar j := by
    intro j hj
    show μ[Xseq (K := K) L P ℓ p πstar j | tapeFilt St A K H (j - 1)] ≤ᵐ[μ] mseq (K := K) L P ℓ p πstar j
    unfold Xseq mseq
    split_ifs with hj'
    · exact condExp_Zk L P ℓ p hP hγ0 hγ hη hν hθ πstar hπ (j - 1) (by omega)
    · rw [condExp_zero]
  have hD1 := lemma_D_1 μ ℱ (Xseq (K := K) L P ℓ p πstar) (mseq (K := K) L P ℓ p πstar) R K hXa hXb hmm hmX (δ / 32)
    (by positivity) (by linarith)
  have hsub : goodEvent K L P ℓ p (K - 1) ∩
        {ω | (H : ℝ) * Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K +
            1 / 2 * ∑ k ∈ Finset.range K, ∑ s, occS L P πstar s *
              bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
            2 * (1 / p.eta + H) < regTerm L P ℓ p ω πstar} ⊆
      {ω | Real.log (1 / (δ / 32)) /
        (p.theta ^ 2 / (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H))) <
          S1 L P ℓ p πstar ω} ∪
      {ω | (Real.exp 1 - 1) * ∑ k ∈ Finset.Icc 1 K, mseq (K := K) L P ℓ p πstar k ω + R * Real.log (1 / (δ / 32)) <
        ∑ k ∈ Finset.Icc 1 K, Xseq (K := K) L P ℓ p πstar k ω} := by
    rintro ω ⟨hg, hlt⟩
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
    obtain ⟨n1, n2⟩ := hn
    rw [one_div_div] at n1 n2
    rw [sum_Icc_one K (fun j => Xseq (K := K) L P ℓ p πstar j ω),
      sum_Icc_one K (fun j => mseq (K := K) L P ℓ p πstar j ω)] at n2
    have e1 : ∑ k ∈ range K, Xseq (K := K) L P ℓ p πstar (k + 1) ω = ∑ k ∈ range K, Zk L P ℓ p πstar k ω := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have := Finset.mem_range.mp hk
      unfold Xseq; rw [if_pos ⟨by omega, by omega⟩]; simp
    have e2 : ∑ k ∈ range K, mseq (K := K) L P ℓ p πstar (k + 1) ω = ∑ k ∈ range K, mk L P ℓ p πstar k ω := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have := Finset.mem_range.mp hk
      unfold mseq; rw [if_pos ⟨by omega, by omega⟩]; simp
    rw [e1, e2] at n2
    have := chain L P ℓ p hP hph hγ0 hγ hH hℓ δ hlog hι hlam hR hbon πstar hπ ω hg n1 n2
    simp only [Set.mem_ofPred_eq] at hlt
    linarith
  calc μ (goodEvent K L P ℓ p (K - 1) ∩
        {ω | (H : ℝ) * Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K +
            1 / 2 * ∑ k ∈ Finset.range K, ∑ s, occS L P πstar s *
              bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
            2 * (1 / p.eta + H) < regTerm L P ℓ p ω πstar})
      ≤ μ ({ω | Real.log (1 / (δ / 32)) /
        (p.theta ^ 2 / (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H))) <
          S1 L P ℓ p πstar ω} ∪
      {ω | (Real.exp 1 - 1) * ∑ k ∈ Finset.Icc 1 K, mseq (K := K) L P ℓ p πstar k ω + R * Real.log (1 / (δ / 32)) <
        ∑ k ∈ Finset.Icc 1 K, Xseq (K := K) L P ℓ p πstar k ω}) := measure_mono hsub
    _ ≤ ENNReal.ofReal (δ / 32) + ENNReal.ofReal (δ / 32) :=
        (measure_union_le _ _).trans (add_le_add hB1 hD1)
    _ = ENNReal.ofReal (δ / 16) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
end
theorem main_A11 : ∃ C₀ : ℝ, ∀ C ≥ C₀, ∃ c > (0 : ℝ),
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      ∀ πstar : St → A → ℝ, IsPolicy πstar →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      tapeMeasure St A K H (goodEvent K L P ℓ p (K - 1) ∩
        {ω | (H : ℝ) * Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K +
            1 / 2 * ∑ k ∈ Finset.range K, ∑ s, occS L P πstar s *
              bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
            c * (1 / p.eta + H) < regTerm L P ℓ p ω πstar}) ≤ ENNReal.ofReal (δ / 16) := by
  obtain ⟨C1, hC1⟩ := Aux.A9.attempt_conc
  refine ⟨max C1 1000, fun C hC => ⟨2, by norm_num, ?_⟩⟩
  intro St A _ _ _ _ H K L P hP ℓ hℓ δ hδ hδ1 hK πstar hπ
  have hH : 1 ≤ H := by have := L.layer_lt L.s0; omega
  have hS : 1 ≤ Fintype.card St := Fintype.card_pos_iff.mpr ⟨L.s0⟩
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  have hDF := derived C (le_trans (le_max_right _ _) hC) _ _ H K hS hA hH hK δ hδ hδ1
  intro p
  have hph : PH p H := hDF.ph
  have hγ0 : 0 < p.gamma := hDF.gam_pos
  have hγ : p.gamma ≤ 1 / 2 := hDF.gam_le
  have hθ1 : p.theta ≤ 1 := hDF.theta_le
  have hι : 1 ≤ p.iota := hDF.iota_ge
  have hMle : (p.M : ℝ) ≤ 4 * p.iota / p.theta + 1 := hDF.M_le
  have hlog : Real.log (32 / δ) ≤ p.iota := hDF.log_le
  have hlam : p.eta * p.iota *
      (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H)) / p.theta ^ 2 ≤
      1 / p.eta := hDF.lam_bd
  have hR : p.eta * (H : ℝ) ^ 3 *
      (8 * (p.nu + 1) / p.theta + 128 * (((p.nu + 1) + 2 * H) / 4) / p.theta ^ 2) * p.iota ≤
      H + 1 / p.eta := hDF.R_bd
  have hbon : (Real.exp 1 - 1) * ((H : ℝ) ^ 2 * (8 * (p.nu + 1) + 128 * (((p.nu + 1) + 2 * H) / 4))) ≤
      1 / 2 * (p.c1 * (H : ℝ) ^ 3) := hDF.bon_bd
  have hlam0 : 0 < p.theta ^ 2 / (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H)) := by
    have := hph.theta_pos
    have := hph.nu_nonneg
    have : (0 : ℝ) < H := by exact_mod_cast hH
    have : 0 < p.iota := by linarith
    positivity
  have hconc := hC1 C (le_trans (le_max_left _ _) hC) St A H K L P hP ℓ hℓ δ hδ hδ1 hK
    (fun k s a => {ω | P ∈ alg1Conf L P ℓ p ω k}) (fun k s a => conf_measSet L P ℓ p hP k)
    (fun _ _ _ _ => 1 / 2) (fun _ _ _ => measurable_const)
    (fun _ _ _ _ => ⟨by norm_num, by norm_num⟩)
    (fun k s a κ ω => coef L P ℓ p ω πstar k s a κ)
    (fun k s a κ hk => coef_meas L P ℓ p hP πstar k s a κ hk)
    (fun k s a κ ω => by
      unfold coef
      have := occS_nonneg L P hP πstar hπ s
      have := (alg1Policy_pos L P ℓ p ω k s a).le
      have := prf_pos L P ℓ p ω hP hγ0 (by linarith) k s a
      have : 0 < prf L P ℓ p ω k s a := by linarith
      have := hph.nu_nonneg
      positivity)
    (p.theta ^ 2 / (64 * p.iota * (1 + (p.nu + 1) * H) * (H : ℝ) ^ 2 * ((p.nu + 1) + 2 * H)))
    (δ / 32) hlam0 (by positivity) (by linarith)
  have hB1 := hconc.1 (fun k s a κ ω hκ hatt =>
    cond_holds L P ℓ p hP hph hγ0 hγ hθ1 hι hMle hH πstar hπ k s a κ ω hκ hatt)
  refine core_meas L P ℓ p hP hph hγ0 hγ hH hℓ δ hδ hδ1 hlog hι hlam hR hbon πstar hπ ?_
  refine le_trans (measure_mono ?_) hB1
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  convert hω using 2
  unfold S1
  refine Finset.sum_congr rfl (fun κ _ => Finset.sum_congr rfl (fun k _ =>
    Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun a _ => ?_))))
  exact if_congr Iff.rfl rfl rfl
end IntroDelayAMDP.A11
open IntroDelayAMDP MeasureTheory
theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∃ c > (0 : ℝ),
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      ∀ πstar : St → A → ℝ, IsPolicy πstar →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      tapeMeasure St A K H (goodEvent K L P ℓ p (K - 1) ∩
        {ω | (H : ℝ) * Real.log (Fintype.card A) / p.eta + 2 * p.eta * (H : ℝ) ^ 5 * K +
            1 / 2 * ∑ k ∈ Finset.range K, ∑ s, occS L P πstar s *
              bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
            c * (1 / p.eta + H) < regTerm L P ℓ p ω πstar}) ≤ ENNReal.ofReal (δ / 16) :=
  IntroDelayAMDP.A11.main_A11
