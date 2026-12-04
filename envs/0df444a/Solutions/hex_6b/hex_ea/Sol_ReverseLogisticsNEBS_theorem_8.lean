-- Prove2me | solution 1 for ReverseLogisticsNEBS.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T20:23:43.849571+00:00
-- url     : https://prove2.me/submissions/48967738-bdd4-41f7-af81-9c0ad52e230c

import Mathlib
import Definitions.hex_3c.hex_db.Def_ReverseLogisticsNEBS_nebsE
import Definitions.hex_af.hex_f8.Def_ReverseLogisticsNEBS_IsOptimalInfinite
import Theorems.hex_61.hex_00.Thm_ReverseLogisticsNEBS_eq_41

open MeasureTheory ProbabilityTheory ReverseLogisticsNEBS

private lemma nebsE_le_max_self {N : ℕ} (SE y : Fin N → ℝ) (hy : Monotone y) (j : Fin N) :
    nebsE SE y j ≤ max (y j) (SE j) := by
  rw [eq_41 SE y hy j]
  exact Finset.inf'_le (fun i => max (y i) (SE i)) (by simp)

private lemma y_le_nebsE {N : ℕ} (SE y : Fin N → ℝ) (j : Fin N) :
    y j ≤ nebsE SE y j := by
  rw [nebsE]
  split_ifs <;> exact le_max_left _ _

private lemma nebsE_monotone {N : ℕ} (SE y : Fin N → ℝ) (hy : Monotone y) :
    Monotone (nebsE SE y) := by
  intro a b hab
  rw [eq_41 SE y hy a, eq_41 SE y hy b]
  apply Finset.le_inf'
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact Finset.inf'_le (fun k => max (y k) (SE k)) (by simp [le_trans hab hi])

private lemma nebsR_le_nebsE {N : ℕ} (SE SR y : Fin N → ℝ) (hy : Monotone y) (j : Fin N) :
    nebsR SE SR y j ≤ nebsE SE y j := by
  unfold nebsR
  split_ifs with h0
  · exact max_le (min_le_left _ _) (min_le_right _ _)
  · have hprev : (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin N) ≤ j :=
      Fin.mk_le_mk.mpr (Nat.sub_le _ _)
    exact max_le (nebsE_monotone SE y hy hprev) (min_le_right _ _)

private lemma nebsY_monotone {N : ℕ} (SE SR S y : Fin N → ℝ) (hy : Monotone y) :
    Monotone (nebsY SE SR S y) := by
  have hstep : ∀ (j : Fin N) (hj : j.val + 1 < N),
      nebsY SE SR S y j ≤ nebsY SE SR S y ⟨j.val + 1, hj⟩ := by
    intro j hj
    set i : Fin N := ⟨j.val + 1, hj⟩
    have hYR_le_YE : nebsR SE SR y j ≤ nebsE SE y j := nebsR_le_nebsE SE SR y hy j
    have hYE_le_YRi : nebsE SE y j ≤ nebsR SE SR y i := by
      unfold nebsR
      have hi0 : i.val ≠ 0 := by simp [i]
      simp only [hi0, ↓reduceDIte]
      have hidx : (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin N) = j := by
        apply Fin.ext; simp [i]
      rw [hidx]
      exact le_max_left _ _
    have hYRj_le_YRi : nebsR SE SR y j ≤ nebsR SE SR y i := hYR_le_YE.trans hYE_le_YRi
    have hYj_le_YRi : nebsY SE SR S y j ≤ nebsR SE SR y i := by
      unfold nebsY
      simp only [hj, ↓reduceDIte]
      exact max_le hYRj_le_YRi (min_le_right _ _)
    have hYRi_le_Yi : nebsR SE SR y i ≤ nebsY SE SR S y i := by
      unfold nebsY
      split_ifs <;> exact le_max_left _ _
    exact hYj_le_YRi.trans hYRi_le_Yi
  intro a b hab
  have hle : ∀ d : ℕ, ∀ (k : Fin N) (hk : k.val + d < N),
      nebsY SE SR S y k ≤ nebsY SE SR S y ⟨k.val + d, hk⟩ := by
    intro d
    induction d with
    | zero => intro k _; exact le_rfl
    | succ d ih =>
      intro k hk
      have hk1 : k.val + d < N := by omega
      exact (ih k hk1).trans (hstep ⟨k.val + d, hk1⟩ hk)
  have hab' : a.val ≤ b.val := hab
  have hEq : b = ⟨a.val + (b.val - a.val), by omega⟩ := Fin.ext (show b.val = a.val + (b.val - a.val) by omega)
  rw [hEq]
  exact hle (b.val - a.val) a (by omega)

private def NoRevPrefix {N : ℕ} (SR : Fin N → ℝ) (k : ℕ) (y : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, i.val < k →
    if i.val = 0 then y i ≤ max (SR i) 0
    else y i ≤ max (SR i) (y ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)

private lemma nebsR_eq_nebsE_of_noRevAt {N : ℕ} (SE SR : Fin N → ℝ)
    (hES : ∀ j, SE j ≤ SR j) (y : Fin N → ℝ) (hy : Monotone y) (i : Fin N)
    (hi : if i.val = 0 then y i ≤ max (SR i) 0
          else y i ≤ max (SR i) (y ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)) :
    nebsR SE SR y i = nebsE SE y i := by
  apply le_antisymm (nebsR_le_nebsE SE SR y hy i)
  have hYE_ub : nebsE SE y i ≤ max (y i) (SE i) := nebsE_le_max_self SE y hy i
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte] at hi
    have hYE_le : nebsE SE y i ≤ max (SR i) 0 :=
      hYE_ub.trans (max_le hi ((hES i).trans (le_max_left _ _)))
    unfold nebsR
    simp only [h0, ↓reduceDIte]
    rcases le_max_iff.mp hYE_le with hSR | hzero
    · exact (le_min hSR le_rfl).trans (le_max_right _ _)
    · exact (le_min le_rfl hzero).trans (le_max_left _ _)
  · simp only [h0, ↓reduceIte] at hi
    set ip : Fin N := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    unfold nebsR
    simp only [h0, ↓reduceDIte]
    rcases le_max_iff.mp hi with hSR | hprev
    · have hYE_le : nebsE SE y i ≤ SR i := hYE_ub.trans (max_le hSR (hES i))
      exact (le_min hYE_le le_rfl).trans (le_max_right _ _)
    · rcases le_or_gt (nebsE SE y i) (y i) with hle | hgt
      · have hle_ip : nebsE SE y i ≤ nebsE SE y ip :=
          (hle.trans hprev).trans (y_le_nebsE SE y ip)
        exact hle_ip.trans (le_max_left _ _)
      · have hYE_le : nebsE SE y i ≤ SE i := by
          rcases le_total (y i) (SE i) with hyS | hSy
          · rwa [max_eq_right hyS] at hYE_ub
          · rw [max_eq_left hSy] at hYE_ub
            linarith
        have hYE_SR : nebsE SE y i ≤ SR i := hYE_le.trans (hES i)
        exact (le_min hYE_SR le_rfl).trans (le_max_right _ _)

private lemma noRevPrefix_step {N : ℕ} (SE SR S : Fin N → ℝ)
    (hord : ∀ j, SE j ≤ S j ∧ S j ≤ SR j) (y : Fin N → ℝ) (hy : Monotone y)
    (d : ℝ) (hd : 0 ≤ d) (k : ℕ) (hk : NoRevPrefix SR k y) :
    NoRevPrefix SR (k + 1) (fun i => nebsY SE SR S y i - d) := by
  have hES : ∀ j, SE j ≤ SR j := fun j => (hord j).1.trans (hord j).2
  intro i hi
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    have hYR0 : nebsR SE SR y i ≤ max (SR i) 0 := by
      unfold nebsR
      simp only [h0, ↓reduceDIte]
      exact max_le ((min_le_right _ _).trans (le_max_right _ _))
        ((min_le_left _ _).trans (le_max_left _ _))
    have hY0 : nebsY SE SR S y i ≤ max (SR i) 0 := by
      unfold nebsY
      split_ifs with hlt
      · exact max_le hYR0 ((min_le_left _ _).trans ((hord i).2.trans (le_max_left _ _)))
      · exact max_le hYR0 ((hord i).2.trans (le_max_left _ _))
    linarith
  · simp only [h0, ↓reduceIte]
    set ip : Fin N := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have hip_lt : ip.val < k := by dsimp [ip]; omega
    have hYR_ip : nebsR SE SR y ip = nebsE SE y ip :=
      nebsR_eq_nebsE_of_noRevAt SE SR hES y hy ip (hk ip hip_lt)
    have hY_ip : nebsE SE y ip ≤ nebsY SE SR S y ip := by
      rw [← hYR_ip]
      unfold nebsY
      split_ifs <;> exact le_max_left _ _
    have hYRi : nebsR SE SR y i ≤ max (SR i) (nebsE SE y ip) := by
      unfold nebsR
      simp only [h0, ↓reduceDIte]
      exact max_le (le_max_right _ _) ((min_le_left _ _).trans (le_max_left _ _))
    have hYi_le_max : nebsY SE SR S y i ≤ max (nebsR SE SR y i) (S i) := by
      unfold nebsY
      split_ifs with hlt
      · exact max_le (le_max_left _ _) ((min_le_left _ _).trans (le_max_right _ _))
      · exact le_rfl
    rcases le_max_iff.mp hYi_le_max with hle_YR | hle_S
    · rcases le_max_iff.mp (hle_YR.trans hYRi) with hSR | hYEp
      · exact le_trans (by linarith) (le_max_left _ _)
      · have hle_Yip : nebsY SE SR S y i ≤ nebsY SE SR S y ip := hYEp.trans hY_ip
        exact le_trans (by linarith) (le_max_right _ _)
    · have hSR : nebsY SE SR S y i ≤ SR i := hle_S.trans (hord i).2
      exact le_trans (by linarith) (le_max_left _ _)

private lemma traj_monotone {N : ℕ} (SE SR S y₁ : Fin N → ℝ) (hy₁ : Monotone y₁)
    (d : ℕ → ℝ) : ∀ t, Monotone (traj SE SR S y₁ d t)
  | 0 => hy₁
  | 1 => hy₁
  | t + 2 => by
    intro a b hab
    have hih := traj_monotone SE SR S y₁ hy₁ d (t + 1)
    have hY := nebsY_monotone SE SR S (traj SE SR S y₁ d (t + 1)) hih hab
    change nebsY SE SR S (traj SE SR S y₁ d (t + 1)) a - d (t + 1) ≤
      nebsY SE SR S (traj SE SR S y₁ d (t + 1)) b - d (t + 1)
    linarith

private lemma traj_noRevPrefix {N : ℕ} (SE SR S y₁ : Fin N → ℝ)
    (hord : ∀ j, SE j ≤ S j ∧ S j ≤ SR j) (hy₁ : Monotone y₁)
    (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (k₀ : ℕ) (hk₀ : NoRevPrefix SR k₀ y₁) :
    ∀ m, NoRevPrefix SR (k₀ + m) (traj SE SR S y₁ d (m + 1))
  | 0 => by simpa [traj] using hk₀
  | m + 1 => by
    have hih := traj_noRevPrefix SE SR S y₁ hord hy₁ d hd k₀ hk₀ m
    have hmono := traj_monotone SE SR S y₁ hy₁ d (m + 1)
    have hstep := noRevPrefix_step SE SR S hord (traj SE SR S y₁ d (m + 1)) hmono
      (d (m + 1)) (hd (m + 1)) (k₀ + m) hih
    simpa [traj, Nat.add_assoc] using hstep

private lemma reverseOrder_zero_of_noRev {N : ℕ} (SE SR S y₁ : Fin N → ℝ)
    (hord : ∀ j, SE j ≤ S j ∧ S j ≤ SR j) (hy₁ : Monotone y₁)
    (d : ℕ → ℝ) (t : ℕ) (hN : NoRevPrefix SR N (traj SE SR S y₁ d t)) (i : Fin N) :
    reverseOrder SE SR S y₁ d t i = 0 := by
  have hES : ∀ j, SE j ≤ SR j := fun j => (hord j).1.trans (hord j).2
  unfold reverseOrder
  rw [nebsR_eq_nebsE_of_noRevAt SE SR hES (traj SE SR S y₁ d t)
    (traj_monotone SE SR S y₁ hy₁ d t) i (hN i i.isLt)]
  ring

theorem solution {N : ℕ} (M : Model N Unit) (hM : M.Standing) (hstat : M.Stationary)
    (SE SR S : Fin N → ℝ) (hord : ∀ j, SE j ≤ S j ∧ S j ≤ SR j)
    (hopt : M.IsOptimalInfinite (fun _ => SE) (fun _ => SR) (fun _ => S))
    (y₁ : Fin N → ℝ) (hy₁ : Monotone y₁) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) :
    ((∀ j, y₁ j ≤ SR j) → ∀ t, 1 ≤ t → ∀ i, reverseOrder SE SR S y₁ d t i = 0) ∧
    (∀ j : Fin N, SR j < y₁ j → (∀ i : Fin N, i < j → y₁ i ≤ SR i) →
      ∀ t, N - j.val + 1 ≤ t → ∀ i, reverseOrder SE SR S y₁ d t i = 0) := by
  constructor
  · intro hall t ht i
    have hk₀ : NoRevPrefix SR N y₁ := by
      intro k _
      split_ifs
      · exact (hall k).trans (le_max_left _ _)
      · exact (hall k).trans (le_max_left _ _)
    have hm : NoRevPrefix SR (N + (t - 1)) (traj SE SR S y₁ d ((t - 1) + 1)) :=
      traj_noRevPrefix SE SR S y₁ hord hy₁ d hd N hk₀ (t - 1)
    have ht_eq : (t - 1) + 1 = t := by omega
    rw [ht_eq] at hm
    have hN : NoRevPrefix SR N (traj SE SR S y₁ d t) := fun k hk => hm k (by omega)
    exact reverseOrder_zero_of_noRev SE SR S y₁ hord hy₁ d t hN i
  · intro j _ hlt t ht i
    have hk₀ : NoRevPrefix SR j.val y₁ := by
      intro k hk
      have hkj : k < j := Fin.mk_lt_mk.mpr hk
      split_ifs
      · exact (hlt k hkj).trans (le_max_left _ _)
      · exact (hlt k hkj).trans (le_max_left _ _)
    have hm : NoRevPrefix SR (j.val + (t - 1)) (traj SE SR S y₁ d ((t - 1) + 1)) :=
      traj_noRevPrefix SE SR S y₁ hord hy₁ d hd j.val hk₀ (t - 1)
    have ht_eq : (t - 1) + 1 = t := by omega
    rw [ht_eq] at hm
    have hN : NoRevPrefix SR N (traj SE SR S y₁ d t) := fun k hk => hm k (by omega)
    exact reverseOrder_zero_of_noRev SE SR S y₁ hord hy₁ d t hN i
