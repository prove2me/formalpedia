-- Prove2me | solution 1 for PigeonholeDesign.MultiDim.component_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:30:57.188127+00:00
-- url     : https://prove2.me/submissions/a48c09ae-a55b-4264-8855-a160eaedb41e

import Mathlib
import Definitions.hex_8e.hex_b1.Def_PigeonholeDesign_MultiDim_Setting
import Definitions.hex_61.hex_02.Def_PigeonholeDesign_MultiDim_Stopping
import Theorems.hex_4c.hex_8a.Thm_PigeonholeDesign_Matching_discrepancyOn_le_hierarchical
import Theorems.hex_98.hex_13.Thm_PigeonholeDesign_MultiDim_open_subject_own_coin
import Theorems.hex_48.hex_0a.Thm_PigeonholeDesign_MultiDim_unmatched_imbalance
import Theorems.hex_65.hex_41.Thm_PigeonholeDesign_Rademacher_avg_abs_sum_le

-- ===== part 1 =====

open PigeonholeDesign.MultiDim

namespace C2Aux

section Generic
variable {ι : Type*} [DecidableEq ι] {T : ℕ} (cell : Fin T → ι)

/-- subject `t` is open (unmatched) at time `n` -/
def isOpen (n : ℕ) (t : Fin T) : Prop :=
  (t : ℕ) < n ∧ Even (Finset.univ.filter (fun s : Fin T => s < t ∧ cell s = cell t)).card ∧
    ∀ s : Fin T, t < s → (s : ℕ) < n → cell s ≠ cell t

instance (n : ℕ) : DecidablePred (isOpen cell n) := fun t =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

lemma not_matched_iff (w : Fin T → Bool) (t : Fin T) :
    t ∉ matched cell w ↔ isOpen cell (tau w) t ∨ tau w ≤ (t : ℕ) := by
  by_cases ht : (t : ℕ) < tau w
  swap
  · constructor
    · intro _; right; omega
    · intro _ hm
      simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      omega
  simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and, isOpen]
  · have hlt : ¬ tau w ≤ (t : ℕ) := by omega
    simp only [ht, true_and, hlt, or_false]
    by_cases hex : ∃ s' : Fin T, t < s' ∧ (s' : ℕ) < tau w ∧ cell s' = cell t
    · obtain ⟨s', h1, h2, h3⟩ := hex
      constructor
      · intro h; exact absurd (Or.inr ⟨s', h1, h2, h3⟩) h
      · rintro ⟨_, h⟩; exact absurd h3 (h s' h1 h2)
    · push Not at hex
      have hcard : (Finset.univ.filter (fun s' : Fin T => (s' : ℕ) < tau w ∧ cell s' = cell t)) =
          insert t (Finset.univ.filter (fun s : Fin T => s < t ∧ cell s = cell t)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_trichotomy s t with h | h | h
          · exact Or.inr ⟨h, h2⟩
          · exact Or.inl h
          · exact absurd h2 (hex s h h1)
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨ht, rfl⟩
          · exact ⟨lt_trans (Fin.lt_def.1 h1) ht, h2⟩
      rw [hcard, Finset.card_insert_of_notMem (by simp)]
      constructor
      · intro h
        push Not at h
        refine ⟨?_, hex⟩
        rcases Nat.even_or_odd (Finset.univ.filter (fun s : Fin T => s < t ∧ cell s = cell t)).card
          with he | ho
        · exact he
        · exact absurd (ho.add_one) (Nat.not_even_iff_odd.2 (by simpa using h.1) |> fun h' => by
            intro h''; exact h' h'')
      · rintro ⟨he, _⟩ h
        rcases h with h | ⟨s', h1, h2, h3⟩
        · exact (Nat.not_even_iff_odd.2 he.add_one) h
        · exact hex s' h1 h2 h3

lemma open_lt {n : ℕ} {t : Fin T} (h : isOpen cell n t) : (t : ℕ) < n := h.1

lemma open_inj {n : ℕ} {t t' : Fin T} (h : isOpen cell n t) (h' : isOpen cell n t')
    (hc : cell t = cell t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd hc.symm (h.2.2 t' hlt h'.1)
  · exact heq
  · exact absurd hc (h'.2.2 t hgt h.1)

/-- open sets restricted to a cell-closed set `G` do not change at a step whose subject is
outside `G` -/
lemma open_step (G : Finset (Fin T)) (hG : ∀ s t, t ∈ G → cell s = cell t → s ∈ G) (n : ℕ)
    (hn : ∀ h : n < T, (⟨n, h⟩ : Fin T) ∉ G) :
    Finset.univ.filter (fun t => t ∈ G ∧ isOpen cell (n + 1) t) =
      Finset.univ.filter (fun t => t ∈ G ∧ isOpen cell n t) := by
  refine Finset.ext (fun t => ?_)
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, isOpen]
  constructor
  · rintro ⟨hG', h1, h2, h3⟩
    have htn : (t : ℕ) ≠ n := by
      intro h; apply hn (h ▸ t.2); convert hG' using 1; exact Fin.ext h.symm
    exact ⟨hG', by omega, h2, fun s hs hsn => h3 s hs (by omega)⟩
  · rintro ⟨hG', h1, h2, h3⟩
    refine ⟨hG', by omega, h2, fun s hs hsn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hsn with h | h
    · exact h3 s hs h
    · intro hc
      apply hn (h ▸ s.2)
      have := hG s t hG' hc
      convert this using 1; exact Fin.ext h.symm

lemma window_card (G : Finset (Fin T)) (hG : ∀ s t, t ∈ G → cell s = cell t → s ∈ G)
    (n0 : ℕ) : ∀ k : ℕ,
    ((Finset.Icc n0 (n0 + k)).image
        (fun n => Finset.univ.filter (fun t => t ∈ G ∧ isOpen cell n t))).card ≤
      1 + (G.filter (fun t : Fin T => n0 ≤ (t : ℕ) ∧ (t : ℕ) < n0 + k)).card := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc n0 (n0 + (k + 1)) = insert (n0 + k + 1) (Finset.Icc n0 (n0 + k)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.image_insert]
    by_cases hin : ∃ h : n0 + k < T, (⟨n0 + k, h⟩ : Fin T) ∈ G
    · obtain ⟨h, hmem⟩ := hin
      have hc : (G.filter (fun t : Fin T => n0 ≤ (t : ℕ) ∧ (t : ℕ) < n0 + (k + 1))) =
          insert (⟨n0 + k, h⟩ : Fin T) (G.filter (fun t : Fin T => n0 ≤ (t : ℕ) ∧ (t : ℕ) < n0 + k)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hk : (t : ℕ) = n0 + k
          · left; exact Fin.ext hk
          · right; exact ⟨h1, h2, by omega⟩
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨hmem, by simp, by simp⟩
          · exact ⟨h1, h2, by omega⟩
      have hci : (insert (⟨n0 + k, h⟩ : Fin T)
          (G.filter (fun t : Fin T => n0 ≤ (t : ℕ) ∧ (t : ℕ) < n0 + k))).card =
          (G.filter (fun t : Fin T => n0 ≤ (t : ℕ) ∧ (t : ℕ) < n0 + k)).card + 1 :=
        Finset.card_insert_of_notMem (by simp)
      rw [hc, hci]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · push Not at hin
      have hst := open_step cell G hG (n0 + k) hin
      have hmem : (Finset.univ.filter (fun t => t ∈ G ∧ isOpen cell (n0 + k) t)) ∈
          (Finset.Icc n0 (n0 + k)).image
            (fun n => Finset.univ.filter (fun t => t ∈ G ∧ isOpen cell n t)) :=
        Finset.mem_image.2 ⟨n0 + k, Finset.mem_Icc.2 ⟨by omega, le_refl _⟩, rfl⟩
      rw [hst, Finset.insert_eq_of_mem hmem]
      refine ih.trans ?_
      gcongr
      omega

end Generic

end C2Aux

-- ===== part 2 =====

open PigeonholeDesign.MultiDim

namespace C2Aux

section Grid

/-- level-`j` key of a pigeonhole: discrete part and cell indices divided by `2^j`; constant
from level `J` on -/
def lkey {q p : ℕ} (J j : ℕ) (z : (Fin q → ℝ) × (Fin p → ℕ)) : (Fin q → ℝ) × (Fin p → ℕ) :=
  if j < J then (z.1, fun i => z.2 i / 2 ^ j) else (0, 0)

lemma lkey_nest {q p : ℕ} (J j : ℕ) (z z' : (Fin q → ℝ) × (Fin p → ℕ))
    (h : lkey J j z = lkey J j z') : lkey J (j + 1) z = lkey J (j + 1) z' := by
  unfold lkey at *
  by_cases hj : j + 1 < J
  · rw [if_pos hj, if_pos hj]
    rw [if_pos (by omega), if_pos (by omega)] at h
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨h.1, funext fun i => ?_⟩
    have := congrFun h.2 i
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, this]
  · rw [if_neg hj, if_neg hj]

lemma idx_bounds {m : ℕ} (hm : 1 ≤ m) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((min ⌊y * m⌋₊ (m - 1) : ℕ) : ℝ) ≤ y * m ∧ y * m ≤ ((min ⌊y * m⌋₊ (m - 1) : ℕ) : ℝ) + 1 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hy0 : 0 ≤ y * m := mul_nonneg hy.1 hmpos.le
  constructor
  · calc ((min ⌊y * m⌋₊ (m - 1) : ℕ) : ℝ) ≤ (⌊y * m⌋₊ : ℝ) := by
          exact_mod_cast min_le_left _ _
      _ ≤ y * m := Nat.floor_le hy0
  · rcases le_total ⌊y * m⌋₊ (m - 1) with h1 | h1
    · rw [min_eq_left h1]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h1]; push_cast [Nat.cast_sub hm]; nlinarith [hy.2]

lemma coord_close {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (y y' : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hy' : y' ∈ Set.Icc (0 : ℝ) 1)
    (h : min ⌊y * m⌋₊ (m - 1) / 2 ^ j = min ⌊y' * m⌋₊ (m - 1) / 2 ^ j) :
    |y - y'| ≤ 2 ^ j / m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨a1, a2⟩ := idx_bounds hm y hy
  obtain ⟨b1, b2⟩ := idx_bounds hm y' hy'
  set i := min ⌊y * m⌋₊ (m - 1)
  set i' := min ⌊y' * m⌋₊ (m - 1)
  have hpos : 0 < 2 ^ j := by positivity
  have e1 := Nat.div_add_mod i (2 ^ j)
  have e2 := Nat.div_add_mod i' (2 ^ j)
  have m1 := Nat.mod_lt i hpos
  have m2 := Nat.mod_lt i' hpos
  rw [h] at e1
  have k1 : (i : ℝ) ≤ i' + 2 ^ j - 1 := by
    have : i + 1 ≤ i' + 2 ^ j := by omega
    have : ((i + 1 : ℕ) : ℝ) ≤ ((i' + 2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have k2 : (i' : ℝ) ≤ i + 2 ^ j - 1 := by
    have : i' + 1 ≤ i + 2 ^ j := by omega
    have : ((i' + 1 : ℕ) : ℝ) ≤ ((i + 2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  rw [abs_sub_le_iff, le_div_iff₀ hmpos, le_div_iff₀ hmpos]
  constructor <;> nlinarith

variable {q p T : ℕ} (S : Fin q → Finset ℝ) (hS : ∀ i, (S i : Set ℝ) ⊆ Set.Icc 0 1)

lemma lkey_dist {m : ℕ} (hm : 1 ≤ m) (J j : ℕ) (hj : j < J) (z z' : Cov q p)
    (hz : ∀ i, z (Sum.inr i) ∈ Set.Icc (0 : ℝ) 1) (hz' : ∀ i, z' (Sum.inr i) ∈ Set.Icc (0 : ℝ) 1)
    (h : lkey J j (gridHole m z) = lkey J j (gridHole m z')) :
    dist z z' ≤ Real.sqrt p * 2 ^ j / m := by
  unfold lkey gridHole at h
  rw [if_pos hj, if_pos hj] at h
  simp only [Prod.mk.injEq] at h
  have h1 : ∀ i, z (Sum.inl i) = z' (Sum.inl i) := fun i => congrFun h.1 i
  have h2 : ∀ i, |z (Sum.inr i) - z' (Sum.inr i)| ≤ 2 ^ j / m := fun i =>
    coord_close hm j _ _ (hz i) (hz' i) (congrFun h.2 i)
  rw [EuclideanSpace.dist_eq]
  calc Real.sqrt (∑ i, dist (z i) (z' i) ^ 2) ≤ Real.sqrt (p * (2 ^ j / (m : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [Fintype.sum_sum_type]
        have : ∑ i : Fin q, dist (z (Sum.inl i)) (z' (Sum.inl i)) ^ 2 = 0 := by simp [h1]
        rw [this, zero_add]
        calc ∑ i : Fin p, dist (z (Sum.inr i)) (z' (Sum.inr i)) ^ 2
            ≤ ∑ i : Fin p, (2 ^ j / (m : ℝ)) ^ 2 := by
              apply Finset.sum_le_sum; intro i _
              rw [Real.dist_eq]
              exact pow_le_pow_left₀ (abs_nonneg _) (h2 i) 2
          _ = p * (2 ^ j / (m : ℝ)) ^ 2 := by simp
    _ = Real.sqrt p * 2 ^ j / m := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]; ring

include hS in
lemma all_dist (z z' : Cov q p) (hd : ∀ i, z (Sum.inl i) ∈ S i) (hd' : ∀ i, z' (Sum.inl i) ∈ S i)
    (hz : ∀ i, z (Sum.inr i) ∈ Set.Icc (0 : ℝ) 1) (hz' : ∀ i, z' (Sum.inr i) ∈ Set.Icc (0 : ℝ) 1) :
    dist z z' ≤ Real.sqrt (q + p) := by
  have hall : ∀ i, |z i - z' i| ≤ 1 := by
    intro i
    have key : ∀ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 → |a - b| ≤ 1 := by
      intro a b ha hb; rw [abs_sub_le_iff]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rcases i with i | i
    · exact key _ _ (hS i (hd i)) (hS i (hd' i))
    · exact key _ _ (hz i) (hz' i)
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i, dist (z i) (z' i) ^ 2 ≤ ∑ _i : Fin q ⊕ Fin p, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        rw [Real.dist_eq]
        have := hall i
        nlinarith [abs_nonneg (z i - z' i)]
    _ = q + p := by simp

end Grid

end C2Aux

-- ===== part 3 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

/-- sign of an assignment -/
noncomputable def sg (b : Bool) : ℝ := if b then -1 else 1

lemma abs_sg (b : Bool) : |sg b| = 1 := by unfold sg; split_ifs <;> simp

lemma imb_eq_sum {T : ℕ} (w : Fin T → Bool) (A : Finset (Fin T)) :
    ((A.filter (fun t => w t = false)).card : ℝ) - (A.filter (fun t => w t = true)).card =
      ∑ t ∈ A, sg (w t) := by
  unfold sg
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have : A.filter (fun t => ¬ w t = true) = A.filter (fun t => w t = false) := by
    congr 1; ext t; simp
  rw [this]; ring

lemma abs_sum_sg_le {T : ℕ} (w : Fin T → Bool) (A : Finset (Fin T)) :
    |∑ t ∈ A, sg (w t)| ≤ A.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_sg]

lemma card_ge {T : ℕ} (n : ℕ) (hn : n ≤ T) :
    (Finset.univ.filter (fun t : Fin T => n ≤ (t : ℕ))).card = T - n := by
  have : (Finset.univ.filter (fun t : Fin T => n ≤ (t : ℕ))).map Fin.valEmbedding =
      Finset.Ico n T := by
    ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨t, h1, rfl⟩; exact ⟨h1, t.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico]

/-- the generic per-coin bound -/
lemma per_coin {E κ ι : Type*} [PseudoMetricSpace E] [DecidableEq κ] [DecidableEq ι] {T : ℕ}
    (x : Fin T → E) (cell : Fin T → ι) (w coin : Fin T → Bool) (R : Finset (Fin T)) (τ : ℕ)
    (hτT : τ ≤ T)
    (J : ℕ) (key : ℕ → Fin T → κ) (δ : ℕ → ℝ)
    (hnest : ∀ j t s, key j t = key j s → key (j + 1) t = key (j + 1) s)
    (htop : ∀ t s, key J t = key J s)
    (hδ : ∀ j t s, key j t = key j s → dist (x t) (x s) ≤ δ j) (hδ0 : ∀ j, 0 ≤ δ j)
    (hR : ∀ t, t ∈ R ↔ isOpen cell τ t ∨ τ ≤ (t : ℕ))
    (hcoin : ∀ t, isOpen cell τ t → w t = coin t)
    (W : ℝ) (hW : ((Finset.univ.filter (isOpen cell τ)).card : ℝ) ≤ W)
    (hTτ : (T : ℝ) - τ = |∑ t ∈ Finset.univ.filter (isOpen cell τ), sg (coin t)|) :
    discrepancyOn x w R ≤ (δ 0 * (W + |∑ t ∈ Finset.univ.filter (isOpen cell τ), sg (coin t)|) +
      ∑ j ∈ Finset.range J, δ (j + 1) *
        (∑ v ∈ Finset.univ.image (key j),
            |∑ t ∈ Finset.univ.filter (fun t => key j t = v ∧ isOpen cell τ t), sg (coin t)| +
          |∑ t ∈ Finset.univ.filter (isOpen cell τ), sg (coin t)|)) / 2 := by
  set Sall := |∑ t ∈ Finset.univ.filter (isOpen cell τ), sg (coin t)| with hSall
  have hpost : ((Finset.univ.filter (fun t : Fin T => τ ≤ (t : ℕ))).card : ℝ) = Sall := by
    rw [card_ge τ hτT, Nat.cast_sub hτT]; exact hTτ
  have hRsplit : R = Finset.univ.filter (isOpen cell τ) ∪
      Finset.univ.filter (fun t : Fin T => τ ≤ (t : ℕ)) := by
    ext t; simp [hR t]
  have hdisj : ∀ (P : Fin T → Prop) [DecidablePred P],
      Disjoint ((Finset.univ.filter (isOpen cell τ)).filter P)
        ((Finset.univ.filter (fun t : Fin T => τ ≤ (t : ℕ))).filter P) := by
    intro P _
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have := open_lt cell h1.1; omega
  -- the RHS is nonnegative
  have hRHS : 0 ≤ (δ 0 * (W + Sall) + ∑ j ∈ Finset.range J, δ (j + 1) *
      (∑ v ∈ Finset.univ.image (key j),
          |∑ t ∈ Finset.univ.filter (fun t => key j t = v ∧ isOpen cell τ t), sg (coin t)| +
        Sall)) / 2 := by
    have hW0 : 0 ≤ W := le_trans (Nat.cast_nonneg _) hW
    have : 0 ≤ Sall := abs_nonneg _
    apply div_nonneg _ (by norm_num)
    apply add_nonneg (mul_nonneg (hδ0 0) (by linarith))
    apply Finset.sum_nonneg; intro j _
    apply mul_nonneg (hδ0 _)
    apply add_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) this
  by_cases hbal : (R.filter (fun t => w t = false)).card = (R.filter (fun t => w t = true)).card
  swap
  · -- junk value
    have hempty : IsEmpty ({t // t ∈ R ∧ w t = false} ≃ {t // t ∈ R ∧ w t = true}) := by
      constructor; intro e
      apply hbal
      have := Fintype.card_congr e
      rw [Fintype.card_subtype, Fintype.card_subtype] at this
      convert this using 2 <;> ext t <;> simp
    unfold discrepancyOn
    rw [Real.iInf_of_isEmpty]; exact hRHS
  have hmain := PigeonholeDesign.Matching.discrepancyOn_le_hierarchical x w R J key δ hnest htop
    (fun j t s _ _ hk => hδ j t s hk) hbal
  refine hmain.trans ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (hδ0 0)
    rw [hRsplit]
    refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
    push_cast; rw [hpost]; linarith
  · apply Finset.sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_left _ (hδ0 _)
    -- per-block bound
    have hblock : ∀ v, |((R.filter (fun t => key j t = v ∧ w t = false)).card : ℝ) -
        (R.filter (fun t => key j t = v ∧ w t = true)).card| ≤
        |∑ t ∈ Finset.univ.filter (fun t => key j t = v ∧ isOpen cell τ t), sg (coin t)| +
          ((Finset.univ.filter (fun t : Fin T => key j t = v ∧ τ ≤ (t : ℕ))).card : ℝ) := by
      intro v
      have e1 := imb_eq_sum w (R.filter (fun t => key j t = v))
      rw [Finset.filter_filter, Finset.filter_filter] at e1
      rw [e1, hRsplit, Finset.filter_union, Finset.sum_union (hdisj _)]
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · congr 1
        rw [Finset.filter_filter]
        apply Finset.sum_congr
        · ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [hcoin t ht.2]
      · refine (abs_sum_sg_le w _).trans (le_of_eq ?_)
        rw [Finset.filter_filter]
        congr 2; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    calc ∑ v ∈ R.image (key j), |((R.filter (fun t => key j t = v ∧ w t = false)).card : ℝ) -
          (R.filter (fun t => key j t = v ∧ w t = true)).card|
        ≤ ∑ v ∈ Finset.univ.image (key j),
            |((R.filter (fun t => key j t = v ∧ w t = false)).card : ℝ) -
              (R.filter (fun t => key j t = v ∧ w t = true)).card| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.subset_univ _))
            (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ v ∈ Finset.univ.image (key j),
            (|∑ t ∈ Finset.univ.filter (fun t => key j t = v ∧ isOpen cell τ t), sg (coin t)| +
              ((Finset.univ.filter (fun t : Fin T => key j t = v ∧ τ ≤ (t : ℕ))).card : ℝ)) :=
          Finset.sum_le_sum (fun v _ => hblock v)
      _ = _ := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [← hpost]
          have := Finset.card_eq_sum_card_fiberwise
            (s := Finset.univ.filter (fun t : Fin T => τ ≤ (t : ℕ)))
            (t := Finset.univ.image (key j)) (f := key j)
            (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rw [this]; push_cast
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.filter_filter]
          congr 2; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

end C2Aux

-- ===== part 4 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

lemma avg_block {ι : Type*} [DecidableEq ι] {T : ℕ} (cell : Fin T → ι) (G : Finset (Fin T))
    (hG : ∀ s t, t ∈ G → cell s = cell t → s ∈ G) (τ : (Fin T → Bool) → ℕ) (n0 : ℕ)
    (hτ : ∀ coin, n0 ≤ τ coin ∧ τ coin ≤ T) (K : ℕ)
    (hK : ∀ n, (Finset.univ.filter (fun t => t ∈ G ∧ isOpen cell n t)).card ≤ K) :
    (∑ coin : Fin T → Bool,
        |∑ t ∈ Finset.univ.filter (fun t => t ∈ G ∧ isOpen cell (τ coin) t), sg (coin t)|) / 2 ^ T ≤
      Real.sqrt (2 * K * Real.log (2 * (1 + (G.filter (fun t : Fin T =>
        n0 ≤ (t : ℕ) ∧ (t : ℕ) < T)).card))) := by
  have hn0 : n0 ≤ T := (hτ (fun _ => false)).1.trans (hτ _).2
  set 𝒜 := (Finset.Icc n0 (n0 + (T - n0))).image
    (fun n => Finset.univ.filter (fun t => t ∈ G ∧ isOpen cell n t)) with h𝒜
  have hcard := window_card cell G hG n0 (T - n0)
  rw [← h𝒜, show n0 + (T - n0) = T by omega] at hcard
  have hrad := PigeonholeDesign.Rademacher.avg_abs_sum_le 𝒜 K
    (fun A hA => by
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hA
      exact hK n)
    (fun coin => Finset.univ.filter (fun t => t ∈ G ∧ isOpen cell (τ coin) t))
    (fun coin => Finset.mem_image.2 ⟨τ coin, Finset.mem_Icc.2 ⟨(hτ coin).1, by
      have := (hτ coin).2; omega⟩, rfl⟩)
  have hpos : 0 < 𝒜.card := Finset.card_pos.2 ⟨_, Finset.mem_image.2 ⟨n0,
    Finset.mem_Icc.2 ⟨le_refl _, by omega⟩, rfl⟩⟩
  refine le_trans (le_of_eq ?_) (hrad.trans ?_)
  · rfl
  · apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by positivity)
    have : (𝒜.card : ℝ) ≤ 1 + (G.filter (fun t : Fin T => n0 ≤ (t : ℕ) ∧ (t : ℕ) < T)).card := by
      exact_mod_cast hcard
    linarith

end C2Aux

-- ===== part 5 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

section GridCount
variable {q p T : ℕ} (S : Fin q → Finset ℝ) (m : ℕ) (x : Fin T → Cov q p)

lemma open_block_card (hm : 1 ≤ m) (J j : ℕ) (hj : j < J) (v : (Fin q → ℝ) × (Fin p → ℕ))
    (n : ℕ) :
    (Finset.univ.filter (fun t => t ∈ Finset.univ.filter
        (fun t => lkey J j (gridHole m (x t)) = v) ∧
      isOpen (fun t => gridHole m (x t)) n t)).card ≤ (2 ^ j) ^ p := by
  have hbox : (Fintype.piFinset (fun _ : Fin p => Finset.range (2 ^ j))).card = (2 ^ j) ^ p := by
    rw [Fintype.card_piFinset]; simp
  rw [← hbox]
  apply Finset.card_le_card_of_injOn (fun t => fun i => (gridHole m (x t)).2 i % 2 ^ j)
  · intro t _
    simp only [Finset.coe_filter, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.mem_coe, Finset.mem_range, forall_const]
    intro i; exact Nat.mod_lt _ (by positivity)
  · intro t ht t' ht' heq
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at ht ht'
    apply open_inj (fun t => gridHole m (x t)) ht.2 ht'.2
    have hk : lkey J j (gridHole m (x t)) = lkey J j (gridHole m (x t')) := ht.1.trans ht'.1.symm
    unfold lkey at hk
    rw [if_pos hj, if_pos hj] at hk
    simp only [Prod.mk.injEq] at hk
    refine Prod.ext hk.1 (funext fun i => ?_)
    have h1 := congrFun hk.2 i
    have h2 := congrFun heq i
    simp only at h2
    rw [← Nat.div_add_mod ((gridHole m (x t)).2 i) (2 ^ j),
      ← Nat.div_add_mod ((gridHole m (x t')).2 i) (2 ^ j), h1, h2]

lemma open_card (hm : 1 ≤ m) (hx : Admissible S x) (n : ℕ) :
    (Finset.univ.filter (isOpen (fun t => gridHole m (x t)) n)).card ≤
      (∏ i, (S i).card) * m ^ p := by
  have hbox : (Fintype.piFinset S ×ˢ Fintype.piFinset (fun _ : Fin p => Finset.range m)).card =
      (∏ i, (S i).card) * m ^ p := by
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    simp
  rw [← hbox]
  apply Finset.card_le_card_of_injOn (fun t => gridHole m (x t))
  · intro s _
    simp only [Finset.coe_product, Set.mem_prod, Fintype.coe_piFinset, Set.mem_pi,
      Set.mem_univ, Finset.mem_coe, Finset.mem_range, forall_const, gridHole]
    refine ⟨fun i => hx.1 s i, fun j => ?_⟩
    have := min_le_right ⌊(x s) (Sum.inr j) * m⌋₊ (m - 1)
    omega
  · intro s hs s' hs' hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hs hs'
    exact open_inj _ hs hs' hc

lemma image_card (J j : ℕ) (hj : j < J) (hx : Admissible S x) :
    (Finset.univ.image (fun t => lkey J j (gridHole m (x t)))).card ≤
      (∏ i, (S i).card) * ((m - 1) / 2 ^ j + 1) ^ p := by
  have hbox : (Fintype.piFinset S ×ˢ
      Fintype.piFinset (fun _ : Fin p => Finset.range ((m - 1) / 2 ^ j + 1))).card =
      (∏ i, (S i).card) * ((m - 1) / 2 ^ j + 1) ^ p := by
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    simp
  rw [← hbox]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hv
  unfold lkey gridHole
  rw [if_pos hj]
  simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun i => hx.1 t i, fun i => ?_⟩
  have := min_le_right ⌊(x t) (Sum.inr i) * m⌋₊ (m - 1)
  have := Nat.div_le_div_right (c := 2 ^ j) this
  omega

end GridCount

end C2Aux

-- ===== part 6 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

lemma design_facts (p q : ℕ) (hp : 2 ≤ p) (S : Fin q → Finset ℝ) (φ c : ℝ)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (hc : 1 < c) (T : ℕ) (hT2 : 2 ≤ T) (hTe : Even T)
    (x : Fin T → Cov q p) (hx : Admissible S x) (coin : Fin T → Bool) :
    let m := cellsPerAxis p c φ T
    let cell := fun t => gridHole m (x t)
    let w := PigeonholeDesign.Lower.assign (gridHole m) x coin
    (∀ t, t ∈ Finset.univ \ matched cell w ↔ isOpen cell (tau w) t ∨ tau w ≤ (t : ℕ)) ∧
    (∀ t, isOpen cell (tau w) t → w t = coin t) ∧
    tau w ≤ T ∧
    (T : ℝ) - tau w = |∑ t ∈ Finset.univ.filter (isOpen cell (tau w)), sg (coin t)| := by
  intro m cell w
  have hR : ∀ t, t ∈ Finset.univ \ matched cell w ↔ isOpen cell (tau w) t ∨ tau w ≤ (t : ℕ) := by
    intro t; rw [Finset.mem_sdiff]; simp only [Finset.mem_univ, true_and]
    exact not_matched_iff cell w t
  have hcoin : ∀ t, isOpen cell (tau w) t → w t = coin t := by
    intro t ht
    exact PigeonholeDesign.MultiDim.open_subject_own_coin T hT2 (gridHole m) x coin t ht.1 ht.2.1
  obtain ⟨_, _, hU⟩ := PigeonholeDesign.MultiDim.unmatched_imbalance p q hp S φ c hφ0 hφ1 hc T
    (by omega) hTe x hx coin
  have hunm : unmatched cell w = Finset.univ.filter (isOpen cell (tau w)) := by
    ext t
    simp only [unmatched, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hR t
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
    rw [this]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact h2
      · omega
    · intro h; exact ⟨open_lt cell h, Or.inl h⟩
  have hHdiff : ((H0 cell w : ℝ) - H1 cell w) =
      ∑ t ∈ Finset.univ.filter (isOpen cell (tau w)), sg (coin t) := by
    unfold H0 H1
    rw [imb_eq_sum, hunm]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [hcoin t ht]
  have hτT : tau w ≤ T := by
    have : (0 : ℤ) ≤ (T : ℤ) - tau w := by rw [← hU]; exact abs_nonneg _
    omega
  refine ⟨hR, hcoin, hτT, ?_⟩
  rw [← hHdiff]
  have : ((|(H0 cell w : ℤ) - H1 cell w| : ℤ) : ℝ) = (((T : ℤ) - tau w : ℤ) : ℝ) := by
    rw [hU]
  push_cast at this
  rw [this]

end C2Aux

-- ===== part 7 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

lemma sqrt_le_amgm (y c : ℝ) (hy : 0 ≤ y) (hc : 0 < c) : Real.sqrt y ≤ (y / c + c) / 2 := by
  have h1 := Real.sq_sqrt hy
  have h2 : 0 ≤ (Real.sqrt y - c) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_add' _ _ _ hc.ne', le_div_iff₀ hc] at *
  nlinarith

lemma log_one_add_le (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) :
    Real.log (1 + a) ≤ Real.log (1 + K) + a / (1 + K) := by
  have h1 : Real.log ((1 + a) / (1 + K)) ≤ (1 + a) / (1 + K) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h1
  have h2 : (1 + a) / (1 + K) - 1 ≤ a / (1 + K) := by
    rw [div_sub_one (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  linarith

lemma sum_sqrt_log {α : Type*} (V : Finset α) (a : α → ℝ) (ha : ∀ v ∈ V, 0 ≤ a v) (K N W : ℝ)
    (hK : 0 < K) (hN : (V.card : ℝ) ≤ N) (hsum : ∑ v ∈ V, a v ≤ W) (hWN : W ≤ N * (1 + K)) :
    ∑ v ∈ V, Real.sqrt (2 * K * Real.log (2 * (1 + a v))) ≤
      N * Real.sqrt (2 * K * (Real.log 2 + Real.log (1 + K) + 1)) := by
  set L' := Real.log 2 + Real.log (1 + K) + 1 with hL'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1K : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  have hL'pos : 0 < L' := by positivity
  set c := Real.sqrt (2 * K * L') with hcdef
  have hcpos : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = 2 * K * L' := Real.sq_sqrt (by positivity)
  have hy : ∀ v ∈ V, 0 ≤ 2 * K * Real.log (2 * (1 + a v)) := by
    intro v hv
    have : 0 ≤ Real.log (2 * (1 + a v)) := Real.log_nonneg (by linarith [ha v hv])
    positivity
  have hlog : ∀ v ∈ V, Real.log (2 * (1 + a v)) ≤
      Real.log 2 + Real.log (1 + K) + a v / (1 + K) := by
    intro v hv
    rw [Real.log_mul (by norm_num) (by linarith [ha v hv])]
    linarith [log_one_add_le (a v) K (ha v hv) hK.le]
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN
  have hsumy : ∑ v ∈ V, 2 * K * Real.log (2 * (1 + a v)) ≤ N * c ^ 2 := by
    calc ∑ v ∈ V, 2 * K * Real.log (2 * (1 + a v))
        ≤ ∑ v ∈ V, 2 * K * (Real.log 2 + Real.log (1 + K) + a v / (1 + K)) :=
          Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (hlog v hv) (by positivity))
      _ = 2 * K * (V.card * (Real.log 2 + Real.log (1 + K)) + (∑ v ∈ V, a v) / (1 + K)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_div]
      _ ≤ 2 * K * (N * (Real.log 2 + Real.log (1 + K)) + N) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hN (by positivity)
          · rw [div_le_iff₀ (by positivity)]; linarith
      _ = N * c ^ 2 := by rw [hc2, hL']; ring
  calc ∑ v ∈ V, Real.sqrt (2 * K * Real.log (2 * (1 + a v)))
      ≤ ∑ v ∈ V, ((2 * K * Real.log (2 * (1 + a v))) / c + c) / 2 :=
        Finset.sum_le_sum (fun v hv => sqrt_le_amgm _ c (hy v hv) hcpos)
    _ = ((∑ v ∈ V, 2 * K * Real.log (2 * (1 + a v))) / c + V.card * c) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ ((N * c ^ 2) / c + N * c) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply add_le_add
        · exact div_le_div_of_nonneg_right hsumy hcpos.le
        · exact mul_le_mul_of_nonneg_right hN hcpos.le
    _ = N * c := by field_simp; ring

end C2Aux

-- ===== part 8 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

lemma avg_combine {C κ : Type*} [Fintype C] (N : ℝ) (hN : 0 < N) (hcard : (Fintype.card C : ℝ) = N)
    (d f : C → ℝ) (J : ℕ) (V : ℕ → Finset κ) (g : ℕ → κ → C → ℝ) (δ : ℕ → ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (W Bf : ℝ) (Bg : ℕ → ℝ)
    (hd : ∀ c, d c ≤ (δ 0 * (W + f c) + ∑ j ∈ Finset.range J, δ (j + 1) *
      (∑ v ∈ V j, g j v c + f c)) / 2)
    (hf : (∑ c, f c) / N ≤ Bf) (hg : ∀ j ∈ Finset.range J, ∑ v ∈ V j, (∑ c, g j v c) / N ≤ Bg j) :
    (∑ c, d c) / N ≤ (δ 0 * (W + Bf) + ∑ j ∈ Finset.range J, δ (j + 1) * (Bg j + Bf)) / 2 := by
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hd c)
  have heq : (∑ c, (δ 0 * (W + f c) + ∑ j ∈ Finset.range J, δ (j + 1) *
      (∑ v ∈ V j, g j v c + f c)) / 2) / N =
      (δ 0 * (W + (∑ c, f c) / N) + ∑ j ∈ Finset.range J, δ (j + 1) *
        (∑ v ∈ V j, (∑ c, g j v c) / N + (∑ c, f c) / N)) / 2 := by
    rw [← Finset.sum_div, div_right_comm]
    congr 1
    rw [Finset.sum_add_distrib, add_div]
    congr 1
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
      field_simp
    · rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.mul_sum, mul_div_assoc]
      congr 1
      rw [Finset.sum_add_distrib, add_div, Finset.sum_comm, Finset.sum_div]
  calc (∑ c, d c) / N ≤ (∑ c, (δ 0 * (W + f c) + ∑ j ∈ Finset.range J, δ (j + 1) *
      (∑ v ∈ V j, g j v c + f c)) / 2) / N := div_le_div_of_nonneg_right hsum hN.le
    _ = _ := heq
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (by linarith) (hδ 0)
      · apply Finset.sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_left (add_le_add (hg j hj) hf) (hδ _)

end C2Aux

-- ===== part 9 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

/-- level diameters -/
noncomputable def dl (m p q J : ℕ) (j : ℕ) : ℝ :=
  if j < J then Real.sqrt p * 2 ^ j / m else Real.sqrt (q + p)

lemma dl_nonneg (m p q J j : ℕ) : 0 ≤ dl m p q J j := by
  unfold dl; split_ifs <;> positivity

lemma cells_pos (p : ℕ) (c φ : ℝ) (hc : 1 < c) (T : ℕ) (hT : 1 ≤ T) : 1 ≤ cellsPerAxis p c φ T := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hcpos : (0 : ℝ) < c := by linarith
  have hpos : 0 < c ^ (-(1 : ℝ) / p) * (T : ℝ) ^ φ := by positivity
  exact Nat.ceil_pos.2 hpos

theorem explicit_bound (p q : ℕ) (hp : 2 ≤ p) (S : Fin q → Finset ℝ)
    (hS : ∀ i, (S i : Set ℝ) ⊆ Set.Icc 0 1) (φ c : ℝ) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hc : 1 < c)
    (T : ℕ) (hT2 : 2 ≤ T) (hTe : Even T) (x : Fin T → Cov q p) (hx : Admissible S x)
    (m : ℕ) (hm : m = cellsPerAxis p c φ T) :
    (∑ coin : Fin T → Bool, discrepancyOn x (PigeonholeDesign.Lower.assign (gridHole m) x coin)
        (Finset.univ \ matched (fun t => gridHole m (x t))
          (PigeonholeDesign.Lower.assign (gridHole m) x coin))) / 2 ^ T ≤
    (dl m p q (Nat.log 2 m + 1) 0 *
        (((∏ i, (S i).card) * m ^ p : ℕ) + Real.sqrt (2 * ((∏ i, (S i).card) * m ^ p : ℕ) *
          Real.log (2 * (1 + ((∏ i, (S i).card) * m ^ p : ℕ))))) +
      ∑ j ∈ Finset.range (Nat.log 2 m + 1), dl m p q (Nat.log 2 m + 1) (j + 1) *
        ((((∏ i, (S i).card) * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ) *
            Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
              Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1)) +
          Real.sqrt (2 * ((∏ i, (S i).card) * m ^ p : ℕ) *
            Real.log (2 * (1 + ((∏ i, (S i).card) * m ^ p : ℕ)))))) / 2 := by
  have hm1 : 1 ≤ m := hm ▸ cells_pos p c φ hc T (by omega)
  set J := Nat.log 2 m + 1 with hJ
  set Wn : ℕ := (∏ i, (S i).card) * m ^ p with hWn
  set cell : Fin T → (Fin q → ℝ) × (Fin p → ℕ) := fun t => gridHole m (x t) with hcell
  set key : ℕ → Fin T → (Fin q → ℝ) × (Fin p → ℕ) := fun j t => lkey J j (cell t) with hkey
  set τc : (Fin T → Bool) → ℕ := fun coin => tau (PigeonholeDesign.Lower.assign (gridHole m) x coin)
    with hτc
  have hcont : ∀ t i, x t (Sum.inr i) ∈ Set.Icc (0 : ℝ) 1 := fun t i => hx.2 t i
  -- design facts for each coin
  have hfacts := fun coin => design_facts p q hp S φ c hφ0 hφ1 hc T hT2 hTe x hx coin
  rw [← hm] at hfacts
  -- window: T - Wn ≤ τ
  have hwin : ∀ coin, T - Wn ≤ τc coin ∧ τc coin ≤ T := by
    intro coin
    obtain ⟨_, _, h3, h4⟩ := hfacts coin
    refine ⟨?_, h3⟩
    have h5 := abs_sum_sg_le coin (Finset.univ.filter (isOpen cell (τc coin)))
    have h6 := open_card S m x hm1 hx (τc coin)
    have : (T : ℝ) - τc coin ≤ Wn := by
      rw [h4]; refine h5.trans ?_; exact_mod_cast h6
    have : T ≤ τc coin + Wn := by
      have : (T : ℝ) ≤ τc coin + Wn := by linarith
      exact_mod_cast this
    omega
  -- per-coin bound
  have hpc : ∀ coin : Fin T → Bool,
      discrepancyOn x (PigeonholeDesign.Lower.assign (gridHole m) x coin)
        (Finset.univ \ matched cell (PigeonholeDesign.Lower.assign (gridHole m) x coin)) ≤
      (dl m p q J 0 * ((Wn : ℝ) + |∑ t ∈ Finset.univ.filter (isOpen cell (τc coin)), sg (coin t)|) +
        ∑ j ∈ Finset.range J, dl m p q J (j + 1) *
          (∑ v ∈ Finset.univ.image (key j),
              |∑ t ∈ Finset.univ.filter (fun t => key j t = v ∧ isOpen cell (τc coin) t),
                sg (coin t)| +
            |∑ t ∈ Finset.univ.filter (isOpen cell (τc coin)), sg (coin t)|)) / 2 := by
    intro coin
    obtain ⟨h1, h2, h3, h4⟩ := hfacts coin
    refine per_coin x cell _ coin _ (τc coin) h3 J key (dl m p q J)
      (fun j t s h => lkey_nest J j _ _ h) (fun t s => by simp [key, lkey]) ?_
      (dl_nonneg m p q J) h1 h2 (Wn : ℝ) (by exact_mod_cast open_card S m x hm1 hx _) h4
    intro j t s hk
    unfold dl
    split_ifs with hj
    · exact lkey_dist hm1 J j hj (x t) (x s) (hcont t) (hcont s) hk
    · exact all_dist S hS (x t) (x s) (hx.1 t) (hx.1 s) (hcont t) (hcont s)
  -- averaging
  have hN : (0 : ℝ) < 2 ^ T := by positivity
  have hcardC : (Fintype.card (Fin T → Bool) : ℝ) = 2 ^ T := by simp
  set fF : (Fin T → Bool) → ℝ := fun coin =>
    |∑ t ∈ Finset.univ.filter (isOpen cell (τc coin)), sg (coin t)| with hfF
  set gF : ℕ → (Fin q → ℝ) × (Fin p → ℕ) → (Fin T → Bool) → ℝ := fun j v coin =>
    |∑ t ∈ Finset.univ.filter (fun t => key j t = v ∧ isOpen cell (τc coin) t), sg (coin t)|
    with hgF
  set dF : (Fin T → Bool) → ℝ := fun coin =>
    discrepancyOn x (PigeonholeDesign.Lower.assign (gridHole m) x coin)
        (Finset.univ \ matched cell (PigeonholeDesign.Lower.assign (gridHole m) x coin)) with hdF
  have hcnt : ((Finset.univ.filter (fun t : Fin T => T - Wn ≤ (t : ℕ) ∧ (t : ℕ) < T)).card : ℝ)
      ≤ (Wn : ℝ) := by
    have h1 : (Finset.univ.filter (fun t : Fin T => T - Wn ≤ (t : ℕ) ∧ (t : ℕ) < T)) =
        Finset.univ.filter (fun t : Fin T => T - Wn ≤ (t : ℕ)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, t.2⟩⟩
    rw [h1, card_ge _ (Nat.sub_le _ _)]
    exact_mod_cast (show T - (T - Wn) ≤ Wn by omega)
  have hglob : (∑ coin, fF coin) / 2 ^ T ≤ Real.sqrt (2 * (Wn : ℝ) * Real.log (2 * (1 + Wn))) := by
    have := avg_block cell Finset.univ (fun _ _ _ _ => Finset.mem_univ _) τc (T - Wn) hwin Wn
      (fun n => by
        have h := open_card S m x hm1 hx n
        refine le_trans (le_of_eq ?_) h
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Iff.rfl)
    have hfe : ∀ coin : Fin T → Bool,
        Finset.univ.filter (fun t => t ∈ Finset.univ ∧ isOpen cell (τc coin) t) =
        Finset.univ.filter (isOpen cell (τc coin)) := by
      intro coin; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfe2 : (∑ coin : Fin T → Bool,
        |∑ t ∈ Finset.univ.filter (fun t => t ∈ Finset.univ ∧ isOpen cell (τc coin) t),
          sg (coin t)|) = ∑ coin, fF coin := by
      apply Finset.sum_congr rfl; intro coin _; rw [hfe coin]
    rw [hfe2] at this
    have hW0 : (0 : ℝ) ≤ (Wn : ℝ) := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ ((Finset.univ.filter
        (fun t : Fin T => T - Wn ≤ (t : ℕ) ∧ (t : ℕ) < T)).card : ℝ) := Nat.cast_nonneg _
    have hlog : Real.log (2 * (1 + ((Finset.univ.filter
        (fun t : Fin T => T - Wn ≤ (t : ℕ) ∧ (t : ℕ) < T)).card : ℝ))) ≤
        Real.log (2 * (1 + (Wn : ℝ))) :=
      Real.log_le_log (by linarith) (by linarith)
    have hsq : Real.sqrt (2 * (Wn : ℝ) * Real.log (2 * (1 + ((Finset.univ.filter
        (fun t : Fin T => T - Wn ≤ (t : ℕ) ∧ (t : ℕ) < T)).card : ℝ)))) ≤
        Real.sqrt (2 * (Wn : ℝ) * Real.log (2 * (1 + (Wn : ℝ)))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog (by linarith))
    exact le_trans this hsq
  have hlev : ∀ j ∈ Finset.range J, ∑ v ∈ Finset.univ.image (key j), (∑ coin, gF j v coin) / 2 ^ T ≤
      (((∏ i, (S i).card) * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ) *
            Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
              Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1)) := by
    intro j hjJ
    have hj : j < J := Finset.mem_range.1 hjJ
    -- per-block averages
    have hblk : ∀ v, (∑ coin, gF j v coin) / 2 ^ T ≤
        Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * Real.log (2 * (1 +
          ((((Finset.univ.filter (fun t => key j t = v)).filter
            (fun t : Fin T => T - Wn ≤ (t : ℕ) ∧ (t : ℕ) < T)).card : ℕ) : ℝ)))) := by
      intro v
      have hG : ∀ s t, t ∈ Finset.univ.filter (fun t => key j t = v) → cell s = cell t →
          s ∈ Finset.univ.filter (fun t => key j t = v) := by
        intro s t ht hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [← ht]; simp only [key, hc]
      have := avg_block cell (Finset.univ.filter (fun t => key j t = v)) hG τc (T - Wn) hwin
        ((2 ^ j) ^ p) (fun n => open_block_card m x hm1 J j hj v n)
      refine le_trans (le_of_eq ?_) this
      congr 1
      apply Finset.sum_congr rfl; intro coin _
      simp only [gF]
      congr 2
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine (Finset.sum_le_sum (fun v _ => hblk v)).trans ?_
    have hK : (0 : ℝ) < (((2 ^ j) ^ p : ℕ) : ℝ) := by positivity
    apply sum_sqrt_log _ _ (fun _ _ => Nat.cast_nonneg _) _ _ (Wn : ℝ) hK
    · exact_mod_cast image_card S m x J j hj hx
    · -- the window counts sum to at most Wn
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun t : Fin T => T - Wn ≤ (t : ℕ) ∧ (t : ℕ) < T))
        (t := Finset.univ.image (key j)) (f := key j)
        (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hc2 : ∑ v ∈ Finset.univ.image (key j), ((((Finset.univ.filter (fun t => key j t = v)).filter
            (fun t : Fin T => T - Wn ≤ (t : ℕ) ∧ (t : ℕ) < T)).card : ℕ) : ℝ) =
          ((Finset.univ.filter (fun t : Fin T => T - Wn ≤ (t : ℕ) ∧ (t : ℕ) < T)).card : ℝ) := by
        rw [hfib]; push_cast
        apply Finset.sum_congr rfl; intro v _
        congr 2; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hc2]; exact hcnt
    · -- Wn ≤ N (1 + K)
      have hmj : m ≤ ((m - 1) / 2 ^ j + 1) * 2 ^ j := by
        have e := Nat.div_add_mod (m - 1) (2 ^ j)
        have e2 := Nat.mod_lt (m - 1) (show 0 < 2 ^ j by positivity)
        rw [add_mul, one_mul, mul_comm]; omega
      have hmp : m ^ p ≤ ((m - 1) / 2 ^ j + 1) ^ p * (2 ^ j) ^ p := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hmj p
      have hnat : Wn ≤ (∏ i, (S i).card) * ((m - 1) / 2 ^ j + 1) ^ p * (1 + (2 ^ j) ^ p) := by
        rw [hWn, mul_assoc]
        apply Nat.mul_le_mul_left
        calc m ^ p ≤ ((m - 1) / 2 ^ j + 1) ^ p * (2 ^ j) ^ p := hmp
          _ ≤ ((m - 1) / 2 ^ j + 1) ^ p * (1 + (2 ^ j) ^ p) := by
            apply Nat.mul_le_mul_left; omega
      have : ((Wn : ℕ) : ℝ) ≤ (((∏ i, (S i).card) * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ) *
          (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) := by
        exact_mod_cast hnat
      exact this
  have := avg_combine (2 ^ T) hN hcardC dF fF J (fun j => Finset.univ.image (key j)) gF
    (dl m p q J) (dl_nonneg m p q J) (Wn : ℝ) _ _ hpc hglob hlev
  exact this

end C2Aux

-- ===== part 10 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

lemma two_pow_log_le (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.log 2 m ≤ m :=
  Nat.pow_log_le_self 2 (by omega)

lemma lt_two_pow_log (m : ℕ) : m < 2 ^ (Nat.log 2 m + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) m

/-- sum of the level diameters -/
lemma sum_dl_le (m p q : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (Nat.log 2 m + 1), dl m p q (Nat.log 2 m + 1) (j + 1) ≤
      2 * Real.sqrt p + Real.sqrt (q + p) := by
  set ℓ := Nat.log 2 m with hℓ
  rw [Finset.sum_range_succ]
  have htop : dl m p q (ℓ + 1) (ℓ + 1) = Real.sqrt (q + p) := by
    unfold dl; rw [if_neg (lt_irrefl _)]
  rw [htop]
  have hlow : ∀ j ∈ Finset.range ℓ, dl m p q (ℓ + 1) (j + 1) = Real.sqrt p * 2 ^ (j + 1) / m := by
    intro j hj
    unfold dl; rw [if_pos (by simp at hj; omega)]
  rw [Finset.sum_congr rfl hlow]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hgeom : ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ (j + 1) ≤ 2 * m := by
    have : ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ (j + 1) = 2 * (2 ^ ℓ - 1) := by
      have e : ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ (j + 1) = 2 * ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [e, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
    rw [this]
    have : ((2 ^ ℓ : ℕ) : ℝ) ≤ m := by exact_mod_cast two_pow_log_le m hm
    push_cast at this; linarith
  have : ∑ j ∈ Finset.range ℓ, Real.sqrt p * 2 ^ (j + 1) / m =
      Real.sqrt p / m * ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ (j + 1) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [this]
  have h2 : Real.sqrt p / m * ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ (j + 1) ≤ Real.sqrt p / m * (2 * m) :=
    mul_le_mul_of_nonneg_left hgeom (by positivity)
  have h3 : Real.sqrt p / m * (2 * m) = 2 * Real.sqrt p := by field_simp
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith

lemma Lj_le (j p : ℕ) :
    Real.log 2 + Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1 ≤ j * p + 3 := by
  have h1 := log_two_le_one
  have h2 : Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) ≤ j * p + 1 := by
    have hK : (1 : ℝ) ≤ (((2 ^ j) ^ p : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by positivity)
    have : 1 + (((2 ^ j) ^ p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j * p + 1) := by
      push_cast at hK ⊢; rw [pow_succ, pow_mul]; linarith
    calc Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) ≤ Real.log ((2 : ℝ) ^ (j * p + 1)) :=
          Real.log_le_log (by linarith) this
      _ = (j * p + 1 : ℕ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (j * p + 1 : ℕ) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = j * p + 1 := by push_cast; ring
  linarith

/-- the bound on a low level term (`2^j ≤ m`) -/
lemma low_term (m p q D J j : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (hjJ : j + 1 < J) (hjm : 2 ^ j ≤ m) :
    dl m p q J (j + 1) * ((((D * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ)) *
      Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
        Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1))) ≤
    2 * Real.sqrt p * D * 2 ^ p * (m : ℝ) ^ (p - 1) *
      ((2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / Real.sqrt ((2 ^ j) ^ p)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have h2jm : (2 : ℝ) ^ j ≤ m := by exact_mod_cast hjm
  set sj := Real.sqrt (((2 : ℝ) ^ j) ^ p) with hsj
  have hsjpos : 0 < sj := Real.sqrt_pos.2 (by positivity)
  have hsj2 : sj ^ 2 = ((2 : ℝ) ^ j) ^ p := Real.sq_sqrt (by positivity)
  unfold dl; rw [if_pos hjJ]
  -- N_j
  have hN : (((D * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ)) ≤ D * 2 ^ p * (m : ℝ) ^ p / sj ^ 2 := by
    rw [hsj2]
    have hq : (((m - 1) / 2 ^ j : ℕ) : ℝ) ≤ m / 2 ^ j := by
      refine (Nat.cast_div_le).trans ?_
      push_cast
      apply div_le_div_of_nonneg_right _ h2j.le
      have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      exact this
    have hq2 : (((m - 1) / 2 ^ j : ℕ) : ℝ) + 1 ≤ 2 * m / 2 ^ j := by
      have : (1 : ℝ) ≤ m / 2 ^ j := by rw [le_div_iff₀ h2j]; linarith
      have e : 2 * (m : ℝ) / 2 ^ j = m / 2 ^ j + m / 2 ^ j := by ring
      linarith
    push_cast
    calc (D : ℝ) * ((((m - 1) / 2 ^ j : ℕ) : ℝ) + 1) ^ p ≤ D * (2 * m / 2 ^ j) ^ p := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact pow_le_pow_left₀ (by positivity) hq2 p
      _ = D * 2 ^ p * (m : ℝ) ^ p / ((2 : ℝ) ^ j) ^ p := by rw [div_pow, mul_pow]; ring
  -- Q_j
  have hQ : Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
        Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1)) ≤ sj * Real.sqrt (2 * (j * p + 3)) := by
    rw [hsj, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have := Lj_le j p
    push_cast at this ⊢
    have hK : (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ p := by positivity
    nlinarith
  have hQ0 : 0 ≤ Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
        Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1)) := Real.sqrt_nonneg _
  have hmp : (m : ℝ) ^ p = m * (m : ℝ) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
  calc Real.sqrt p * 2 ^ (j + 1) / m * ((((D * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ)) *
      Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
        Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1)))
      ≤ Real.sqrt p * 2 ^ (j + 1) / m * ((D * 2 ^ p * (m : ℝ) ^ p / sj ^ 2) *
          (sj * Real.sqrt (2 * (j * p + 3)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hN hQ hQ0 (by positivity)
    _ = 2 * Real.sqrt p * D * 2 ^ p * (m : ℝ) ^ (p - 1) *
      ((2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / sj) := by
        rw [hmp]; field_simp; ring

lemma top_term (m p q D : ℕ) (hm : 1 ≤ m) :
    dl m p q (Nat.log 2 m + 1) (Nat.log 2 m + 1) *
      ((((D * ((m - 1) / 2 ^ Nat.log 2 m + 1) ^ p : ℕ) : ℝ)) *
      Real.sqrt (2 * (((2 ^ Nat.log 2 m) ^ p : ℕ) : ℝ) * (Real.log 2 +
        Real.log (1 + (((2 ^ Nat.log 2 m) ^ p : ℕ) : ℝ)) + 1))) ≤
    Real.sqrt (q + p) * D * 2 ^ p * Real.sqrt (2 * (m : ℝ) ^ p * (Nat.log 2 m * p + 3)) := by
  set ℓ := Nat.log 2 m with hℓ
  unfold dl; rw [if_neg (lt_irrefl _)]
  have hdiv : (m - 1) / 2 ^ ℓ ≤ 1 := by
    have h1 := lt_two_pow_log m
    rw [← hℓ, pow_succ] at h1
    have : m - 1 < 2 * 2 ^ ℓ := by omega
    have := (Nat.div_lt_iff_lt_mul (show 0 < 2 ^ ℓ by positivity)).2 (by linarith : m - 1 < 2 * 2 ^ ℓ)
    omega
  have hN : (((D * ((m - 1) / 2 ^ ℓ + 1) ^ p : ℕ) : ℝ)) ≤ D * 2 ^ p := by
    have : D * ((m - 1) / 2 ^ ℓ + 1) ^ p ≤ D * 2 ^ p :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) p)
    exact_mod_cast this
  have hK : (((2 ^ ℓ) ^ p : ℕ) : ℝ) ≤ (m : ℝ) ^ p := by
    exact_mod_cast Nat.pow_le_pow_left (two_pow_log_le m hm) p
  have hQ : Real.sqrt (2 * (((2 ^ ℓ) ^ p : ℕ) : ℝ) * (Real.log 2 +
        Real.log (1 + (((2 ^ ℓ) ^ p : ℕ) : ℝ)) + 1)) ≤
      Real.sqrt (2 * (m : ℝ) ^ p * (ℓ * p + 3)) := by
    apply Real.sqrt_le_sqrt
    have h1 := Lj_le ℓ p
    have h0 : 0 ≤ Real.log 2 + Real.log (1 + (((2 ^ ℓ) ^ p : ℕ) : ℝ)) + 1 := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 1 + (((2 ^ ℓ) ^ p : ℕ) : ℝ) by
        have : (0:ℝ) ≤ (((2 ^ ℓ) ^ p : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
      linarith
    have hK0 : (0 : ℝ) ≤ (((2 ^ ℓ) ^ p : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 2 * (((2 ^ ℓ) ^ p : ℕ) : ℝ) * (Real.log 2 + Real.log (1 + (((2 ^ ℓ) ^ p : ℕ) : ℝ)) + 1)
        ≤ 2 * (m : ℝ) ^ p * (Real.log 2 + Real.log (1 + (((2 ^ ℓ) ^ p : ℕ) : ℝ)) + 1) := by
          apply mul_le_mul_of_nonneg_right _ h0; linarith
      _ ≤ 2 * (m : ℝ) ^ p * (ℓ * p + 3) := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)
  calc Real.sqrt (q + p) * ((((D * ((m - 1) / 2 ^ ℓ + 1) ^ p : ℕ) : ℝ)) *
      Real.sqrt (2 * (((2 ^ ℓ) ^ p : ℕ) : ℝ) * (Real.log 2 +
        Real.log (1 + (((2 ^ ℓ) ^ p : ℕ) : ℝ)) + 1)))
      ≤ Real.sqrt (q + p) * ((D * 2 ^ p) * Real.sqrt (2 * (m : ℝ) ^ p * (ℓ * p + 3))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact mul_le_mul hN hQ (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- the explicit right-hand side split into its pieces -/
lemma rhs_split (m p q D : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (dl m p q (Nat.log 2 m + 1) 0 *
        (((D * m ^ p : ℕ) : ℝ) + Real.sqrt (2 * ((D * m ^ p : ℕ) : ℝ) *
          Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ))))) +
      ∑ j ∈ Finset.range (Nat.log 2 m + 1), dl m p q (Nat.log 2 m + 1) (j + 1) *
        ((((D * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ)) *
            Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
              Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1)) +
          Real.sqrt (2 * ((D * m ^ p : ℕ) : ℝ) *
            Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ)))))) / 2 ≤
    (Real.sqrt p / m * (((D * m ^ p : ℕ) : ℝ) + Real.sqrt (2 * ((D * m ^ p : ℕ) : ℝ) *
          Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ))))) +
      (2 * Real.sqrt p + Real.sqrt (q + p)) * Real.sqrt (2 * ((D * m ^ p : ℕ) : ℝ) *
          Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ)))) +
      ∑ j ∈ Finset.range (Nat.log 2 m), 2 * Real.sqrt p * D * 2 ^ p * (m : ℝ) ^ (p - 1) *
        ((2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / Real.sqrt ((2 ^ j) ^ p)) +
      Real.sqrt (q + p) * D * 2 ^ p * Real.sqrt (2 * (m : ℝ) ^ p * (Nat.log 2 m * p + 3))) / 2 := by
  set ℓ := Nat.log 2 m with hℓ
  set B := Real.sqrt (2 * ((D * m ^ p : ℕ) : ℝ) * Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ))))
  have hd0 : dl m p q (ℓ + 1) 0 = Real.sqrt p / m := by
    unfold dl; rw [if_pos (by omega)]; simp
  rw [hd0]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hsplit : ∑ j ∈ Finset.range (ℓ + 1), dl m p q (ℓ + 1) (j + 1) *
        ((((D * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ)) *
            Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
              Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1)) + B) =
      ∑ j ∈ Finset.range ℓ, dl m p q (ℓ + 1) (j + 1) *
        ((((D * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ)) *
            Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
              Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1))) +
      dl m p q (ℓ + 1) (ℓ + 1) *
        ((((D * ((m - 1) / 2 ^ ℓ + 1) ^ p : ℕ) : ℝ)) *
            Real.sqrt (2 * (((2 ^ ℓ) ^ p : ℕ) : ℝ) * (Real.log 2 +
              Real.log (1 + (((2 ^ ℓ) ^ p : ℕ) : ℝ)) + 1))) +
      (∑ j ∈ Finset.range (ℓ + 1), dl m p q (ℓ + 1) (j + 1)) * B := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_range_succ]
  rw [hsplit]
  have hlow : ∑ j ∈ Finset.range ℓ, dl m p q (ℓ + 1) (j + 1) *
        ((((D * ((m - 1) / 2 ^ j + 1) ^ p : ℕ) : ℝ)) *
            Real.sqrt (2 * (((2 ^ j) ^ p : ℕ) : ℝ) * (Real.log 2 +
              Real.log (1 + (((2 ^ j) ^ p : ℕ) : ℝ)) + 1))) ≤
      ∑ j ∈ Finset.range ℓ, 2 * Real.sqrt p * D * 2 ^ p * (m : ℝ) ^ (p - 1) *
        ((2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / Real.sqrt ((2 ^ j) ^ p)) := by
    apply Finset.sum_le_sum; intro j hj
    simp only [Finset.mem_range] at hj
    exact low_term m p q D (ℓ + 1) j hp hm (by omega)
      ((Nat.pow_le_pow_right (by norm_num) hj.le).trans (two_pow_log_le m hm))
  have htop := top_term m p q D hm
  have hsd := sum_dl_le m p q hm
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have : (∑ j ∈ Finset.range (ℓ + 1), dl m p q (ℓ + 1) (j + 1)) * B ≤
      (2 * Real.sqrt p + Real.sqrt (q + p)) * B := mul_le_mul_of_nonneg_right hsd hB
  linarith

end C2Aux

-- ===== part 11 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

lemma sum_geom34 (n : ℕ) : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (3 / 4 : ℝ) ^ j ≤ 16 := by
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * (3 / 4 : ℝ) ^ k) ((3 / 4) / (1 - 3 / 4) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have h2 : HasSum (fun k : ℕ => (3 / 4 : ℝ) ^ k) (1 - 3 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h3 := h1.add h2
  have h4 : (3 / 4 : ℝ) / (1 - 3 / 4) ^ 2 + (1 - 3 / 4)⁻¹ = 16 := by norm_num
  rw [h4] at h3
  have := sum_le_hasSum (Finset.range n) (fun i _ => by positivity) h3
  refine le_trans (le_of_eq ?_) this
  apply Finset.sum_congr rfl; intro j _; ring

lemma F_le_p3 (p j : ℕ) (hp : 3 ≤ p) :
    (2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / Real.sqrt ((2 ^ j) ^ p) ≤
      Real.sqrt (2 * (p + 3)) * (((j : ℝ) + 1) * (3 / 4) ^ j) := by
  have hs : (2 : ℝ) ^ j * (4 / 3) ^ j ≤ Real.sqrt ((2 ^ j) ^ p) := by
    apply Real.le_sqrt_of_sq_le
    calc ((2 : ℝ) ^ j * (4 / 3) ^ j) ^ 2 = (64 / 9 : ℝ) ^ j := by
          rw [← mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
      _ ≤ (8 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      _ = ((2 : ℝ) ^ j) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ ((2 : ℝ) ^ j) ^ p := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hp
  have hpos : 0 < (2 : ℝ) ^ j * (4 / 3) ^ j := by positivity
  have hsq : Real.sqrt (2 * (j * p + 3)) ≤ Real.sqrt (2 * (p + 3)) * ((j : ℝ) + 1) := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ (j : ℝ) + 1 by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [mul_nonneg hj (by linarith : (0:ℝ) ≤ p), sq_nonneg (j:ℝ),
      mul_nonneg (sq_nonneg (j:ℝ)) (by linarith : (0:ℝ) ≤ p)]
  calc (2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / Real.sqrt ((2 ^ j) ^ p)
      ≤ (2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / ((2 : ℝ) ^ j * (4 / 3) ^ j) :=
        div_le_div_of_nonneg_left (by positivity) hpos hs
    _ = Real.sqrt (2 * (j * p + 3)) * (3 / 4) ^ j := by
        field_simp; rw [← mul_pow]; norm_num
    _ ≤ Real.sqrt (2 * (p + 3)) * ((j : ℝ) + 1) * (3 / 4) ^ j :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by ring

lemma B_le_p3 (m p D : ℕ) (hp : 3 ≤ p) (hm : 1 ≤ m) :
    Real.sqrt (2 * ((D * m ^ p : ℕ) : ℝ) * Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ)))) ≤
      Real.sqrt (2 * D * (Real.log (2 * (1 + D)) + p)) * (m : ℝ) ^ (p - 1) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp1 : (1 : ℝ) ≤ (m : ℝ) ^ p := one_le_pow₀ hm1
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log (2 * (1 + (D : ℝ))) := Real.log_nonneg (by linarith)
  have hlogm : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog : Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ))) ≤ (Real.log (2 * (1 + D)) + p) * m := by
    push_cast
    have : 2 * (1 + (D : ℝ) * (m : ℝ) ^ p) ≤ 2 * (1 + D) * (m : ℝ) ^ p := by nlinarith
    calc Real.log (2 * (1 + (D : ℝ) * (m : ℝ) ^ p)) ≤ Real.log (2 * (1 + D) * (m : ℝ) ^ p) :=
          Real.log_le_log (by positivity) this
      _ = Real.log (2 * (1 + D)) + p * Real.log m := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ Real.log (2 * (1 + D)) * m + p * m := by
          have := mul_le_mul_of_nonneg_left hlogm (Nat.cast_nonneg p)
          nlinarith
      _ = _ := by ring
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ (m : ℝ) ^ (p - 1) by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hpow : (m : ℝ) ^ p * m ≤ ((m : ℝ) ^ (p - 1)) ^ 2 := by
    rw [← pow_succ, ← pow_mul]; exact pow_le_pow_right₀ hm1 (by omega)
  calc 2 * ((D * m ^ p : ℕ) : ℝ) * Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ)))
      ≤ 2 * ((D * m ^ p : ℕ) : ℝ) * ((Real.log (2 * (1 + D)) + p) * m) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2 * D * (Real.log (2 * (1 + D)) + p) * ((m : ℝ) ^ p * m) := by push_cast; ring
    _ ≤ 2 * D * (Real.log (2 * (1 + D)) + p) * ((m : ℝ) ^ (p - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

lemma top_le_p3 (m p : ℕ) (hp : 3 ≤ p) (hm : 1 ≤ m) :
    Real.sqrt (2 * (m : ℝ) ^ p * (Nat.log 2 m * p + 3)) ≤
      Real.sqrt (2 * (p + 3)) * (m : ℝ) ^ (p - 1) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : ((Nat.log 2 m : ℕ) : ℝ) + 1 ≤ m := by
    have h1 : Nat.log 2 m < 2 ^ Nat.log 2 m := Nat.lt_two_pow_self
    have h2 := two_pow_log_le m hm
    exact_mod_cast (show Nat.log 2 m + 1 ≤ m by omega)
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ (m : ℝ) ^ (p - 1) by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hl0 : (0 : ℝ) ≤ (Nat.log 2 m : ℕ) := Nat.cast_nonneg _
  have h3 : ((Nat.log 2 m : ℕ) : ℝ) * p + 3 ≤ (p + 3) * m := by nlinarith
  have hpow : (m : ℝ) ^ p * m ≤ ((m : ℝ) ^ (p - 1)) ^ 2 := by
    rw [← pow_succ, ← pow_mul]; exact pow_le_pow_right₀ hm1 (by omega)
  calc 2 * (m : ℝ) ^ p * ((Nat.log 2 m : ℕ) * p + 3) ≤ 2 * (m : ℝ) ^ p * ((p + 3) * m) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * (p + 3) * ((m : ℝ) ^ p * m) := by ring
    _ ≤ 2 * (p + 3) * ((m : ℝ) ^ (p - 1)) ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- the case `p ≥ 3`: the explicit right-hand side is `O(m^{p-1})` -/
lemma bound_p3 (m p q D : ℕ) (hp : 3 ≤ p) (hm : 1 ≤ m) :
    (Real.sqrt p / m * (((D * m ^ p : ℕ) : ℝ) + Real.sqrt (2 * ((D * m ^ p : ℕ) : ℝ) *
          Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ))))) +
      (2 * Real.sqrt p + Real.sqrt (q + p)) * Real.sqrt (2 * ((D * m ^ p : ℕ) : ℝ) *
          Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ)))) +
      ∑ j ∈ Finset.range (Nat.log 2 m), 2 * Real.sqrt p * D * 2 ^ p * (m : ℝ) ^ (p - 1) *
        ((2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / Real.sqrt ((2 ^ j) ^ p)) +
      Real.sqrt (q + p) * D * 2 ^ p * Real.sqrt (2 * (m : ℝ) ^ p * (Nat.log 2 m * p + 3))) / 2 ≤
    ((Real.sqrt p * D + (3 * Real.sqrt p + Real.sqrt (q + p)) *
        Real.sqrt (2 * D * (Real.log (2 * (1 + D)) + p)) +
      32 * Real.sqrt p * D * 2 ^ p * Real.sqrt (2 * (p + 3)) +
      Real.sqrt (q + p) * D * 2 ^ p * Real.sqrt (2 * (p + 3))) / 2) * (m : ℝ) ^ (p - 1) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  set B := Real.sqrt (2 * ((D * m ^ p : ℕ) : ℝ) * Real.log (2 * (1 + ((D * m ^ p : ℕ) : ℝ))))
  set Bc := Real.sqrt (2 * D * (Real.log (2 * (1 + D)) + p))
  set M := (m : ℝ) ^ (p - 1)
  have hM : 0 ≤ M := by positivity
  have hB := B_le_p3 m p D hp hm
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hmp : (m : ℝ) ^ p = m * M := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h1 : Real.sqrt p / m * (((D * m ^ p : ℕ) : ℝ) + B) ≤ Real.sqrt p * D * M + Real.sqrt p * B := by
    push_cast; rw [hmp, mul_add]
    have e : Real.sqrt p / m * (D * (m * M)) = Real.sqrt p * D * M := by field_simp
    rw [e]
    have : Real.sqrt p / m * B ≤ Real.sqrt p * B := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]
      have : 0 ≤ Real.sqrt p * B := by positivity
      nlinarith
    linarith
  have hsum : ∑ j ∈ Finset.range (Nat.log 2 m), 2 * Real.sqrt p * D * 2 ^ p * M *
        ((2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / Real.sqrt ((2 ^ j) ^ p)) ≤
      32 * Real.sqrt p * D * 2 ^ p * Real.sqrt (2 * (p + 3)) * M := by
    calc ∑ j ∈ Finset.range (Nat.log 2 m), 2 * Real.sqrt p * D * 2 ^ p * M *
          ((2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / Real.sqrt ((2 ^ j) ^ p))
        ≤ ∑ j ∈ Finset.range (Nat.log 2 m), 2 * Real.sqrt p * D * 2 ^ p * M *
          (Real.sqrt (2 * (p + 3)) * (((j : ℝ) + 1) * (3 / 4) ^ j)) := by
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (F_le_p3 p j hp) (by positivity)
      _ = 2 * Real.sqrt p * D * 2 ^ p * M * Real.sqrt (2 * (p + 3)) *
          ∑ j ∈ Finset.range (Nat.log 2 m), ((j : ℝ) + 1) * (3 / 4) ^ j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ 2 * Real.sqrt p * D * 2 ^ p * M * Real.sqrt (2 * (p + 3)) * 16 :=
          mul_le_mul_of_nonneg_left (sum_geom34 _) (by positivity)
      _ = _ := by ring
  have htop := top_le_p3 m p hp hm
  have h4 : Real.sqrt (q + p) * D * 2 ^ p * Real.sqrt (2 * (m : ℝ) ^ p * (Nat.log 2 m * p + 3)) ≤
      Real.sqrt (q + p) * D * 2 ^ p * (Real.sqrt (2 * (p + 3)) * M) :=
    mul_le_mul_of_nonneg_left htop (by positivity)
  have h5 : (2 * Real.sqrt p + Real.sqrt (q + p)) * B ≤ (2 * Real.sqrt p + Real.sqrt (q + p)) * (Bc * M) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h6 : Real.sqrt p * B ≤ Real.sqrt p * (Bc * M) := mul_le_mul_of_nonneg_left hB (by positivity)
  have : (Real.sqrt p / m * (((D * m ^ p : ℕ) : ℝ) + B) + (2 * Real.sqrt p + Real.sqrt (q + p)) * B +
      ∑ j ∈ Finset.range (Nat.log 2 m), 2 * Real.sqrt p * D * 2 ^ p * M *
        ((2 : ℝ) ^ j * Real.sqrt (2 * (j * p + 3)) / Real.sqrt ((2 ^ j) ^ p)) +
      Real.sqrt (q + p) * D * 2 ^ p * Real.sqrt (2 * (m : ℝ) ^ p * (Nat.log 2 m * p + 3))) ≤
      (Real.sqrt p * D + (3 * Real.sqrt p + Real.sqrt (q + p)) * Bc +
      32 * Real.sqrt p * D * 2 ^ p * Real.sqrt (2 * (p + 3)) +
      Real.sqrt (q + p) * D * 2 ^ p * Real.sqrt (2 * (p + 3))) * M := by
    nlinarith
  have e : ∀ X : ℝ, X / 2 * M = X * M / 2 := fun X => by ring
  rw [e]
  linarith

end C2Aux

-- ===== part 12 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

lemma log_le_of_pow (m : ℕ) (hm : 1 ≤ m) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
  have h1 : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ m := by exact_mod_cast two_pow_log_le m hm
  have h2 : Real.log ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ Real.log m :=
    Real.log_le_log (by positivity) h1
  push_cast at h2
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h4 : (0 : ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
  nlinarith

/-- the case `p = 2`: the explicit right-hand side is `O(m Λ^{3/2})` once `log m ≤ 2Λ` -/
lemma bound_p2 (m q D : ℕ) (hm : 1 ≤ m) (Λ : ℝ) (hΛ : 1 ≤ Λ) (hlogm : Real.log m ≤ 2 * Λ) :
    (Real.sqrt (2 : ℕ) / m * (((D * m ^ 2 : ℕ) : ℝ) + Real.sqrt (2 * ((D * m ^ 2 : ℕ) : ℝ) *
          Real.log (2 * (1 + ((D * m ^ 2 : ℕ) : ℝ))))) +
      (2 * Real.sqrt (2 : ℕ) + Real.sqrt (q + (2 : ℕ))) * Real.sqrt (2 * ((D * m ^ 2 : ℕ) : ℝ) *
          Real.log (2 * (1 + ((D * m ^ 2 : ℕ) : ℝ)))) +
      ∑ j ∈ Finset.range (Nat.log 2 m), 2 * Real.sqrt (2 : ℕ) * D * 2 ^ 2 * (m : ℝ) ^ (2 - 1) *
        ((2 : ℝ) ^ j * Real.sqrt (2 * (j * (2 : ℕ) + 3)) / Real.sqrt ((2 ^ j) ^ 2)) +
      Real.sqrt (q + (2 : ℕ)) * D * 2 ^ 2 *
        Real.sqrt (2 * (m : ℝ) ^ 2 * (Nat.log 2 m * (2 : ℕ) + 3))) / 2 ≤
    ((Real.sqrt 2 * D + (3 * Real.sqrt 2 + Real.sqrt (q + 2)) *
        Real.sqrt (2 * D * (Real.log (2 * (1 + D)) + 4)) +
      32 * Real.sqrt 2 * D * Real.sqrt 22 + 4 * Real.sqrt (q + 2) * D * Real.sqrt 22) / 2) *
      ((m : ℝ) * (Λ * Real.sqrt Λ)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hsΛ : 1 ≤ Real.sqrt Λ := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hΛ
  have hΛs : 1 ≤ Λ * Real.sqrt Λ := by nlinarith
  have hsΛ2 : Real.sqrt Λ ≤ Λ * Real.sqrt Λ := by nlinarith
  set ℓ := Nat.log 2 m with hℓ
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hℓΛ : (ℓ : ℝ) ≤ 4 * Λ := by have := log_le_of_pow m hm; linarith
  push_cast
  simp only [pow_one]
  set L := Real.log (2 * (1 + (D : ℝ)))
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  -- the global term
  set B := Real.sqrt (2 * ((D : ℝ) * (m : ℝ) ^ 2) * Real.log (2 * (1 + (D : ℝ) * (m : ℝ) ^ 2)))
  have hB : B ≤ (m : ℝ) * (Real.sqrt (2 * D * (L + 4)) * Real.sqrt Λ) := by
    have hlog : Real.log (2 * (1 + (D : ℝ) * (m : ℝ) ^ 2)) ≤ (L + 4) * Λ := by
      have : 2 * (1 + (D : ℝ) * (m : ℝ) ^ 2) ≤ 2 * (1 + D) * (m : ℝ) ^ 2 := by nlinarith
      calc Real.log (2 * (1 + (D : ℝ) * (m : ℝ) ^ 2)) ≤ Real.log (2 * (1 + D) * (m : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) this
        _ = L + 2 * Real.log m := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ (L + 4) * Λ := by nlinarith
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hmpos.le, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc 2 * ((D : ℝ) * (m : ℝ) ^ 2) * Real.log (2 * (1 + (D : ℝ) * (m : ℝ) ^ 2))
        ≤ 2 * ((D : ℝ) * (m : ℝ) ^ 2) * ((L + 4) * Λ) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (m : ℝ) ^ 2 * (2 * D * (L + 4) * Λ) := by ring
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set Bc := Real.sqrt (2 * D * (L + 4))
  -- the level sum
  have hF : ∀ j ∈ Finset.range ℓ, (2 : ℝ) ^ j * Real.sqrt (2 * (j * 2 + 3)) / Real.sqrt ((2 ^ j) ^ 2)
      ≤ Real.sqrt 22 * Real.sqrt Λ := by
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [Real.sqrt_sq (by positivity), mul_div_cancel_left₀ _ (by positivity),
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have : (j : ℝ) ≤ ℓ := by exact_mod_cast hj.le
    nlinarith
  have hsum : ∑ j ∈ Finset.range ℓ, 2 * Real.sqrt 2 * D * 2 ^ 2 * (m : ℝ) *
        ((2 : ℝ) ^ j * Real.sqrt (2 * (j * 2 + 3)) / Real.sqrt ((2 ^ j) ^ 2)) ≤
      32 * Real.sqrt 2 * D * Real.sqrt 22 * ((m : ℝ) * (Λ * Real.sqrt Λ)) := by
    calc ∑ j ∈ Finset.range ℓ, 2 * Real.sqrt 2 * D * 2 ^ 2 * (m : ℝ) *
          ((2 : ℝ) ^ j * Real.sqrt (2 * (j * 2 + 3)) / Real.sqrt ((2 ^ j) ^ 2))
        ≤ ∑ j ∈ Finset.range ℓ, 2 * Real.sqrt 2 * D * 2 ^ 2 * (m : ℝ) *
          (Real.sqrt 22 * Real.sqrt Λ) :=
          Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hF j hj) (by positivity))
      _ = ℓ * (8 * Real.sqrt 2 * D * (m : ℝ) * (Real.sqrt 22 * Real.sqrt Λ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (4 * Λ) * (8 * Real.sqrt 2 * D * (m : ℝ) * (Real.sqrt 22 * Real.sqrt Λ)) :=
          mul_le_mul_of_nonneg_right hℓΛ (by positivity)
      _ = _ := by ring
  -- the top term
  have htop : Real.sqrt (2 * (m : ℝ) ^ 2 * (ℓ * 2 + 3)) ≤ (m : ℝ) * (Real.sqrt 22 * Real.sqrt Λ) := by
    have : 2 * (ℓ * 2 + 3 : ℝ) ≤ 22 * Λ := by nlinarith
    calc Real.sqrt (2 * (m : ℝ) ^ 2 * (ℓ * 2 + 3)) ≤ Real.sqrt ((m : ℝ) ^ 2 * (22 * Λ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (m : ℝ) * (Real.sqrt 22 * Real.sqrt Λ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hmpos.le, Real.sqrt_mul (by norm_num)]
  have h1 : Real.sqrt 2 / m * ((D : ℝ) * (m : ℝ) ^ 2 + B) ≤
      Real.sqrt 2 * D * m + Real.sqrt 2 * B := by
    rw [mul_add]
    have e : Real.sqrt 2 / m * ((D : ℝ) * (m : ℝ) ^ 2) = Real.sqrt 2 * D * m := by field_simp
    rw [e]
    have : Real.sqrt 2 / m * B ≤ Real.sqrt 2 * B := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]
      have : 0 ≤ Real.sqrt 2 * B := by positivity
      nlinarith
    linarith
  have hBm : B ≤ Bc * ((m : ℝ) * (Λ * Real.sqrt Λ)) := by
    refine hB.trans ?_
    have : Real.sqrt Λ ≤ Λ * Real.sqrt Λ := hsΛ2
    have h0 : 0 ≤ Bc := Real.sqrt_nonneg _
    calc (m : ℝ) * (Bc * Real.sqrt Λ) = Bc * ((m : ℝ) * Real.sqrt Λ) := by ring
      _ ≤ Bc * ((m : ℝ) * (Λ * Real.sqrt Λ)) := by gcongr
  set X := (m : ℝ) * (Λ * Real.sqrt Λ)
  have hX : (m : ℝ) ≤ X := by
    have := mul_le_mul_of_nonneg_left hΛs hmpos.le; simpa [X] using this
  have hX2 : (m : ℝ) * (Real.sqrt 22 * Real.sqrt Λ) ≤ Real.sqrt 22 * X := by
    have := mul_le_mul_of_nonneg_left hsΛ2 (show (0:ℝ) ≤ m * Real.sqrt 22 by positivity)
    calc (m : ℝ) * (Real.sqrt 22 * Real.sqrt Λ) = m * Real.sqrt 22 * Real.sqrt Λ := by ring
      _ ≤ m * Real.sqrt 22 * (Λ * Real.sqrt Λ) := this
      _ = Real.sqrt 22 * X := by simp only [X]; ring
  have h4 : Real.sqrt (q + 2) * D * 2 ^ 2 * Real.sqrt (2 * (m : ℝ) ^ 2 * (ℓ * 2 + 3)) ≤
      Real.sqrt (q + 2) * D * 2 ^ 2 * (Real.sqrt 22 * X) :=
    mul_le_mul_of_nonneg_left (htop.trans hX2) (by positivity)
  have h5 : (2 * Real.sqrt 2 + Real.sqrt (q + 2)) * B ≤
      (2 * Real.sqrt 2 + Real.sqrt (q + 2)) * (Bc * X) :=
    mul_le_mul_of_nonneg_left hBm (by positivity)
  have h6 : Real.sqrt 2 * B ≤ Real.sqrt 2 * (Bc * X) := mul_le_mul_of_nonneg_left hBm (by positivity)
  have h7 : Real.sqrt 2 * D * m ≤ Real.sqrt 2 * D * X := mul_le_mul_of_nonneg_left hX (by positivity)
  have e : ∀ Y : ℝ, Y / 2 * X = Y * X / 2 := fun Y => by ring
  rw [e]
  nlinarith

end C2Aux

-- ===== part 13 =====

open PigeonholeDesign.MultiDim PigeonholeDesign.Upper

namespace C2Aux

lemma m_le (p : ℕ) (hp : 1 ≤ p) (c φ : ℝ) (hφ0 : 0 < φ) (hc : 1 < c) (T : ℕ) (hT : 1 ≤ T) :
    (cellsPerAxis p c φ T : ℝ) ≤ 2 * (T : ℝ) ^ φ := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : c ^ (-(1 : ℝ) / p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc.le (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  have hTφ : 1 ≤ (T : ℝ) ^ φ := Real.one_le_rpow (by exact_mod_cast hT) hφ0.le
  have hc0 : 0 ≤ c ^ (-(1 : ℝ) / p) := Real.rpow_nonneg (by linarith) _
  have h0 : 0 ≤ c ^ (-(1 : ℝ) / p) * (T : ℝ) ^ φ := by positivity
  have := Nat.ceil_lt_add_one h0
  unfold cellsPerAxis
  nlinarith

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma rpow_three_halves (Λ : ℝ) (hΛ : 0 < Λ) : Λ ^ ((3 : ℝ) / 2) = Λ * Real.sqrt Λ := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hΛ, Real.rpow_one,
    Real.sqrt_eq_rpow]

theorem final (p q : ℕ) (hp : 2 ≤ p) (S : Fin q → Finset ℝ)
    (hS : ∀ i, (S i : Set ℝ) ⊆ Set.Icc 0 1) (φ c : ℝ) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → Even T →
      ∀ x : Fin T → Cov q p, Admissible S x →
        (∑ coin : Fin T → Bool,
            PigeonholeDesign.Upper.discrepancyOn x (PigeonholeDesign.Lower.assign (gridHole (cellsPerAxis p c φ T)) x coin)
              (Finset.univ \ matched (fun t => gridHole (cellsPerAxis p c φ T) (x t))
                (PigeonholeDesign.Lower.assign (gridHole (cellsPerAxis p c φ T)) x coin))) / 2 ^ T
          ≤ C * (T : ℝ) ^ (((p : ℝ) - 1) * φ) *
              (if p = 2 then Real.log T ^ ((3 : ℝ) / 2) else 1) := by
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = ∏ i, (S i).card := ⟨_, rfl⟩
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (Real.sqrt 2 * D + (3 * Real.sqrt 2 + Real.sqrt (q + 2)) *
        Real.sqrt (2 * D * (Real.log (2 * (1 + D)) + 4)) +
      32 * Real.sqrt 2 * D * Real.sqrt 22 + 4 * Real.sqrt (q + 2) * D * Real.sqrt 22) / 2 := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    refine ⟨2 * K + 1, by positivity, 3, ?_⟩
    intro T hT3 hTe x hx
    obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = cellsPerAxis 2 c φ T := ⟨_, rfl⟩
    rw [← hmdef]
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    have hT3R : (3 : ℝ) ≤ T := by exact_mod_cast hT3
    have hm1 : 1 ≤ m := hmdef ▸ cells_pos 2 c φ hc T (by omega)
    have hmR : (m : ℝ) ≤ 2 * (T : ℝ) ^ φ := hmdef ▸ m_le 2 (by norm_num) c φ hφ0 hc T (by omega)
    set Λ := Real.log T with hΛ
    have hΛ1 : 1 ≤ Λ := by
      have := Real.log_le_log (by norm_num) hT3R
      linarith [one_lt_log_three]
    have hTφT : (T : ℝ) ^ φ ≤ T := by
      calc (T : ℝ) ^ φ ≤ (T : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hφ1.le
        _ = T := Real.rpow_one _
    have hlogm : Real.log m ≤ 2 * Λ := by
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
      have : (m : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
      calc Real.log m ≤ Real.log ((T : ℝ) ^ 2) := Real.log_le_log hmpos this
        _ = 2 * Λ := by rw [Real.log_pow]; push_cast; ring
    have h1 := explicit_bound 2 q hp S hS φ c hφ0 hφ1 hc T (by omega) hTe x hx m hmdef
    rw [← hDdef] at h1
    have h2 := rhs_split m 2 q D (by norm_num) hm1
    have h3 := bound_p2 m q D hm1 Λ hΛ1 hlogm
    rw [← hK] at h3
    have hchain := h1.trans (h2.trans h3)
    refine hchain.trans ?_
    rw [if_pos rfl, rpow_three_halves Λ (by linarith)]
    have hexp : (((2 : ℕ) : ℝ) - 1) * φ = φ := by norm_num
    rw [hexp]
    have hΛs : 0 ≤ Λ * Real.sqrt Λ := by positivity
    have hTφ0 : 0 ≤ (T : ℝ) ^ φ := by positivity
    have : (m : ℝ) * (Λ * Real.sqrt Λ) ≤ 2 * (T : ℝ) ^ φ * (Λ * Real.sqrt Λ) :=
      mul_le_mul_of_nonneg_right hmR hΛs
    have hA : 0 ≤ (T : ℝ) ^ φ * (Λ * Real.sqrt Λ) := by positivity
    nlinarith
  · have hp3 : 3 ≤ p := by omega
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (Real.sqrt p * D + (3 * Real.sqrt p + Real.sqrt (q + p)) *
        Real.sqrt (2 * D * (Real.log (2 * (1 + D)) + p)) +
      32 * Real.sqrt p * D * 2 ^ p * Real.sqrt (2 * (p + 3)) +
      Real.sqrt (q + p) * D * 2 ^ p * Real.sqrt (2 * (p + 3))) / 2 := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    refine ⟨K * 2 ^ (p - 1) + 1, by positivity, 2, ?_⟩
    intro T hT2 hTe x hx
    obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = cellsPerAxis p c φ T := ⟨_, rfl⟩
    rw [← hmdef]
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    have hm1 : 1 ≤ m := hmdef ▸ cells_pos p c φ hc T (by omega)
    have hmR : (m : ℝ) ≤ 2 * (T : ℝ) ^ φ := hmdef ▸ m_le p (by omega) c φ hφ0 hc T (by omega)
    have h1 := explicit_bound p q hp S hS φ c hφ0 hφ1 hc T hT2 hTe x hx m hmdef
    rw [← hDdef] at h1
    have h2 := rhs_split m p q D (by omega) hm1
    have h3 := bound_p3 m p q D hp3 hm1
    rw [← hK] at h3
    have hchain := h1.trans (h2.trans h3)
    refine hchain.trans ?_
    rw [if_neg hp2, mul_one]
    have hpow : (m : ℝ) ^ (p - 1) ≤ 2 ^ (p - 1) * (T : ℝ) ^ (((p : ℝ) - 1) * φ) := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      calc (m : ℝ) ^ (p - 1) ≤ (2 * (T : ℝ) ^ φ) ^ (p - 1) := pow_le_pow_left₀ hm0 hmR _
        _ = 2 ^ (p - 1) * (T : ℝ) ^ (((p : ℝ) - 1) * φ) := by
          rw [mul_pow, ← Real.rpow_mul_natCast (by linarith)]
          congr 2
          rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hTp : 0 ≤ (T : ℝ) ^ (((p : ℝ) - 1) * φ) := by positivity
    calc K * (m : ℝ) ^ (p - 1) ≤ K * (2 ^ (p - 1) * (T : ℝ) ^ (((p : ℝ) - 1) * φ)) :=
          mul_le_mul_of_nonneg_left hpow hK0
      _ ≤ (K * 2 ^ (p - 1) + 1) * (T : ℝ) ^ (((p : ℝ) - 1) * φ) := by nlinarith

end C2Aux

open PigeonholeDesign.MultiDim in
theorem solution (p q : ℕ) (hp : 2 ≤ p) (S : Fin q → Finset ℝ)
    (hS : ∀ i, (S i : Set ℝ) ⊆ Set.Icc 0 1) (φ c : ℝ) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → Even T →
      ∀ x : Fin T → Cov q p, Admissible S x →
        (∑ coin : Fin T → Bool,
            PigeonholeDesign.Upper.discrepancyOn x (PigeonholeDesign.Lower.assign (gridHole (cellsPerAxis p c φ T)) x coin)
              (Finset.univ \ matched (fun t => gridHole (cellsPerAxis p c φ T) (x t))
                (PigeonholeDesign.Lower.assign (gridHole (cellsPerAxis p c φ T)) x coin))) / 2 ^ T
          ≤ C * (T : ℝ) ^ (((p : ℝ) - 1) * φ) *
              (if p = 2 then Real.log T ^ ((3 : ℝ) / 2) else 1) :=
  C2Aux.final p q hp S hS φ c hφ0 hφ1 hc
