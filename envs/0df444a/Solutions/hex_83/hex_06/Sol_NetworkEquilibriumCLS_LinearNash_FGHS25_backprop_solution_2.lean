-- Prove2me | solution 2 for NetworkEquilibriumCLS.LinearNash.FGHS25.backprop_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:13:02.855267+00:00
-- url     : https://prove2.me/submissions/8968210f-43ff-41b7-bf90-910a983db0fe

import Mathlib
import Definitions.hex_a3.hex_57.Def_NetworkEquilibriumCLS_LinearNash_FGHS25QP

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

namespace BPAux

theorem clip_lip (a b : ℝ) : |clip a - clip b| ≤ |a - b| := by
  unfold clip
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_sub_comm a b]
    have h1 : max 0 (min 1 a) ≤ max 0 (min 1 b) := max_le_max le_rfl (min_le_min le_rfl h)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have : max 0 (min 1 b) - max 0 (min 1 a) ≤ b - a := by
      rcases le_total b 0 with hb | hb <;> rcases le_total a 0 with ha | ha <;>
        rcases le_total b 1 with hb1 | hb1 <;> rcases le_total a 1 with ha1 | ha1 <;>
        simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> linarith
    linarith
  · have h1 : max 0 (min 1 b) ≤ max 0 (min 1 a) := max_le_max le_rfl (min_le_min le_rfl h)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    rcases le_total b 0 with hb | hb <;> rcases le_total a 0 with ha | ha <;>
      rcases le_total b 1 with hb1 | hb1 <;> rcases le_total a 1 with ha1 | ha1 <;>
      simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> linarith

theorem clip_of_kkt (y q : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (hp : 0 < y → y ≤ q)
    (hm : y < 1 → q ≤ y) : y = clip q := by
  unfold clip
  rcases lt_or_eq_of_le h0 with h0 | h0
  · rcases lt_or_eq_of_le h1 with h1 | h1
    · have := hp h0; have := hm h1
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith
    · subst h1; have := hp h0
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · subst h0
    have := hm (by norm_num)
    rw [max_eq_left (min_le_of_right_le this)]

theorem clip_low (q : ℝ) (h : q ≤ 0) : clip q = 0 := by
  unfold clip; rw [max_eq_left]; exact min_le_of_right_le h

theorem clip_mid (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : clip q = q := by
  unfold clip; rw [min_eq_right h1, max_eq_right h0]

theorem clip_high (q : ℝ) (h : 1 ≤ q) : clip q = 1 := by
  unfold clip; rw [min_eq_left h, max_eq_right (by norm_num)]

theorem clip_mem (q : ℝ) : 0 ≤ clip q ∧ clip q ≤ 1 := by
  unfold clip; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_mono {a b : ℝ} (h : a ≤ b) : clip a ≤ clip b := by
  unfold clip; exact max_le_max le_rfl (min_le_min le_rfl h)

theorem exists_lam (P h : ℝ) : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ l * h = clip P - clip (P - h) := by
  rcases eq_or_ne h 0 with h0 | h0
  · exact ⟨0, le_rfl, by norm_num, by simp [h0]⟩
  · refine ⟨(clip P - clip (P - h)) / h, ?_, ?_, by field_simp⟩
    · rcases lt_or_gt_of_ne h0 with hn | hp
      · have : clip P ≤ clip (P - h) := clip_mono (by linarith)
        exact div_nonneg_of_nonpos (by linarith) hn.le
      · have : clip (P - h) ≤ clip P := clip_mono (by linarith)
        exact div_nonneg (by linarith) hp.le
    · have hl := clip_lip P (P - h)
      rw [show P - (P - h) = h by ring] at hl
      rcases lt_or_gt_of_ne h0 with hn | hp
      · have : clip P ≤ clip (P - h) := clip_mono (by linarith)
        rw [div_le_one_of_neg hn]; rw [abs_of_nonpos (by linarith), abs_of_neg hn] at hl; linarith
      · have : clip (P - h) ≤ clip P := clip_mono (by linarith)
        rw [div_le_one hp]; rw [abs_of_nonneg (by linarith), abs_of_pos hp] at hl; linarith

def adjD (C : ℕ → ℕ → ℝ) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = N + 1 then 1 else 0
  | d + 1, j => adjD C N d j + C (N - (d + 1)) j * adjD C N d (N - (d + 1) + 2)

theorem adj_identity (C : ℕ → ℕ → ℝ) (N : ℕ) (D : ℕ → ℝ)
    (hD : ∀ k < N, D (k + 2) = ∑ j ∈ Finset.range (k + 2), C k j * D j) :
    ∀ d ≤ N, D (N + 1) = ∑ j ∈ Finset.range (N - d + 2), adjD C N d j * D j := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [adjD, Nat.sub_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp
  | succ d ih =>
    intro hd
    have e : N - d + 2 = (N - (d + 1) + 2) + 1 := by omega
    rw [ih (by omega), e, Finset.sum_range_succ, hD _ (by omega), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [adjD]; ring

theorem adjD_affine (A : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (N t : ℕ) :
    ∀ d, d ≤ N → ∀ j, ∃ U W : ℝ, (∀ x : ℝ, adjD (fun k j => Function.update α t x k * A k j) N d j = U + x * W) ∧
      (d + t < N → W = 0) := by
  intro d
  induction d with
  | zero => intro _ j; exact ⟨if j = N + 1 then 1 else 0, 0, fun x => by simp [adjD], fun _ => rfl⟩
  | succ d ih =>
    intro hdN j
    obtain ⟨U1, W1, h1, z1⟩ := ih (by omega) j
    obtain ⟨U2, W2, h2, z2⟩ := ih (by omega) (N - (d + 1) + 2)
    by_cases hg : N - (d + 1) = t
    · have hd : d + t < N := by omega
      have hW2 := z2 hd
      refine ⟨U1, W1 + A t j * U2, fun x => ?_, fun h => absurd h (by omega)⟩
      simp only [adjD]
      rw [h1, h2, hW2, hg, Function.update_self]; ring
    · refine ⟨U1 + α (N - (d + 1)) * A (N - (d + 1)) j * U2,
        W1 + α (N - (d + 1)) * A (N - (d + 1)) j * W2, fun x => ?_, fun h => ?_⟩
      · simp only [adjD, h1, h2, Function.update_of_ne hg]; ring
      · rw [z1 (by omega), z2 (by omega)]; ring

theorem convex_mix {E : Type*} [AddCommGroup E] [Module ℝ E] (F : (ℕ → ℝ) → E)
    (aff : ∀ (α : ℕ → ℝ) (t : ℕ), ∃ U W : E, ∀ x : ℝ, F (Function.update α t x) = U + x • W)
    (S : Set E) (A B : ℕ → ℝ)
    (hS : ∀ α : ℕ → ℝ, (∀ k, α k = A k ∨ α k = B k) → F α ∈ S) :
    ∀ t (α : ℕ → ℝ), (∀ k, t ≤ k → (α k = A k ∨ α k = B k)) →
      (∀ k < t, ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ α k = μ * A k + (1 - μ) * B k) →
      F α ∈ convexHull ℝ S := by
  intro t
  induction t with
  | zero => intro α hp _; exact subset_convexHull ℝ S (hS α (fun k => hp k (Nat.zero_le k)))
  | succ t ih =>
    intro α hp hm
    obtain ⟨μ, hμ0, hμ1, hμ⟩ := hm t (Nat.lt_succ_self t)
    obtain ⟨U, W, hUW⟩ := aff α t
    have hA : F (Function.update α t (A t)) ∈ convexHull ℝ S := by
      apply ih
      · intro k hk; by_cases hkt : k = t
        · subst hkt; simp
        · rw [Function.update_of_ne hkt]; exact hp k (by omega)
      · intro k hk; rw [Function.update_of_ne (by omega)]; exact hm k (by omega)
    have hB : F (Function.update α t (B t)) ∈ convexHull ℝ S := by
      apply ih
      · intro k hk; by_cases hkt : k = t
        · subst hkt; simp
        · rw [Function.update_of_ne hkt]; exact hp k (by omega)
      · intro k hk; rw [Function.update_of_ne (by omega)]; exact hm k (by omega)
    have hα : α = Function.update α t (α t) := by simp
    rw [hα, hUW]
    rw [hUW] at hA hB
    have hc := (convex_convexHull ℝ S) hA hB hμ0 (by linarith : (0:ℝ) ≤ 1 - μ) (by ring)
    convert hc using 1
    rw [hμ]
    module

end BPAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

namespace BPAux

def V (gates : List TLGate) (π : ℕ → ℝ) (x : Fin 2 → ℝ) (j : ℕ) : ℝ :=
  (tlStep π [x 0, x 1] gates).getD j 0

theorem tlStep_length (π : ℕ → ℝ) : ∀ (gs : List TLGate) (vals : List ℝ),
    (tlStep π vals gs).length = vals.length + gs.length := by
  intro gs; induction gs with
  | nil => intro vals; simp [tlStep]
  | cons g gs ih => intro vals; simp [tlStep, ih]; omega

theorem tlStep_prefix (π : ℕ → ℝ) : ∀ (gs : List TLGate) (vals : List ℝ) (j : ℕ), j < vals.length →
    (tlStep π vals gs).getD j 0 = vals.getD j 0 := by
  intro gs; induction gs with
  | nil => intro vals j _; simp [tlStep]
  | cons g gs ih =>
    intro vals j hj
    simp only [tlStep]
    rw [ih _ _ (by simp; omega), List.getD_append _ _ _ _ hj]

theorem tlStep_append (π : ℕ → ℝ) : ∀ (gs1 gs2 : List TLGate) (vals : List ℝ),
    tlStep π vals (gs1 ++ gs2) = tlStep π (tlStep π vals gs1) gs2 := by
  intro gs1; induction gs1 with
  | nil => intro gs2 vals; simp [tlStep]
  | cons g gs ih => intro gs2 vals; simp [tlStep, ih]

theorem V_input (gates : List TLGate) (π : ℕ → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    V gates π x i = x i := by
  unfold V; rw [tlStep_prefix _ _ _ _ (by simp; omega)]
  fin_cases i <;> simp

theorem V_rec (gates : List TLGate) (π : ℕ → ℝ) (x : Fin 2 → ℝ)
    (hv : ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2)
    (k : ℕ) (hk : k < gates.length) :
    V gates π x (k + 2) = clip ((gateAt gates k).a * V gates π x (gateAt gates k).l +
      (gateAt gates k).b * V gates π x (gateAt gates k).r + (gateAt gates k).c + π k) := by
  have hg : gateAt gates k = gates[k] := by simp [gateAt, hk]
  rw [hg]
  obtain ⟨hl, hr⟩ := hv k hk
  have e : gates = gates.take k ++ ([gates[k]] ++ gates.drop (k + 1)) := by
    rw [← List.append_assoc, ← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  set M := tlStep π [x 0, x 1] (gates.take k) with hM
  have hML : M.length = k + 2 := by
    rw [hM, tlStep_length]; simp; omega
  have full : tlStep π [x 0, x 1] gates = tlStep π (M ++ [clip (gates[k].a * M.getD gates[k].l 0 +
      gates[k].b * M.getD gates[k].r 0 + gates[k].c + π (M.length - 2))]) (gates.drop (k + 1)) := by
    conv_lhs => rw [e]
    rw [tlStep_append, tlStep_append]; rfl
  have hpre : ∀ j, j < k + 2 → V gates π x j = M.getD j 0 := by
    intro j hj
    unfold V; rw [full, tlStep_prefix _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by omega)]
  have hlhs : V gates π x (k + 2) = clip (gates[k].a * M.getD gates[k].l 0 +
      gates[k].b * M.getD gates[k].r 0 + gates[k].c + π k) := by
    unfold V; rw [full, tlStep_prefix _ _ _ _ (by simp; omega)]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp only [hML, show k + 2 - (k + 2) = 0 by omega, show k + 2 - 2 = k by omega]
    simp only [List.getD_cons_zero]
  rw [hlhs, hpre _ hl, hpre _ hr]

def Areal (gates : List TLGate) (k j : ℕ) : ℝ :=
  ((gateAt gates k).a : ℝ) * (if j = (gateAt gates k).l then 1 else 0) +
    ((gateAt gates k).b : ℝ) * (if j = (gateAt gates k).r then 1 else 0)

theorem sum_Areal (gates : List TLGate) (k : ℕ) (hl : (gateAt gates k).l < k + 2)
    (hr : (gateAt gates k).r < k + 2) (w : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 2), Areal gates k j * w j =
      ((gateAt gates k).a : ℝ) * w (gateAt gates k).l + ((gateAt gates k).b : ℝ) * w (gateAt gates k).r := by
  simp only [Areal, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_range, hl, hr, if_true]

theorem Areal_zero (gates : List TLGate) (k j : ℕ) (hl : (gateAt gates k).l < k + 2)
    (hr : (gateAt gates k).r < k + 2) (hj : k + 2 ≤ j) : Areal gates k j = 0 := by
  simp [Areal, show j ≠ (gateAt gates k).l by omega, show j ≠ (gateAt gates k).r by omega]

theorem box_bound (gates : List TLGate)
    (hv : ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2)
    (σ : ℕ → ℝ) (y r M : ℕ → ℝ)
    (hdev : ∀ k < gates.length, |((gateAt gates k).a : ℝ)| * r (gateAt gates k).l +
      |((gateAt gates k).b : ℝ)| * r (gateAt gates k).r ≤ M k)
    (hnext : ∀ k < gates.length, ∀ Q : ℝ, |Q - (((gateAt gates k).a : ℝ) * y (gateAt gates k).l +
      (gateAt gates k).b * y (gateAt gates k).r + (gateAt gates k).c + σ k)| ≤ M k →
        |clip Q - y (k + 2)| ≤ r (k + 2))
    (x : Fin 2 → ℝ) (hx0 : |x 0 - y 0| ≤ r 0) (hx1 : |x 1 - y 1| ≤ r 1) :
    ∀ j < gates.length + 2, |V gates σ x j - y j| ≤ r j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with h | h | h
    · subst h; have := V_input gates σ x 0; simp at this; rw [this]; exact hx0
    · subst h; have := V_input gates σ x 1; simp at this; rw [this]; exact hx1
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have hk : k < gates.length := by omega
      have hg : gateAt gates k = gates[k] := by simp [gateAt, hk]
      have hl := (hv k hk).1; have hr := (hv k hk).2
      rw [← hg] at hl hr
      rw [V_rec gates σ x hv k hk]
      apply hnext k hk
      have e1 := ih _ (by omega) (by omega : (gateAt gates k).l < gates.length + 2)
      have e2 := ih _ (by omega) (by omega : (gateAt gates k).r < gates.length + 2)
      have := hdev k hk
      calc _ = |((gateAt gates k).a : ℝ) * (V gates σ x (gateAt gates k).l - y (gateAt gates k).l) +
            ((gateAt gates k).b : ℝ) * (V gates σ x (gateAt gates k).r - y (gateAt gates k).r)| := by
              congr 1; ring
        _ ≤ |((gateAt gates k).a : ℝ)| * r (gateAt gates k).l + |((gateAt gates k).b : ℝ)| * r (gateAt gates k).r := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
        _ ≤ M k := this

theorem preact_dev (gates : List TLGate)
    (hv : ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2)
    (σ : ℕ → ℝ) (y r M : ℕ → ℝ)
    (hdev : ∀ k < gates.length, |((gateAt gates k).a : ℝ)| * r (gateAt gates k).l +
      |((gateAt gates k).b : ℝ)| * r (gateAt gates k).r ≤ M k)
    (hnext : ∀ k < gates.length, ∀ Q : ℝ, |Q - (((gateAt gates k).a : ℝ) * y (gateAt gates k).l +
      (gateAt gates k).b * y (gateAt gates k).r + (gateAt gates k).c + σ k)| ≤ M k →
        |clip Q - y (k + 2)| ≤ r (k + 2))
    (x : Fin 2 → ℝ) (hx0 : |x 0 - y 0| ≤ r 0) (hx1 : |x 1 - y 1| ≤ r 1) (k : ℕ) (hk : k < gates.length) :
    |(((gateAt gates k).a : ℝ) * V gates σ x (gateAt gates k).l +
      (gateAt gates k).b * V gates σ x (gateAt gates k).r + (gateAt gates k).c + σ k) -
      (((gateAt gates k).a : ℝ) * y (gateAt gates k).l +
      (gateAt gates k).b * y (gateAt gates k).r + (gateAt gates k).c + σ k)| ≤ M k := by
  have hg : gateAt gates k = gates[k] := by simp [gateAt, hk]
  have hl := (hv k hk).1; have hr := (hv k hk).2
  rw [← hg] at hl hr
  have B := box_bound gates hv σ y r M hdev hnext x hx0 hx1
  have e1 := B _ (by omega : (gateAt gates k).l < gates.length + 2)
  have e2 := B _ (by omega : (gateAt gates k).r < gates.length + 2)
  calc _ = |((gateAt gates k).a : ℝ) * (V gates σ x (gateAt gates k).l - y (gateAt gates k).l) +
        ((gateAt gates k).b : ℝ) * (V gates σ x (gateAt gates k).r - y (gateAt gates k).r)| := by
          congr 1; ring
    _ ≤ |((gateAt gates k).a : ℝ)| * r (gateAt gates k).l + |((gateAt gates k).b : ℝ)| * r (gateAt gates k).r := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
    _ ≤ M k := hdev k hk

theorem out_diff (gates : List TLGate)
    (hv : ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2)
    (σ : ℕ → ℝ) (y r M act off : ℕ → ℝ)
    (hdev : ∀ k < gates.length, |((gateAt gates k).a : ℝ)| * r (gateAt gates k).l +
      |((gateAt gates k).b : ℝ)| * r (gateAt gates k).r ≤ M k)
    (hnext : ∀ k < gates.length, ∀ Q : ℝ, |Q - (((gateAt gates k).a : ℝ) * y (gateAt gates k).l +
      (gateAt gates k).b * y (gateAt gates k).r + (gateAt gates k).c + σ k)| ≤ M k →
        |clip Q - y (k + 2)| ≤ r (k + 2))
    (hreg : ∀ k < gates.length, ∀ Q : ℝ, |Q - (((gateAt gates k).a : ℝ) * y (gateAt gates k).l +
      (gateAt gates k).b * y (gateAt gates k).r + (gateAt gates k).c + σ k)| ≤ M k →
        clip Q = act k * Q + off k)
    (x x' : Fin 2 → ℝ) (hx0 : |x 0 - y 0| ≤ r 0) (hx1 : |x 1 - y 1| ≤ r 1)
    (hx0' : |x' 0 - y 0| ≤ r 0) (hx1' : |x' 1 - y 1| ≤ r 1) :
    tlOutput gates σ x - tlOutput gates σ x' =
      adjD (fun k j => act k * Areal gates k j) gates.length gates.length 0 * (x 0 - x' 0) +
      adjD (fun k j => act k * Areal gates k j) gates.length gates.length 1 * (x 1 - x' 1) := by
  have hD : ∀ k < gates.length, (V gates σ x (k + 2) - V gates σ x' (k + 2)) =
      ∑ j ∈ Finset.range (k + 2), (act k * Areal gates k j) * (V gates σ x j - V gates σ x' j) := by
    intro k hk
    have hg : gateAt gates k = gates[k] := by simp [gateAt, hk]
    have hl := (hv k hk).1; have hr := (hv k hk).2
    rw [← hg] at hl hr
    rw [V_rec gates σ x hv k hk, V_rec gates σ x' hv k hk,
      hreg k hk _ (preact_dev gates hv σ y r M hdev hnext x hx0 hx1 k hk),
      hreg k hk _ (preact_dev gates hv σ y r M hdev hnext x' hx0' hx1' k hk)]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_Areal gates k hl hr]; ring
  have := adj_identity (fun k j => act k * Areal gates k j) gates.length
    (fun j => V gates σ x j - V gates σ x' j) hD gates.length le_rfl
  simp only [Nat.sub_self, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
  have v0 := V_input gates σ x 0; have v1 := V_input gates σ x 1
  have v0' := V_input gates σ x' 0; have v1' := V_input gates σ x' 1
  simp only [Fin.val_zero, Fin.val_one, Fin.isValue] at v0 v1 v0' v1'
  rw [v0, v1, v0', v1'] at this
  exact this

theorem grad_mem (gates : List TLGate)
    (hv : ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2)
    (σ : ℕ → ℝ) (y r M act off : ℕ → ℝ)
    (hdev : ∀ k < gates.length, |((gateAt gates k).a : ℝ)| * r (gateAt gates k).l +
      |((gateAt gates k).b : ℝ)| * r (gateAt gates k).r ≤ M k)
    (hnext : ∀ k < gates.length, ∀ Q : ℝ, |Q - (((gateAt gates k).a : ℝ) * y (gateAt gates k).l +
      (gateAt gates k).b * y (gateAt gates k).r + (gateAt gates k).c + σ k)| ≤ M k →
        |clip Q - y (k + 2)| ≤ r (k + 2))
    (hreg : ∀ k < gates.length, ∀ Q : ℝ, |Q - (((gateAt gates k).a : ℝ) * y (gateAt gates k).l +
      (gateAt gates k).b * y (gateAt gates k).r + (gateAt gates k).c + σ k)| ≤ M k →
        clip Q = act k * Q + off k)
    (hr0 : 0 < r 0) (hr1 : 0 < r 1) :
    DifferentiableAt ℝ (tlOutput gates σ) (fun i : Fin 2 => y i) ∧
      (fun j : Fin 2 => fderiv ℝ (tlOutput gates σ) (fun i : Fin 2 => y i) (Pi.single j 1)) =
        fun j : Fin 2 => adjD (fun k j => act k * Areal gates k j) gates.length gates.length j := by
  set yc : Fin 2 → ℝ := fun i => y i
  set a0 := adjD (fun k j => act k * Areal gates k j) gates.length gates.length 0
  set a1 := adjD (fun k j => act k * Areal gates k j) gates.length gates.length 1
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := a0 • ContinuousLinearMap.proj 0 + a1 • ContinuousLinearMap.proj 1
  have hL : ∀ w, L w = a0 * w 0 + a1 * w 1 := fun w => by simp [L]
  have hg : HasFDerivAt (fun x => tlOutput gates σ yc + L (x - yc)) L yc := by
    have h1 : HasFDerivAt (fun x : Fin 2 → ℝ => L (x - yc)) L yc := by
      exact (L.hasFDerivAt.comp yc ((hasFDerivAt_id yc).sub_const yc)).congr_fderiv (by ext w; simp)
    exact h1.const_add _
  have hc0 : |yc 0 - y 0| ≤ r 0 := by simp [yc, hr0.le]
  have hc1 : |yc 1 - y 1| ≤ r 1 := by simp [yc, hr1.le]
  have hev : tlOutput gates σ =ᶠ[nhds yc] fun x => tlOutput gates σ yc + L (x - yc) := by
    have hball : Metric.ball yc (min (r 0) (r 1)) ∈ nhds yc := Metric.ball_mem_nhds _ (lt_min hr0 hr1)
    filter_upwards [hball] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx0 : |x 0 - y 0| ≤ r 0 := by
      have := norm_le_pi_norm (x - yc) 0
      simp only [Pi.sub_apply, Real.norm_eq_abs] at this
      have : |x 0 - yc 0| < min (r 0) (r 1) := lt_of_le_of_lt this hx
      simp only [yc] at this; exact (lt_of_lt_of_le this (min_le_left _ _)).le
    have hx1 : |x 1 - y 1| ≤ r 1 := by
      have := norm_le_pi_norm (x - yc) 1
      simp only [Pi.sub_apply, Real.norm_eq_abs] at this
      have : |x 1 - yc 1| < min (r 0) (r 1) := lt_of_le_of_lt this hx
      simp only [yc] at this; exact (lt_of_lt_of_le this (min_le_right _ _)).le
    have := out_diff gates hv σ y r M act off hdev hnext hreg x yc hx0 hx1 hc0 hc1
    rw [hL]; simp only [Pi.sub_apply]; linarith
  have hf : HasFDerivAt (tlOutput gates σ) L yc := hg.congr_of_eventuallyEq hev
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  funext j; rw [hL]; fin_cases j <;> simp [a0, a1]

end BPAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

namespace BPAux

variable (gates : List TLGate) (δ' : ℚ)

def vN (v : Fin (mV gates) → ℝ) (j : ℕ) : ℝ := if h : j < mV gates then v ⟨j, h⟩ else 0

def Wr (k j : ℕ) : ℝ := (wCoef gates k j : ℝ)

def Lk (v : Fin (mV gates) → ℝ) (k : ℕ) : ℝ :=
  vN gates v (k + 2) + (bigK gates : ℝ) * vN gates v (nV gates + 2 * k) -
    (bigK gates : ℝ) * vN gates v (nV gates + 2 * k + 1) -
    (gateAt gates k).a * vN gates v (gateAt gates k).l - (gateAt gates k).b * vN gates v (gateAt gates k).r -
    (gateAt gates k).c

theorem sum_ind (m t : ℕ) (ht : t < m) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, (if j = t then (1 : ℝ) else 0) * f j = f t := by
  simp [ht]

theorem ind_cast (p : Prop) [Decidable p] : ((ind p : ℚ) : ℝ) = if p then 1 else 0 := by
  unfold ind; split_ifs <;> simp

theorem sum_W (v : Fin (mV gates) → ℝ) (k : ℕ) (hk : k < gates.length)
    (hl : (gateAt gates k).l < k + 2) (hr : (gateAt gates k).r < k + 2) :
    ∑ j ∈ Finset.range (mV gates), Wr gates k j * vN gates v j = Lk gates v k + (gateAt gates k).c := by
  have h1 : k + 2 < mV gates := by unfold mV nV; omega
  have h2 : nV gates + 2 * k < mV gates := by unfold mV nV; omega
  have h3 : nV gates + 2 * k + 1 < mV gates := by unfold mV nV; omega
  have h4 : (gateAt gates k).l < mV gates := by unfold mV nV; omega
  have h5 : (gateAt gates k).r < mV gates := by unfold mV nV; omega
  simp only [Wr, wCoef, ind_cast, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_ind _ _ h1,
    sum_ind _ _ h2, sum_ind _ _ h3, sum_ind _ _ h4, sum_ind _ _ h5, Lk]
  ring

theorem hess_cast (k i j : ℕ) : (hessQ gates k i j : ℝ) =
    2 * Wr gates k i * Wr gates k j +
    2 * (bigK gates : ℝ) ^ 2 * ((if i = nV gates + 2 * k then (if j = nV gates + 2 * k + 1 then 1 else 0) else 0) +
      (if i = nV gates + 2 * k + 1 then (if j = nV gates + 2 * k then 1 else 0) else 0)) -
    2 * (bigK gates : ℝ) * ((if i = nV gates + 2 * k then (if j = k + 2 then 1 else 0) else 0) +
      (if i = k + 2 then (if j = nV gates + 2 * k then 1 else 0) else 0)) +
    2 * (bigK gates : ℝ) * ((if i = nV gates + 2 * k + 1 then (if j = k + 2 then 1 else 0) else 0) +
      (if i = k + 2 then (if j = nV gates + 2 * k + 1 then 1 else 0) else 0)) := by
  simp only [hessQ, Wr, ind_cast, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, ite_and]

theorem sum_hess (v : Fin (mV gates) → ℝ) (k : ℕ) (hk : k < gates.length)
    (hl : (gateAt gates k).l < k + 2) (hr : (gateAt gates k).r < k + 2) (i : ℕ) :
    ∑ j ∈ Finset.range (mV gates), (hessQ gates k i j : ℝ) * vN gates v j + (linQ gates k i : ℝ) =
      2 * Wr gates k i * Lk gates v k +
      2 * (bigK gates : ℝ) ^ 2 * ((if i = nV gates + 2 * k then vN gates v (nV gates + 2 * k + 1) else 0) +
        (if i = nV gates + 2 * k + 1 then vN gates v (nV gates + 2 * k) else 0)) -
      2 * (bigK gates : ℝ) * ((if i = nV gates + 2 * k then vN gates v (k + 2) else 0) +
        (if i = k + 2 then vN gates v (nV gates + 2 * k) else 0)) +
      2 * (bigK gates : ℝ) * ((if i = nV gates + 2 * k + 1 then vN gates v (k + 2) else 0) +
        (if i = k + 2 then vN gates v (nV gates + 2 * k + 1) else 0)) +
      2 * (bigK gates : ℝ) * (if i = nV gates + 2 * k then 1 else 0) := by
  have h1 : k + 2 < mV gates := by unfold mV nV; omega
  have h2 : nV gates + 2 * k < mV gates := by unfold mV nV; omega
  have h3 : nV gates + 2 * k + 1 < mV gates := by unfold mV nV; omega
  have hW := sum_W gates v k hk hl hr
  simp only [hess_cast, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, hW]
  have e : ∀ (p : Prop) [Decidable p] (t : ℕ), t < mV gates →
      ∑ j ∈ Finset.range (mV gates), (if p then (if j = t then (1:ℝ) else 0) else 0) * vN gates v j =
        if p then vN gates v t else 0 := by
    intro p _ t ht; split_ifs <;> simp [ht]
  rw [e _ _ h3, e _ _ h1, e _ _ h2, e _ _ h2, e _ _ h1, e _ _ h3]
  simp only [linQ, ind_cast, Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, Wr]
  ring

theorem grad_formula (v : Fin (mV gates) → ℝ)
    (hv : ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2) (i : Fin (mV gates)) :
    sourceGradient (fghsQuad gates δ') v i =
      (qpDelta gates δ' : ℝ) ^ (nV gates + 1) * (if i.val = nV gates - 1 then 1 else 0) +
      ∑ k ∈ Finset.range gates.length, (qpDelta gates δ' : ℝ) ^ (k + 3) *
        (∑ j ∈ Finset.range (mV gates), (hessQ gates k i j : ℝ) * vN gates v j + (linQ gates k i : ℝ)) := by
  have hv' : ∀ j : Fin (mV gates), v j = vN gates v j := fun j => by simp [vN]
  have hQ : ∑ j, ((fghsQuad gates δ').Q i j : ℝ) * v j = ∑ k ∈ Finset.range gates.length,
      (qpDelta gates δ' : ℝ) ^ (k + 3) * ∑ j ∈ Finset.range (mV gates), (hessQ gates k i j : ℝ) * vN gates v j := by
    simp only [fghsQuad, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => (qpDelta gates δ' : ℝ) ^ (k + 3) * ((hessQ gates k i j : ℝ) * vN gates v j))]
    exact Finset.sum_congr rfl (fun j _ => by rw [hv']; ring)
  have hc : (((fghsQuad gates δ').c i : ℚ) : ℝ) = (qpDelta gates δ' : ℝ) ^ (nV gates + 1) * (if i.val = nV gates - 1 then 1 else 0) +
      ∑ k ∈ Finset.range gates.length, (qpDelta gates δ' : ℝ) ^ (k + 3) * (linQ gates k i : ℝ) := by
    simp only [fghsQuad, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sum, ind_cast]
  unfold sourceGradient
  rw [hQ, hc, add_left_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

end BPAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

namespace BPAux

variable (gates : List TLGate) (δ' : ℚ)

theorem Wr_zp (k k0 : ℕ) (hl : (gateAt gates k).l < k + 2) (hr : (gateAt gates k).r < k + 2)
    (hk : k < gates.length) :
    Wr gates k (nV gates + 2 * k0) = if k = k0 then (bigK gates : ℝ) else 0 := by
  have hn : nV gates = gates.length + 2 := rfl
  simp only [Wr, wCoef, ind]
  split_ifs <;> first | omega | (push_cast; ring)

theorem Wr_zm (k k0 : ℕ) (hl : (gateAt gates k).l < k + 2) (hr : (gateAt gates k).r < k + 2)
    (hk : k < gates.length) :
    Wr gates k (nV gates + 2 * k0 + 1) = if k = k0 then -(bigK gates : ℝ) else 0 := by
  have hn : nV gates = gates.length + 2 := rfl
  simp only [Wr, wCoef, ind]
  split_ifs <;> first | omega | (push_cast; ring)

theorem Wr_y (k j : ℕ) (hj : j < nV gates) :
    Wr gates k j = (if j = k + 2 then 1 else 0) - Areal gates k j := by
  simp only [Wr, wCoef, ind, Areal]
  split_ifs <;> first | omega | (push_cast; ring)

theorem grad_zp (v : Fin (mV gates) → ℝ)
    (hv : ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2)
    (k0 : ℕ) (hk0 : k0 < gates.length) (hi : nV gates + 2 * k0 < mV gates) :
    sourceGradient (fghsQuad gates δ') v ⟨nV gates + 2 * k0, hi⟩ = (qpDelta gates δ' : ℝ) ^ (k0 + 3) *
      (2 * (bigK gates : ℝ) * Lk gates v k0 + 2 * (bigK gates : ℝ) ^ 2 * vN gates v (nV gates + 2 * k0 + 1) -
        2 * (bigK gates : ℝ) * vN gates v (k0 + 2) + 2 * (bigK gates : ℝ)) := by
  have hvg : ∀ k, k < gates.length → (gateAt gates k).l < k + 2 ∧ (gateAt gates k).r < k + 2 := by
    intro k hk; have := hv k hk; simp only [gateAt, List.getElem?_eq_getElem hk, Option.getD_some]; exact this
  have hn : nV gates = gates.length + 2 := rfl
  rw [grad_formula gates δ' v hv]
  simp only [show nV gates + 2 * k0 ≠ nV gates - 1 by omega, if_false, mul_zero, zero_add]
  rw [Finset.sum_eq_single k0]
  · rw [sum_hess gates v k0 hk0 (hvg k0 hk0).1 (hvg k0 hk0).2, Wr_zp gates k0 k0 (hvg k0 hk0).1 (hvg k0 hk0).2 hk0]
    simp only [if_true]
    split_ifs <;> first | omega | ring
  · intro k hk hne
    have hk' : k < gates.length := Finset.mem_range.mp hk
    rw [sum_hess gates v k hk' (hvg k hk').1 (hvg k hk').2, Wr_zp gates k k0 (hvg k hk').1 (hvg k hk').2 hk']
    simp only [hne, if_false]
    split_ifs <;> first | omega | ring
  · intro h; exact absurd (Finset.mem_range.mpr hk0) h

theorem grad_zm (v : Fin (mV gates) → ℝ)
    (hv : ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2)
    (k0 : ℕ) (hk0 : k0 < gates.length) (hi : nV gates + 2 * k0 + 1 < mV gates) :
    sourceGradient (fghsQuad gates δ') v ⟨nV gates + 2 * k0 + 1, hi⟩ = (qpDelta gates δ' : ℝ) ^ (k0 + 3) *
      (-2 * (bigK gates : ℝ) * Lk gates v k0 + 2 * (bigK gates : ℝ) ^ 2 * vN gates v (nV gates + 2 * k0) +
        2 * (bigK gates : ℝ) * vN gates v (k0 + 2)) := by
  have hvg : ∀ k, k < gates.length → (gateAt gates k).l < k + 2 ∧ (gateAt gates k).r < k + 2 := by
    intro k hk; have := hv k hk; simp only [gateAt, List.getElem?_eq_getElem hk, Option.getD_some]; exact this
  have hn : nV gates = gates.length + 2 := rfl
  rw [grad_formula gates δ' v hv]
  simp only [show nV gates + 2 * k0 + 1 ≠ nV gates - 1 by omega, if_false, mul_zero, zero_add]
  rw [Finset.sum_eq_single k0]
  · rw [sum_hess gates v k0 hk0 (hvg k0 hk0).1 (hvg k0 hk0).2, Wr_zm gates k0 k0 (hvg k0 hk0).1 (hvg k0 hk0).2 hk0]
    simp only [if_true]
    split_ifs <;> first | omega | ring
  · intro k hk hne
    have hk' : k < gates.length := Finset.mem_range.mp hk
    rw [sum_hess gates v k hk' (hvg k hk').1 (hvg k hk').2, Wr_zm gates k k0 (hvg k hk').1 (hvg k hk').2 hk']
    simp only [hne, if_false]
    split_ifs <;> first | omega | ring
  · intro h; exact absurd (Finset.mem_range.mpr hk0) h

theorem grad_y (v : Fin (mV gates) → ℝ)
    (hv : ∀ k (h : k < gates.length), gates[k].l < k + 2 ∧ gates[k].r < k + 2)
    (j : ℕ) (hj : j < nV gates) (hi : j < mV gates) :
    sourceGradient (fghsQuad gates δ') v ⟨j, hi⟩ =
      (qpDelta gates δ' : ℝ) ^ (nV gates + 1) * (if j = nV gates - 1 then 1 else 0) +
      ∑ k ∈ Finset.range gates.length, (qpDelta gates δ' : ℝ) ^ (k + 3) *
        (2 * ((if j = k + 2 then 1 else 0) - Areal gates k j) * Lk gates v k -
          2 * (bigK gates : ℝ) * (if j = k + 2 then vN gates v (nV gates + 2 * k) else 0) +
          2 * (bigK gates : ℝ) * (if j = k + 2 then vN gates v (nV gates + 2 * k + 1) else 0)) := by
  have hvg : ∀ k, k < gates.length → (gateAt gates k).l < k + 2 ∧ (gateAt gates k).r < k + 2 := by
    intro k hk; have := hv k hk; simp only [gateAt, List.getElem?_eq_getElem hk, Option.getD_some]; exact this
  rw [grad_formula gates δ' v hv]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k < gates.length := Finset.mem_range.mp hk
  rw [sum_hess gates v k hk' (hvg k hk').1 (hvg k hk').2, Wr_y gates k j hj]
  have hn : nV gates = gates.length + 2 := rfl
  simp only [Fin.val_mk]
  split_ifs <;> first | omega | ring

end BPAux

open NetworkEquilibriumCLS.LinearNash

namespace BPAux

theorem lem33 (K P zp zm : ℝ) (hK : 1 ≤ K) (hP : |P| ≤ K - 1)
    (hzp0 : 0 ≤ zp) (hzp1 : zp ≤ 1) (hzm0 : 0 ≤ zm) (hzm1 : zm ≤ 1)
    (kp1 : 0 < zp → 1 + K * zp - P ≤ 0) (kp2 : zp < 1 → 0 ≤ 1 + K * zp - P)
    (km1 : 0 < zm → K * zm + P ≤ 0) (km2 : zm < 1 → 0 ≤ K * zm + P) :
    K * zp - K * zm = P - clip P := by
  have hP1 := le_abs_self P; have hP2 := neg_abs_le P
  have hzp : K * zp = max 0 (P - 1) := by
    rcases le_or_gt P 1 with h | h
    · have : zp = 0 := by
        by_contra hne
        have := kp1 (lt_of_le_of_ne hzp0 (Ne.symm hne))
        nlinarith [mul_pos (by linarith : (0:ℝ) < K) (lt_of_le_of_ne hzp0 (Ne.symm hne))]
      rw [this, max_eq_left (by linarith)]; ring
    · have h1 : zp < 1 := by
        by_contra hne
        have hz : zp = 1 := le_antisymm hzp1 (not_lt.mp hne)
        have := kp1 (by rw [hz]; norm_num); rw [hz] at this; linarith
      have h0 : 0 < zp := by
        by_contra hne
        have hz : zp = 0 := le_antisymm (not_lt.mp hne) hzp0
        have := kp2 h1; rw [hz] at this; linarith
      have := kp1 h0; have := kp2 h1
      rw [max_eq_right (by linarith)]; linarith
  have hzm : K * zm = max 0 (-P) := by
    rcases le_or_gt 0 P with h | h
    · have : zm = 0 := by
        by_contra hne
        have := km1 (lt_of_le_of_ne hzm0 (Ne.symm hne))
        nlinarith [mul_pos (by linarith : (0:ℝ) < K) (lt_of_le_of_ne hzm0 (Ne.symm hne))]
      rw [this, max_eq_left (by linarith)]; ring
    · have h1 : zm < 1 := by
        by_contra hne
        have hz : zm = 1 := le_antisymm hzm1 (not_lt.mp hne)
        have := km1 (by rw [hz]; norm_num); rw [hz] at this; linarith
      have h0 : 0 < zm := by
        by_contra hne
        have hz : zm = 0 := le_antisymm (not_lt.mp hne) hzm0
        have := km2 h1; rw [hz] at this; linarith
      have := km1 h0; have := km2 h1
      rw [max_eq_right (by linarith)]; linarith
  rw [hzp, hzm]
  rcases le_or_gt P 0 with h | h
  · rw [clip_low P h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rcases le_or_gt P 1 with h' | h'
    · rw [clip_mid P h.le h', max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [clip_high P h'.le, max_eq_right (by linarith), max_eq_left (by linarith)]; ring

def Margin (w m : ℝ) : Prop := w ≤ -m ∨ (m ≤ w ∧ w ≤ 1 - m) ∨ 1 + m ≤ w

noncomputable def actOf (w m : ℝ) : ℝ := if m ≤ w ∧ w ≤ 1 - m then 1 else 0
noncomputable def offOf (w m : ℝ) : ℝ := if 1 + m ≤ w then 1 else 0

theorem regime (w m Q : ℝ) (hm : 0 < m) (hw : Margin w m) (hQ : |Q - w| ≤ m) :
    clip Q = actOf w m * Q + offOf w m := by
  have h1 := le_abs_self (Q - w); have h2 := neg_abs_le (Q - w)
  unfold actOf offOf
  rcases hw with h | h | h
  · rw [if_neg (by intro h'; linarith [h'.1]), if_neg (by linarith), clip_low Q (by linarith)]; ring
  · rw [if_pos h, if_neg (by linarith), clip_mid Q (by linarith) (by linarith)]; ring
  · rw [if_neg (by intro h'; linarith [h'.2]), if_pos h, clip_high Q (by linarith)]; ring

noncomputable def piOf (P m : ℝ) : ℝ :=
  if |P - 1| ≤ 2 * m then -(4 * m) else if |P| ≤ 2 * m then 4 * m else 0

theorem piOf_abs (P m : ℝ) (hm : 0 ≤ m) : |piOf P m| ≤ 4 * m := by
  unfold piOf; split_ifs <;> simp [abs_of_nonneg, hm] <;> linarith

theorem margin_pos (P m : ℝ) (hm : 0 < m) (hm1 : 8 * m ≤ 1) : Margin (P + piOf P m) m := by
  have a1 := le_abs_self (P - 1); have a2 := neg_abs_le (P - 1)
  have b1 := le_abs_self P; have b2 := neg_abs_le P
  unfold Margin piOf
  split_ifs with h1 h2
  · right; left; constructor <;> linarith
  · right; left; constructor <;> linarith
  · rcases le_or_gt P (-(2 * m)) with h | h
    · left; linarith
    · rcases le_or_gt (1 + 2 * m) P with h' | h'
      · right; right; linarith
      · right; left
        have : ¬ (|P| ≤ 2 * m) := h2
        have : ¬ (|P - 1| ≤ 2 * m) := h1
        constructor
        · by_contra hc; push_neg at hc
          exact h2 (abs_le.mpr ⟨by linarith, by linarith⟩)
        · by_contra hc; push_neg at hc
          exact h1 (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem margin_neg (P m : ℝ) (hm : 0 < m) (hm1 : 8 * m ≤ 1) : Margin (P + -piOf P m) m := by
  have a1 := le_abs_self (P - 1); have a2 := neg_abs_le (P - 1)
  have b1 := le_abs_self P; have b2 := neg_abs_le P
  unfold Margin piOf
  split_ifs with h1 h2
  · right; right; linarith
  · left; linarith
  · simp only [neg_zero, add_zero]
    rcases le_or_gt P (-(2 * m)) with h | h
    · left; linarith
    · rcases le_or_gt (1 + 2 * m) P with h' | h'
      · right; right; linarith
      · right; left
        constructor
        · by_contra hc; push_neg at hc
          exact h2 (abs_le.mpr ⟨by linarith, by linarith⟩)
        · by_contra hc; push_neg at hc
          exact h1 (abs_le.mpr ⟨by linarith, by linarith⟩)

noncomputable def lamOf (P h m : ℝ) : ℝ :=
  if P < -(2 * m) ∨ 1 + 2 * m < P then 0 else if 2 * m < P ∧ P < 1 - 2 * m then 1 else
    Classical.choose (exists_lam P h)

theorem lamOf_spec (P h m : ℝ) (hh : |h| ≤ m) :
    0 ≤ lamOf P h m ∧ lamOf P h m ≤ 1 ∧ lamOf P h m * h = clip P - clip (P - h) := by
  have c1 := le_abs_self h; have c2 := neg_abs_le h
  unfold lamOf
  split_ifs with h1 h2
  · refine ⟨le_rfl, by norm_num, ?_⟩
    rcases h1 with h1 | h1
    · rw [clip_low P (by linarith), clip_low (P - h) (by linarith)]; ring
    · rw [clip_high P (by linarith), clip_high (P - h) (by linarith)]; ring
  · refine ⟨by norm_num, le_rfl, ?_⟩
    rw [clip_mid P (by linarith) (by linarith), clip_mid (P - h) (by linarith) (by linarith)]; ring
  · exact Classical.choose_spec (exists_lam P h)

theorem mix_act (P h m : ℝ) (hm : 0 < m) (hm1 : 8 * m ≤ 1) :
    lamOf P h m * actOf (P + piOf P m) m + (1 - lamOf P h m) * actOf (P + -piOf P m) m = lamOf P h m := by
  have a1 := le_abs_self (P - 1); have a2 := neg_abs_le (P - 1)
  have b1 := le_abs_self P; have b2 := neg_abs_le P
  unfold actOf piOf
  by_cases h1 : |P - 1| ≤ 2 * m
  · simp only [h1, if_true]
    rw [if_pos (by constructor <;> linarith), if_neg (by intro h'; linarith [h'.2])]; ring
  · by_cases h2 : |P| ≤ 2 * m
    · simp only [h1, h2, if_true, if_false]
      rw [if_pos (by constructor <;> linarith), if_neg (by intro h'; linarith [h'.1])]; ring
    · simp only [h1, h2, if_false, neg_zero, add_zero]
      have hn1 : ¬ (P - 1 ≤ 2 * m ∧ -(2 * m) ≤ P - 1) := fun h => h1 (abs_le.mpr ⟨h.2, h.1⟩)
      have hn2 : ¬ (P ≤ 2 * m ∧ -(2 * m) ≤ P) := fun h => h2 (abs_le.mpr ⟨h.2, h.1⟩)
      unfold lamOf
      rcases lt_or_ge P (-(2 * m)) with c | c
      · rw [if_pos (Or.inl c), if_neg (by intro h'; linarith [h'.1])]; ring
      · rcases lt_or_ge (1 + 2 * m) P with c' | c'
        · rw [if_pos (Or.inr c'), if_neg (by intro h'; linarith [h'.2])]; ring
        · have p1 : 2 * m < P := by by_contra hc; push_neg at hc; exact hn2 ⟨hc, c⟩
          have p2 : P < 1 - 2 * m := by by_contra hc; push_neg at hc; exact hn1 ⟨by linarith, by linarith⟩
          rw [if_neg (by intro h'; rcases h' with h' | h' <;> linarith), if_pos ⟨p1, p2⟩,
            if_pos ⟨by linarith, by linarith⟩]; ring

end BPAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

namespace BPAux

variable (gates : List TLGate) (δ' : ℚ)

noncomputable def Pk (v : Fin (mV gates) → ℝ) (k : ℕ) : ℝ :=
  ((gateAt gates k).a : ℝ) * vN gates v (gateAt gates k).l + ((gateAt gates k).b : ℝ) * vN gates v (gateAt gates k).r +
    ((gateAt gates k).c : ℝ)

theorem vN_mem (v : Fin (mV gates) → ℝ) (hc : InCube v) (j : ℕ) : 0 ≤ vN gates v j ∧ vN gates v j ≤ 1 := by
  unfold vN; split_ifs with h
  · exact hc _
  · exact ⟨le_rfl, by norm_num⟩

theorem gateAt_eq (k : ℕ) (hk : k < gates.length) : gateAt gates k = gates[k] := by
  simp only [gateAt, List.getElem?_eq_getElem hk, Option.getD_some]

theorem abc_le (k : ℕ) (hk : k < gates.length) :
    |((gateAt gates k).a : ℝ)| + |((gateAt gates k).b : ℝ)| + |((gateAt gates k).c : ℝ)| ≤ (bigK gates : ℝ) - 1 := by
  have h : |(gateAt gates k).a| + |(gateAt gates k).b| + |(gateAt gates k).c| ≤ bigK gates - 1 := by
    unfold bigK; rw [gateAt_eq gates k hk]
    have hm : |gates[k].a| + |gates[k].b| + |gates[k].c| ∈ gates.map (fun g => |g.a| + |g.b| + |g.c|) :=
      List.mem_map_of_mem (List.getElem_mem hk)
    have := List.single_le_sum (fun x hx => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx; positivity) _ hm
    linarith
  have := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at this; exact this

theorem K_ge : (1 : ℝ) ≤ (bigK gates : ℝ) := by
  have : (1 : ℚ) ≤ bigK gates := by
    unfold bigK
    have : 0 ≤ (gates.map (fun g => |g.a| + |g.b| + |g.c|)).sum :=
      List.sum_nonneg (fun x hx => by obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx; positivity)
    linarith
  exact_mod_cast this

theorem delta_facts (hδ : 0 < δ') :
    0 < (qpDelta gates δ' : ℝ) ∧ 32 * (bigK gates : ℝ) ^ 2 * (qpDelta gates δ' : ℝ) ≤ 1 ∧
      8 * (bigK gates : ℝ) ^ 2 * (qpDelta gates δ' : ℝ) ≤ (δ' : ℝ) := by
  have hK : (1 : ℚ) ≤ bigK gates := by exact_mod_cast K_ge gates
  have hK2 : 0 < bigK gates ^ 2 := by positivity
  have h1 : 0 < qpDelta gates δ' := by unfold qpDelta; exact lt_min (by positivity) (by positivity)
  have h2 : 32 * bigK gates ^ 2 * qpDelta gates δ' ≤ 1 := by
    have : qpDelta gates δ' ≤ 1 / (32 * bigK gates ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h3 : 8 * bigK gates ^ 2 * qpDelta gates δ' ≤ δ' := by
    have : qpDelta gates δ' ≤ δ' / (8 * bigK gates ^ 2) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem abs_Pk (v : Fin (mV gates) → ℝ) (hc : InCube v) (k : ℕ) (hk : k < gates.length) :
    |Pk gates v k| ≤ (bigK gates : ℝ) - 1 := by
  have h := abc_le gates k hk
  obtain ⟨l0, l1⟩ := vN_mem gates v hc (gateAt gates k).l
  obtain ⟨r0, r1⟩ := vN_mem gates v hc (gateAt gates k).r
  unfold Pk
  have e1 : |((gateAt gates k).a : ℝ) * vN gates v (gateAt gates k).l| ≤ |((gateAt gates k).a : ℝ)| := by
    rw [abs_mul, abs_of_nonneg l0]; exact mul_le_of_le_one_right (abs_nonneg _) l1
  have e2 : |((gateAt gates k).b : ℝ) * vN gates v (gateAt gates k).r| ≤ |((gateAt gates k).b : ℝ)| := by
    rw [abs_mul, abs_of_nonneg r0]; exact mul_le_of_le_one_right (abs_nonneg _) r1
  calc _ ≤ |((gateAt gates k).a : ℝ) * vN gates v (gateAt gates k).l| +
        |((gateAt gates k).b : ℝ) * vN gates v (gateAt gates k).r| + |((gateAt gates k).c : ℝ)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

theorem kkt_at (v : Fin (mV gates) → ℝ) (hkkt : QuadraticKKT (fghsQuad gates δ') v) (j : ℕ) (hj : j < mV gates) :
    (0 < vN gates v j → sourceGradient (fghsQuad gates δ') v ⟨j, hj⟩ ≤ 0) ∧
      (vN gates v j < 1 → 0 ≤ sourceGradient (fghsQuad gates δ') v ⟨j, hj⟩) := by
  have e : vN gates v j = v ⟨j, hj⟩ := by simp [vN, hj]
  rw [e]
  obtain ⟨h1, h2⟩ := hkkt.2 ⟨j, hj⟩
  exact ⟨h1, fun h => by have := h2 h; simpa using this⟩

theorem sign_le (c X : ℝ) (hc : 0 < c) (h : c * X ≤ 0) : X ≤ 0 := by
  by_contra hx; push Not at hx; linarith [mul_pos hc hx]

theorem sign_ge (c X : ℝ) (hc : 0 < c) (h : 0 ≤ c * X) : 0 ≤ X := by
  by_contra hx; push Not at hx; linarith [mul_neg_of_pos_of_neg hc hx]

theorem L_eq (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) (k : ℕ) (hk : k < gates.length) :
    Lk gates v k = vN gates v (k + 2) - clip (Pk gates v k) := by
  have hn : nV gates = gates.length + 2 := rfl
  have hm : mV gates = nV gates + 2 * gates.length := rfl
  obtain ⟨hd0, -, -⟩ := delta_facts gates δ' hδ
  have hK := K_ge gates
  have c0 : 0 < 2 * (bigK gates : ℝ) * (qpDelta gates δ' : ℝ) ^ (k + 3) := by positivity
  have gp := grad_zp gates δ' v hv.2 k hk (by omega)
  have gm := grad_zm gates δ' v hv.2 k hk (by omega)
  have gp' : sourceGradient (fghsQuad gates δ') v ⟨nV gates + 2 * k, by omega⟩ =
      2 * (bigK gates : ℝ) * (qpDelta gates δ' : ℝ) ^ (k + 3) *
        (1 + (bigK gates : ℝ) * vN gates v (nV gates + 2 * k) - Pk gates v k) := by
    rw [gp]; unfold Lk Pk; ring
  have gm' : sourceGradient (fghsQuad gates δ') v ⟨nV gates + 2 * k + 1, by omega⟩ =
      2 * (bigK gates : ℝ) * (qpDelta gates δ' : ℝ) ^ (k + 3) *
        ((bigK gates : ℝ) * vN gates v (nV gates + 2 * k + 1) + Pk gates v k) := by
    rw [gm]; unfold Lk Pk; ring
  obtain ⟨kp1, kp2⟩ := kkt_at gates δ' v hkkt (nV gates + 2 * k) (by omega)
  obtain ⟨km1, km2⟩ := kkt_at gates δ' v hkkt (nV gates + 2 * k + 1) (by omega)
  rw [gp'] at kp1 kp2; rw [gm'] at km1 km2
  obtain ⟨p0, p1⟩ := vN_mem gates v hkkt.1 (nV gates + 2 * k)
  obtain ⟨m0, m1⟩ := vN_mem gates v hkkt.1 (nV gates + 2 * k + 1)
  have := lem33 (bigK gates) (Pk gates v k) _ _ hK (abs_Pk gates v hkkt.1 k hk) p0 p1 m0 m1
    (fun h => sign_le _ _ c0 (kp1 h)) (fun h => sign_ge _ _ c0 (kp2 h))
    (fun h => sign_le _ _ c0 (km1 h)) (fun h => sign_ge _ _ c0 (km2 h))
  have e : Lk gates v k = vN gates v (k + 2) + ((bigK gates : ℝ) * vN gates v (nV gates + 2 * k) -
      (bigK gates : ℝ) * vN gates v (nV gates + 2 * k + 1)) - Pk gates v k := by unfold Lk Pk; ring
  rw [e, this]; ring

noncomputable def Hk (v : Fin (mV gates) → ℝ) (g : ℕ) : ℝ :=
  (qpDelta gates δ' : ℝ) ^ (nV gates + 1) * (if g = gates.length - 1 then 1 else 0) -
    ∑ k ∈ Finset.range gates.length, (qpDelta gates δ' : ℝ) ^ (k + 3) * (2 * Areal gates k (g + 2) * Lk gates v k)

theorem grad_y_split (hv : TLValid gates) (v : Fin (mV gates) → ℝ) (g : ℕ) (hg : g < gates.length)
    (hi : g + 2 < mV gates) :
    sourceGradient (fghsQuad gates δ') v ⟨g + 2, hi⟩ =
      2 * (qpDelta gates δ' : ℝ) ^ (g + 3) * (vN gates v (g + 2) - Pk gates v g) + Hk gates δ' v g := by
  have hn : nV gates = gates.length + 2 := rfl
  rw [grad_y gates δ' v hv.2 (g + 2) (by omega) hi]
  have e : ∀ k ∈ Finset.range gates.length, (qpDelta gates δ' : ℝ) ^ (k + 3) *
        (2 * ((if g + 2 = k + 2 then 1 else 0) - Areal gates k (g + 2)) * Lk gates v k -
          2 * (bigK gates : ℝ) * (if g + 2 = k + 2 then vN gates v (nV gates + 2 * k) else 0) +
          2 * (bigK gates : ℝ) * (if g + 2 = k + 2 then vN gates v (nV gates + 2 * k + 1) else 0)) =
      (if k = g then 2 * (qpDelta gates δ' : ℝ) ^ (g + 3) * (vN gates v (g + 2) - Pk gates v g) else 0) -
        (qpDelta gates δ' : ℝ) ^ (k + 3) * (2 * Areal gates k (g + 2) * Lk gates v k) := by
    intro k _
    by_cases hk : k = g
    · subst hk; rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]; unfold Lk Pk; ring
    · have : g + 2 ≠ k + 2 := by omega
      rw [if_neg this, if_neg this, if_neg this, if_neg hk]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_range, hg, if_true]
  unfold Hk
  have hif : (if g + 2 = nV gates - 1 then (1:ℝ) else 0) = (if g = gates.length - 1 then 1 else 0) := by
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  rw [hif]; ring

noncomputable def hk (v : Fin (mV gates) → ℝ) (g : ℕ) : ℝ :=
  Hk gates δ' v g / (2 * (qpDelta gates δ' : ℝ) ^ (g + 3))

theorem y_eq (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) (g : ℕ) (hg : g < gates.length) :
    vN gates v (g + 2) = clip (Pk gates v g - hk gates δ' v g) := by
  have hm : mV gates = gates.length + 2 + 2 * gates.length := rfl
  obtain ⟨hd0, -, -⟩ := delta_facts gates δ' hδ
  have c0 : 0 < 2 * (qpDelta gates δ' : ℝ) ^ (g + 3) := by positivity
  have gs := grad_y_split gates δ' hv v g hg (by omega)
  have e : sourceGradient (fghsQuad gates δ') v ⟨g + 2, by omega⟩ =
      2 * (qpDelta gates δ' : ℝ) ^ (g + 3) * (vN gates v (g + 2) - (Pk gates v g - hk gates δ' v g)) := by
    rw [gs]; unfold hk; field_simp; ring
  obtain ⟨k1, k2⟩ := kkt_at gates δ' v hkkt (g + 2) (by omega)
  rw [e] at k1 k2
  obtain ⟨y0, y1⟩ := vN_mem gates v hkkt.1 (g + 2)
  exact clip_of_kkt _ _ y0 y1 (fun h => by linarith [sign_le _ _ c0 (k1 h)])
    (fun h => by linarith [sign_ge _ _ c0 (k2 h)])

theorem L_abs (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) (g : ℕ) (hg : g < gates.length) :
    |Lk gates v g| ≤ |hk gates δ' v g| := by
  rw [L_eq gates δ' hv hδ v hkkt g hg, y_eq gates δ' hv hδ v hkkt g hg]
  have := clip_lip (Pk gates v g - hk gates δ' v g) (Pk gates v g)
  rwa [show Pk gates v g - hk gates δ' v g - Pk gates v g = -hk gates δ' v g by ring, abs_neg] at this

end BPAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

namespace BPAux

variable (gates : List TLGate) (δ' : ℚ)

theorem geo (x : ℝ) (hx : 2 ≤ x) (g : ℕ) : ∀ N : ℕ, g < N →
    ∑ k ∈ Finset.range N, (if g < k then x ^ (N - k + 1) else 0) ≤ 2 * x ^ (N - g) - 2 * x := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro hg
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge g N with h | h
    · have e : ∑ k ∈ Finset.range N, (if g < k then x ^ (N + 1 - k + 1) else 0) =
          x * ∑ k ∈ Finset.range N, (if g < k then x ^ (N - k + 1) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' := Finset.mem_range.mp hk
        split_ifs
        · rw [show N + 1 - k + 1 = (N - k + 1) + 1 by omega, pow_succ]; ring
        · ring
      rw [e, if_pos h, show N + 1 - N + 1 = 2 by omega, show N + 1 - g = (N - g) + 1 by omega,
        pow_succ x (N - g)]
      have := ih h
      have hx0 : 0 ≤ x := by linarith
      have hs := mul_le_mul_of_nonneg_left this hx0
      nlinarith [hs, mul_nonneg hx0 (by linarith : (0:ℝ) ≤ x - 2)]
    · have hgN : g = N := by omega
      subst hgN
      rw [Finset.sum_eq_zero (fun k hk => by rw [if_neg (by have := Finset.mem_range.mp hk; omega)])]
      rw [if_neg (lt_irrefl _), show g + 1 - g = 1 by omega]; simp

theorem Areal_abs (k j : ℕ) (hk : k < gates.length) : |Areal gates k j| ≤ (bigK gates : ℝ) := by
  have h := abc_le gates k hk
  have hc := abs_nonneg ((gateAt gates k).c : ℝ)
  unfold Areal
  have e1 : |((gateAt gates k).a : ℝ) * (if j = (gateAt gates k).l then 1 else 0)| ≤ |((gateAt gates k).a : ℝ)| := by
    rw [abs_mul]; split_ifs <;> simp
  have e2 : |((gateAt gates k).b : ℝ) * (if j = (gateAt gates k).r then 1 else 0)| ≤ |((gateAt gates k).b : ℝ)| := by
    rw [abs_mul]; split_ifs <;> simp
  linarith [abs_add_le (((gateAt gates k).a : ℝ) * (if j = (gateAt gates k).l then 1 else 0))
    (((gateAt gates k).b : ℝ) * (if j = (gateAt gates k).r then 1 else 0))]

theorem h_of_H (hδ : 0 < δ') (v : Fin (mV gates) → ℝ) (g : ℕ) (hg : g ≤ gates.length)
    (h : |Hk gates δ' v g| ≤ 2 * (qpDelta gates δ' : ℝ) ^ (gates.length + 3) * (2 * (bigK gates : ℝ)) ^ (gates.length - g)) :
    |hk gates δ' v g| ≤ (2 * (bigK gates : ℝ) * (qpDelta gates δ' : ℝ)) ^ (gates.length - g) := by
  obtain ⟨hd0, -, -⟩ := delta_facts gates δ' hδ
  have c0 : 0 < 2 * (qpDelta gates δ' : ℝ) ^ (g + 3) := by positivity
  unfold hk
  rw [abs_div, abs_of_pos c0, div_le_iff₀ c0]
  rw [show gates.length + 3 = (g + 3) + (gates.length - g) by omega, pow_add] at h
  rw [mul_pow]; nlinarith [h]

theorem H_bound (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) :
    ∀ d g, g < gates.length → gates.length - g ≤ d →
      |Hk gates δ' v g| ≤ 2 * (qpDelta gates δ' : ℝ) ^ (gates.length + 3) * (2 * (bigK gates : ℝ)) ^ (gates.length - g) := by
  obtain ⟨hd0, -, -⟩ := delta_facts gates δ' hδ
  have hK := K_ge gates
  set N := gates.length with hN
  set δ := (qpDelta gates δ' : ℝ) with hδdef
  set K := (bigK gates : ℝ) with hKdef
  have hvg : ∀ k, k < N → (gateAt gates k).l < k + 2 ∧ (gateAt gates k).r < k + 2 := by
    intro k hk; rw [gateAt_eq gates k hk]; exact hv.2 k hk
  intro d
  induction d with
  | zero => intro g hg hd; omega
  | succ d ih =>
    intro g hg hd
    have term : ∀ k ∈ Finset.range N, |δ ^ (k + 3) * (2 * Areal gates k (g + 2) * Lk gates v k)| ≤
        δ ^ (N + 3) * (if g < k then (2 * K) ^ (N - k + 1) else 0) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      split_ifs with hgk
      · have hb := h_of_H gates δ' hδ v k hk'.le (ih k hk' (by omega))
        have hL := L_abs gates δ' hv hδ v hkkt k hk'
        have hA := Areal_abs gates k (g + 2) hk'
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < δ ^ (k + 3)),
          abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have e : δ ^ (N + 3) * (2 * K) ^ (N - k + 1) = δ ^ (k + 3) * (2 * (K * (2 * K * δ) ^ (N - k))) := by
          rw [show N + 3 = (k + 3) + (N - k) by omega, pow_add, pow_succ, mul_pow]; ring
        rw [e]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_assoc 2]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hA (hL.trans hb) (abs_nonneg _) (by linarith)
      · rw [Areal_zero gates k (g + 2) (hvg k hk').1 (hvg k hk').2 (by omega)]; simp
    have hsum : |∑ k ∈ Finset.range N, δ ^ (k + 3) * (2 * Areal gates k (g + 2) * Lk gates v k)| ≤
        δ ^ (N + 3) * (2 * (2 * K) ^ (N - g) - 2 * (2 * K)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum term).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geo (2 * K) (by linarith) g N hg) (by positivity)
    have hfirst : |δ ^ (nV gates + 1) * (if g = N - 1 then 1 else 0)| ≤ δ ^ (N + 3) := by
      rw [show nV gates + 1 = N + 3 from rfl]
      split_ifs <;> simp [abs_of_pos (by positivity : (0:ℝ) < δ ^ (N + 3))]; positivity
    unfold Hk
    have := abs_sub (δ ^ (nV gates + 1) * (if g = N - 1 then 1 else 0))
      (∑ k ∈ Finset.range N, δ ^ (k + 3) * (2 * Areal gates k (g + 2) * Lk gates v k))
    have hp : 0 < δ ^ (N + 3) := by positivity
    nlinarith

theorem h_bound (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) (g : ℕ) (hg : g < gates.length) :
    |hk gates δ' v g| ≤ (2 * (bigK gates : ℝ) * (qpDelta gates δ' : ℝ)) ^ (gates.length - g) :=
  h_of_H gates δ' hδ v g hg.le (H_bound gates δ' hv hδ v hkkt _ g hg le_rfl)

end BPAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

namespace BPAux

variable (gates : List TLGate) (δ' : ℚ)

noncomputable def thK : ℝ := 2 * (bigK gates : ℝ) * (qpDelta gates δ' : ℝ)

noncomputable def mK (k : ℕ) : ℝ := (bigK gates : ℝ) * thK gates δ' ^ (gates.length - k)

noncomputable def lamK (v : Fin (mV gates) → ℝ) (k : ℕ) : ℝ :=
  if k < gates.length then lamOf (Pk gates v k) (hk gates δ' v k) (mK gates δ' k) else 0

theorem th_facts (hδ : 0 < δ') :
    0 < thK gates δ' ∧ thK gates δ' ≤ 1 ∧ 16 * (bigK gates : ℝ) * thK gates δ' ≤ 1 ∧
      4 * (bigK gates : ℝ) * thK gates δ' ≤ (δ' : ℝ) := by
  obtain ⟨hd0, hd1, hd2⟩ := delta_facts gates δ' hδ
  have hK := K_ge gates
  unfold thK
  refine ⟨by positivity, by nlinarith, by nlinarith, by nlinarith⟩

theorem e_le (hδ : 0 < δ') (k : ℕ) (hk : k < gates.length) :
    0 < thK gates δ' ^ (gates.length - k) ∧ thK gates δ' ^ (gates.length - k) ≤ thK gates δ' := by
  obtain ⟨h0, h1, -, -⟩ := th_facts gates δ' hδ
  exact ⟨by positivity, pow_le_of_le_one h0.le h1 (by omega)⟩

theorem m_facts (hδ : 0 < δ') (k : ℕ) (hk : k < gates.length) :
    0 < mK gates δ' k ∧ 8 * mK gates δ' k ≤ 1 ∧ 4 * mK gates δ' k ≤ (δ' : ℝ) := by
  obtain ⟨h0, h1, h2, h3⟩ := th_facts gates δ' hδ
  obtain ⟨e0, e1⟩ := e_le gates δ' hδ k hk
  have hK := K_ge gates
  unfold mK
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left e1 (by linarith : (0:ℝ) ≤ bigK gates)]
  · nlinarith [mul_le_mul_of_nonneg_left e1 (by linarith : (0:ℝ) ≤ bigK gates)]

theorem h_le_m (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) (k : ℕ) (hk' : k < gates.length) :
    |hk gates δ' v k| ≤ mK gates δ' k := by
  have hb := h_bound gates δ' hv hδ v hkkt k hk'
  have hK := K_ge gates
  obtain ⟨e0, -⟩ := e_le gates δ' hδ k hk'
  unfold mK; rw [← thK] at hb; nlinarith

theorem lam_H (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) (k : ℕ) (hk' : k < gates.length) :
    lamK gates δ' v k * Hk gates δ' v k = -(2 * (qpDelta gates δ' : ℝ) ^ (k + 3) * Lk gates v k) := by
  obtain ⟨hd0, -, -⟩ := delta_facts gates δ' hδ
  obtain ⟨-, -, hl⟩ := lamOf_spec (Pk gates v k) (hk gates δ' v k) (mK gates δ' k) (h_le_m gates δ' hv hδ v hkkt k hk')
  have eH : Hk gates δ' v k = 2 * (qpDelta gates δ' : ℝ) ^ (k + 3) * hk gates δ' v k := by
    unfold hk; field_simp
  unfold lamK; rw [if_pos hk', eH, L_eq gates δ' hv hδ v hkkt k hk', y_eq gates δ' hv hδ v hkkt k hk']
  linear_combination (2 * (qpDelta gates δ' : ℝ) ^ (k + 3)) * hl

noncomputable def Cm (v : Fin (mV gates) → ℝ) (k j : ℕ) : ℝ := lamK gates δ' v k * Areal gates k j

theorem H_rec (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) (g : ℕ) (hg : g < gates.length) :
    Hk gates δ' v g = (qpDelta gates δ' : ℝ) ^ (nV gates + 1) * (if g = gates.length - 1 then 1 else 0) +
      ∑ k ∈ Finset.Ico (g + 1) gates.length, Cm gates δ' v k (g + 2) * Hk gates δ' v k := by
  have hvg : ∀ k, k < gates.length → (gateAt gates k).l < k + 2 ∧ (gateAt gates k).r < k + 2 := by
    intro k hk; rw [gateAt_eq gates k hk]; exact hv.2 k hk
  conv_lhs => unfold Hk
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (g + 1)) hg]
  rw [Finset.sum_eq_zero (s := Finset.Ico 0 (g + 1)) (fun k hk => by
    have := (Finset.mem_Ico.mp hk).2
    rw [Areal_zero gates k (g + 2) (hvg k (by omega)).1 (hvg k (by omega)).2 (by omega)]; ring), zero_add]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := (Finset.mem_Ico.mp hk).2
  unfold Cm
  linear_combination (-(Areal gates k (g + 2))) * lam_H gates δ' hv hδ v hkkt k hk'

theorem adj_match (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) :
    ∀ d, d ≤ gates.length → ∀ j, (qpDelta gates δ' : ℝ) ^ (nV gates + 1) * adjD (Cm gates δ' v) gates.length d j =
      (qpDelta gates δ' : ℝ) ^ (nV gates + 1) * (if j = gates.length + 1 then 1 else 0) +
        ∑ k ∈ Finset.Ico (gates.length - d) gates.length, Cm gates δ' v k j * Hk gates δ' v k := by
  intro d
  induction d with
  | zero => intro _ j; simp [adjD]
  | succ d ih =>
    intro hd j
    set g := gates.length - (d + 1) with hgdef
    have hg : g < gates.length := by omega
    have e1 : gates.length - d = g + 1 := by omega
    have hif : (if g + 2 = gates.length + 1 then (1:ℝ) else 0) = (if g = gates.length - 1 then 1 else 0) := by
      split_ifs with h1 h2 h2 <;> first | rfl | omega
    have h2 := ih (by omega) (g + 2)
    rw [e1, hif, ← H_rec gates δ' hv hδ v hkkt g hg] at h2
    have h1 := ih (by omega) j
    rw [e1] at h1
    simp only [adjD]
    rw [← hgdef, mul_add, h1, mul_left_comm, h2, Finset.sum_eq_sum_Ico_succ_bot hg]; ring

theorem grad_input (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) (j : ℕ) (hj : j < 2) (hi : j < mV gates) :
    sourceGradient (fghsQuad gates δ') v ⟨j, hi⟩ =
      (qpDelta gates δ' : ℝ) ^ (nV gates + 1) * adjD (Cm gates δ' v) gates.length gates.length j := by
  have hn : nV gates = gates.length + 2 := rfl
  have hN : 0 < gates.length := List.length_pos_iff.mpr hv.1
  rw [adj_match gates δ' hv hδ v hkkt _ le_rfl j, Nat.sub_self, ← Finset.range_eq_Ico,
    grad_y gates δ' v hv.2 j (by omega) hi, if_neg (by omega), if_neg (by omega)]
  simp only [mul_zero, zero_add]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  unfold Cm
  linear_combination (-(Areal gates k j)) * lam_H gates δ' hv hδ v hkkt k hk'

end BPAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

namespace BPAux

variable (gates : List TLGate) (δ' : ℚ)

noncomputable def piK (v : Fin (mV gates) → ℝ) (k : ℕ) : ℝ := piOf (Pk gates v k) (mK gates δ' k)

noncomputable def actP (v : Fin (mV gates) → ℝ) (k : ℕ) : ℝ :=
  if k < gates.length then actOf (Pk gates v k + piK gates δ' v k) (mK gates δ' k) else 0

noncomputable def actM (v : Fin (mV gates) → ℝ) (k : ℕ) : ℝ :=
  if k < gates.length then actOf (Pk gates v k + -piK gates δ' v k) (mK gates δ' k) else 0

theorem in_S (hv : TLValid gates) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) (α : ℕ → ℝ)
    (hα : ∀ k, α k = actP gates δ' v k ∨ α k = actM gates δ' v k) :
    (fun j : Fin 2 => adjD (fun k j => α k * Areal gates k j) gates.length gates.length j) ∈
      {u | ∃ π : ℕ → ℝ, (∀ k, |π k| ≤ (δ' : ℝ)) ∧
        DifferentiableAt ℝ (tlOutput gates π) (fun i => v (inIdx gates i)) ∧
        u = fun j => fderiv ℝ (tlOutput gates π) (fun i => v (inIdx gates i)) (Pi.single j 1)} := by
  classical
  obtain ⟨t0, t1, t2, -⟩ := th_facts gates δ' hδ
  have hK := K_ge gates
  let σ : ℕ → ℝ := fun k => if k < gates.length then (if α k = actP gates δ' v k then piK gates δ' v k else -piK gates δ' v k) else 0
  let r : ℕ → ℝ := fun j => thK gates δ' ^ (gates.length + 1 - j)
  let off : ℕ → ℝ := fun k => offOf (Pk gates v k + σ k) (mK gates δ' k)
  have hσabs : ∀ k < gates.length, |σ k| ≤ 4 * mK gates δ' k := by
    intro k hk
    have := piOf_abs (Pk gates v k) (mK gates δ' k) (m_facts gates δ' hδ k hk).1.le
    simp only [σ, if_pos hk]; split_ifs
    · exact this
    · rw [abs_neg]; exact this
  have hσ : ∀ k, |σ k| ≤ (δ' : ℝ) := by
    intro k
    by_cases hk : k < gates.length
    · exact (hσabs k hk).trans (m_facts gates δ' hδ k hk).2.2
    · simp only [σ, if_neg hk, abs_zero]; exact_mod_cast hδ.le
  have hy : (fun i : Fin 2 => v (inIdx gates i)) = fun i : Fin 2 => vN gates v i := by
    funext i
    have : (i : ℕ) < mV gates := by unfold mV nV; omega
    simp only [vN, dif_pos this]; rfl
  have hvg : ∀ k, k < gates.length → (gateAt gates k).l < k + 2 ∧ (gateAt gates k).r < k + 2 := by
    intro k hk; rw [gateAt_eq gates k hk]; exact hv.2 k hk
  have hdev : ∀ k < gates.length, |((gateAt gates k).a : ℝ)| * r (gateAt gates k).l +
      |((gateAt gates k).b : ℝ)| * r (gateAt gates k).r ≤ mK gates δ' k := by
    intro k hk
    have h1 : r (gateAt gates k).l ≤ thK gates δ' ^ (gates.length - k) :=
      pow_le_pow_of_le_one t0.le t1 (by have := (hvg k hk).1; omega)
    have h2 : r (gateAt gates k).r ≤ thK gates δ' ^ (gates.length - k) :=
      pow_le_pow_of_le_one t0.le t1 (by have := (hvg k hk).2; omega)
    have hab := abc_le gates k hk
    have hc := abs_nonneg ((gateAt gates k).c : ℝ)
    have ha := abs_nonneg ((gateAt gates k).a : ℝ)
    have hb := abs_nonneg ((gateAt gates k).b : ℝ)
    have he : 0 ≤ thK gates δ' ^ (gates.length - k) := by positivity
    unfold mK
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hnext : ∀ k < gates.length, ∀ Q : ℝ, |Q - (((gateAt gates k).a : ℝ) * vN gates v (gateAt gates k).l +
      (gateAt gates k).b * vN gates v (gateAt gates k).r + (gateAt gates k).c + σ k)| ≤ mK gates δ' k →
        |clip Q - vN gates v (k + 2)| ≤ r (k + 2) := by
    intro k hk Q hQ
    change |Q - (Pk gates v k + σ k)| ≤ _ at hQ
    rw [y_eq gates δ' hv hδ v hkkt k hk]
    have hl := clip_lip Q (Pk gates v k - BPAux.hk gates δ' v k)
    have hh := h_le_m gates δ' hv hδ v hkkt k hk
    have hs := hσabs k hk
    have tri : |Q - (Pk gates v k - BPAux.hk gates δ' v k)| ≤
        |Q - (Pk gates v k + σ k)| + |σ k| + |BPAux.hk gates δ' v k| := by
      have := abs_add_le (Q - (Pk gates v k + σ k)) (σ k)
      have := abs_add_le (Q - (Pk gates v k + σ k) + σ k) (BPAux.hk gates δ' v k)
      rw [show Q - (Pk gates v k - BPAux.hk gates δ' v k) = Q - (Pk gates v k + σ k) + σ k + BPAux.hk gates δ' v k by ring]
      linarith
    have em : mK gates δ' k = bigK gates * thK gates δ' * thK gates δ' ^ (gates.length + 1 - (k + 2)) := by
      unfold mK; rw [show gates.length - k = (gates.length + 1 - (k + 2)) + 1 by omega, pow_succ]; ring
    have hp : 0 ≤ thK gates δ' ^ (gates.length + 1 - (k + 2)) := by positivity
    have : 6 * mK gates δ' k ≤ r (k + 2) := by
      rw [em]; simp only [r]; nlinarith
    linarith
  have hreg : ∀ k < gates.length, ∀ Q : ℝ, |Q - (((gateAt gates k).a : ℝ) * vN gates v (gateAt gates k).l +
      (gateAt gates k).b * vN gates v (gateAt gates k).r + (gateAt gates k).c + σ k)| ≤ mK gates δ' k →
        clip Q = α k * Q + off k := by
    intro k hk Q hQ
    change |Q - (Pk gates v k + σ k)| ≤ _ at hQ
    obtain ⟨m0, m1, -⟩ := m_facts gates δ' hδ k hk
    by_cases h : α k = actP gates δ' v k
    · have e : σ k = piK gates δ' v k := by simp only [σ, if_pos hk, if_pos h]
      rw [e] at hQ
      simp only [off, e]
      rw [h, regime _ _ Q m0 (margin_pos _ _ m0 m1) hQ]
      simp only [actP, if_pos hk, piK]
    · have h' : α k = actM gates δ' v k := (hα k).resolve_left h
      have e : σ k = -piK gates δ' v k := by simp only [σ, if_pos hk, if_neg h]
      rw [e] at hQ
      simp only [off, e]
      rw [h', regime _ _ Q m0 (margin_neg _ _ m0 m1) hQ]
      simp only [actM, if_pos hk, piK]
  have hr0 : 0 < r 0 := by simp only [r]; positivity
  have hr1 : 0 < r 1 := by simp only [r]; positivity
  obtain ⟨hD, hG⟩ := grad_mem gates hv.2 σ (vN gates v) r (mK gates δ') α off hdev hnext hreg hr0 hr1
  refine ⟨σ, hσ, ?_, ?_⟩
  · rw [hy]; exact hD
  · rw [hy, hG]

theorem main (ε : ℚ) (hv : TLValid gates) (hε : 0 < ε) (hδ : 0 < δ') (v : Fin (mV gates) → ℝ)
    (hkkt : QuadraticKKT (fghsQuad gates δ') v) :
    ∃ u ∈ circuitGrad gates δ' (fun i => v (inIdx gates i)), BoxSigns u (fun i => v (inIdx gates i)) ε := by
  classical
  let F : (ℕ → ℝ) → (Fin 2 → ℝ) := fun α j => adjD (fun k j => α k * Areal gates k j) gates.length gates.length j
  have aff : ∀ (α : ℕ → ℝ) (t : ℕ), ∃ U W : Fin 2 → ℝ, ∀ x : ℝ, F (Function.update α t x) = U + x • W := by
    intro α t
    have := fun j : Fin 2 => adjD_affine (Areal gates) α gates.length t gates.length le_rfl j
    choose U W hUW _ using this
    exact ⟨U, W, fun x => funext fun j => by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact hUW j x⟩
  refine ⟨F (lamK gates δ' v), ?_, ?_⟩
  · unfold circuitGrad
    refine convex_mix F aff _ (actP gates δ' v) (actM gates δ' v) (in_S gates δ' hv hδ v hkkt) gates.length
      (lamK gates δ' v) (fun k hk => Or.inl ?_) (fun k hk => ?_)
    · simp only [lamK, actP, if_neg (not_lt.mpr hk)]
    · obtain ⟨m0, m1, -⟩ := m_facts gates δ' hδ k hk
      obtain ⟨l0, l1, -⟩ := lamOf_spec (Pk gates v k) (BPAux.hk gates δ' v k) (mK gates δ' k)
        (h_le_m gates δ' hv hδ v hkkt k hk)
      refine ⟨lamK gates δ' v k, ?_, ?_, ?_⟩
      · simp only [lamK, if_pos hk]; exact l0
      · simp only [lamK, if_pos hk]; exact l1
      · simp only [lamK, actP, actM, if_pos hk, piK]
        exact (mix_act _ _ _ m0 m1).symm
  · have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨hd0, -, -⟩ := delta_facts gates δ' hδ
    have hp : 0 < (qpDelta gates δ' : ℝ) ^ (nV gates + 1) := by positivity
    refine ⟨fun i => hkkt.1 (inIdx gates i), fun i => ?_⟩
    have hi : (i : ℕ) < mV gates := by unfold mV nV; omega
    have hg := grad_input gates δ' hv hδ v hkkt i i.isLt hi
    obtain ⟨k1, k2⟩ := kkt_at gates δ' v hkkt i hi
    have hvn : vN gates v i = v (inIdx gates i) := by simp only [vN, dif_pos hi]; rfl
    rw [hvn, hg] at k1 k2
    have hu : F (lamK gates δ' v) i = adjD (Cm gates δ' v) gates.length gates.length i := rfl
    rw [hu]
    exact ⟨fun h => by linarith [sign_le _ _ hp (k1 h)], fun h => by linarith [sign_ge _ _ hp (k2 h)]⟩

end BPAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

theorem solution (gates : List TLGate) (ε δ' : ℚ) (hv : TLValid gates) (hε : 0 < ε)
    (hδ : 0 < δ') (v : Fin (mV gates) → ℝ) (hkkt : QuadraticKKT (fghsQuad gates δ') v) :
    ∃ u ∈ circuitGrad gates δ' (fun i => v (inIdx gates i)),
      BoxSigns u (fun i => v (inIdx gates i)) ε :=
  BPAux.main gates δ' ε hv hε hδ v hkkt
