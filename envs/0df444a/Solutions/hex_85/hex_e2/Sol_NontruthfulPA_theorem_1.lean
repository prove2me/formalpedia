-- Prove2me | solution 1 for NontruthfulPA.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:51:07.557485+00:00
-- url     : https://prove2.me/submissions/fdc25d28-90ed-4856-bb0a-8df38af8174d

import Mathlib
import Definitions.hex_fa.hex_68.Def_NontruthfulPA_Model
import Definitions.hex_06.hex_63.Def_NontruthfulPA_PessimalProfile
import Definitions.hex_84.hex_a6.Def_NontruthfulPA_GSPImage

open NontruthfulPA

open NontruthfulPA

theorem vcgEq_payV_ext {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (r : ℕ) :
    payV k α c r = ∑ t ∈ Finset.Ico r n, (α t - α (t + 1)) * c (t + 1) := by
  unfold payV
  apply Finset.sum_subset
  · intro t ht
    simp only [Finset.mem_Ico] at ht ⊢
    omega
  · intro t ht hnt
    simp only [Finset.mem_Ico] at ht hnt
    have h1 : α t = 0 := hα.2.2 t (by omega)
    have h2 : α (t + 1) = 0 := hα.2.2 (t + 1) (by omega)
    simp [h1, h2]

theorem vcgEq_dev_down {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (i r : ℕ) (x : ℝ) (hir : i < r) :
    payV k α (devBids c i r x) r = payV k α c r := by
  rw [vcgEq_payV_ext hkn hα, vcgEq_payV_ext hkn hα]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Finset.mem_Ico] at ht
  have : devBids c i r x (t + 1) = c (t + 1) := by
    simp only [devBids, insertRank, removeRank]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1
  rw [this]

theorem vcgEq_dev_up {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (i r : ℕ) (x : ℝ) (hri : r < i) (hin : i ≤ n) :
    payV k α (devBids c i r x) r =
      (α r - α (r + 1)) * c r +
        ∑ t ∈ Finset.Ico (r + 1) i, (α t - α (t + 1)) * c t + payV k α c i := by
  rw [vcgEq_payV_ext hkn hα, vcgEq_payV_ext hkn hα,
    ← Finset.sum_Ico_consecutive _ hri.le hin, Finset.sum_eq_sum_Ico_succ_bot hri]
  have e1 : devBids c i r x (r + 1) = c r := by
    simp only [devBids, insertRank, removeRank]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1
  rw [e1]
  have e2 : ∑ t ∈ Finset.Ico (r + 1) i, (α t - α (t + 1)) * devBids c i r x (t + 1) =
      ∑ t ∈ Finset.Ico (r + 1) i, (α t - α (t + 1)) * c t := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_Ico] at ht
    simp only [devBids, insertRank, removeRank]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2
  have e3 : ∑ t ∈ Finset.Ico i n, (α t - α (t + 1)) * devBids c i r x (t + 1) =
      ∑ t ∈ Finset.Ico i n, (α t - α (t + 1)) * c (t + 1) := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_Ico] at ht
    simp only [devBids, insertRank, removeRank]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 2
  rw [e2, e3]

theorem vcgEq_down_diff {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (i j : ℕ) (hij : i < j) (hjn : j ≤ n) :
    payV k α c i = (α i - α (i + 1)) * c (i + 1) +
      ∑ t ∈ Finset.Ico (i + 1) j, (α t - α (t + 1)) * c (t + 1) + payV k α c j := by
  rw [vcgEq_payV_ext hkn hα, vcgEq_payV_ext hkn hα,
    ← Finset.sum_Ico_consecutive _ hij.le hjn, Finset.sum_eq_sum_Ico_succ_bot hij]

theorem pp_vcg_iff {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Antitone b) :
    IsPDEquilibrium (payV k α) β v b (Equiv.refl (Fin n)) ↔
      ((∀ i j : Fin n, j < i →
          (β j - β i) * v i - ∑ t ∈ Finset.Ico ((j : ℕ) + 1) i, (α t - α (t + 1)) * padBids b t
            ≤ (α j - α (j + 1)) * padBids b j) ∧
        (∀ i j : Fin n, i < j →
          (α i - α (i + 1)) * padBids b (i + 1) ≤
            (β i - β j) * v i -
              ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1))) := by
  have hrank : rankBids (Equiv.refl (Fin n)) b = padBids b := rfl
  have key : ∀ i r : Fin n,
      (β r * v i - payV k α (devBids (padBids b) i r (b i)) r ≤
        β i * v i - payV k α (padBids b) i) ↔
      ((r < i → (β r - β i) * v i -
          ∑ t ∈ Finset.Ico ((r : ℕ) + 1) i, (α t - α (t + 1)) * padBids b t
            ≤ (α r - α (r + 1)) * padBids b r) ∧
        (i < r → (α i - α (i + 1)) * padBids b (i + 1) ≤
            (β i - β r) * v i -
              ∑ t ∈ Finset.Ico ((i : ℕ) + 1) r, (α t - α (t + 1)) * padBids b (t + 1))) := by
    intro i r
    rcases lt_trichotomy (r : ℕ) i with h | h | h
    · have hri : r < i := h
      have hir : ¬ i < r := fun h' => absurd (lt_trans h' hri) (lt_irrefl _)
      rw [vcgEq_dev_up hkn hα _ i r _ h i.isLt.le]
      simp only [hri, hir, true_implies, false_implies, and_true]
      constructor <;> intro H <;> linarith
    · have hri : r = i := Fin.ext h
      subst hri
      simp only [lt_irrefl, false_implies, and_self, iff_true]
      apply le_of_eq
      rw [vcgEq_payV_ext hkn hα, vcgEq_payV_ext hkn hα]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      simp only [Finset.mem_Ico] at ht
      simp only [devBids, insertRank, removeRank]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 2
    · have hir : i < r := h
      have hri : ¬ r < i := fun h' => absurd (lt_trans h' hir) (lt_irrefl _)
      rw [vcgEq_dev_down hkn hα _ i r _ h, vcgEq_down_diff hkn hα _ i r h r.isLt.le]
      simp only [hri, hir, true_implies, false_implies, true_and]
      constructor <;> intro H <;> linarith
  constructor
  · rintro ⟨-, -, hdev⟩
    rw [hrank] at hdev
    refine ⟨fun i j hji => ((key i j).1 (hdev i j)).1 hji,
      fun i j hij => ((key i j).1 (hdev i j)).2 hij⟩
  · rintro ⟨h23, h24⟩
    refine ⟨hb0, fun i j hij => hb hij.le, ?_⟩
    intro i r
    rw [hrank]
    exact (key i r).2 ⟨h23 i r, h24 i r⟩

theorem pp_down24 {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Antitone b)
    (hloc : ∀ (t : ℕ) (h : t + 1 < n),
      (α t - α (t + 1)) * padBids b (t + 1) ≤ (β t - β (t + 1)) * v ⟨t, Nat.lt_of_succ_lt h⟩) :
    ∀ i j : Fin n, i < j →
      (α i - α (i + 1)) * padBids b (i + 1) ≤
        (β i - β j) * v i -
          ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1) := by
  intro i j hij
  obtain ⟨hpos, hmono, hzero⟩ := hβ
  have hβd : ∀ t, β (t + 1) ≤ β t := by
    intro t
    by_cases h1 : t + 1 < k
    · exact hmono t (t + 1) (Nat.le_succ t) h1
    · rw [hzero (t + 1) (by omega)]
      by_cases h2 : t < k
      · exact (hpos t h2).le
      · rw [hzero t (by omega)]
  have hij' : (i : ℕ) < j := hij
  have hsum : ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1) ≤
      ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (β t - β (t + 1)) * v i := by
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_Ico] at ht
    have ht1 : t + 1 < n := by have := j.isLt; omega
    refine (hloc t ht1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hβd t))
    exact hv (show i ≤ (⟨t, by omega⟩ : Fin n) from Fin.le_iff_val_le_val.mpr (by simp; omega))
  have htel : ∀ m : ℕ, ∑ t ∈ Finset.Ico ((i : ℕ) + 1) ((i : ℕ) + 1 + m), (β t - β (t + 1)) =
      β ((i : ℕ) + 1) - β ((i : ℕ) + 1 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
      ring
  have hj : (j : ℕ) = (i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)) := by omega
  have htel' : ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (β t - β (t + 1)) * v i =
      (β ((i : ℕ) + 1) - β j) * v i := by
    rw [← Finset.sum_mul, hj, htel]
  have h0 := hloc i (by have := j.isLt; omega)
  have hvi : v ⟨(i : ℕ), _⟩ = v i := rfl
  rw [hvi] at h0
  linarith

lemma posVec_nonneg {k : ℕ} {β : ℕ → ℝ} (hβ : IsPosVec k β) (i : ℕ) : 0 ≤ β i := by
  rcases lt_or_ge i k with h | h
  · exact (hβ.1 i h).le
  · exact (hβ.2.2 i h).ge

lemma posVec_anti {k : ℕ} {β : ℕ → ℝ} (hβ : IsPosVec k β) {i j : ℕ} (hij : i ≤ j) :
    β j ≤ β i := by
  rcases lt_or_ge j k with h | h
  · exact hβ.2.1 i j hij h
  · rw [hβ.2.2 j h]; exact posVec_nonneg hβ i

theorem pp_ef25 {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Antitone b)
    (h27 : ∀ (i : ℕ) (h : i + 1 < n),
      (β i - β (i + 1)) * v ⟨i + 1, h⟩ ≤ (α i - α (i + 1)) * padBids b (i + 1)) :
    ∀ i j : Fin n, j < i →
      (β j - β i) * v i -
          ∑ t ∈ Finset.Ico ((j : ℕ) + 1) i, (α t - α (t + 1)) * padBids b (t + 1)
        ≤ (α j - α (j + 1)) * padBids b (j + 1) := by
  intro i j hji
  have key : ∀ d : ℕ, (j : ℕ) + d ≤ i →
      (β j - β (j + d)) * v i ≤
        ∑ t ∈ Finset.Ico (j : ℕ) (j + d), (α t - α (t + 1)) * padBids b (t + 1) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hlt : (j : ℕ) + d + 1 < n := lt_of_le_of_lt hd i.isLt
      have h1 := h27 (j + d) hlt
      have hvle : v i ≤ v ⟨j + d + 1, hlt⟩ := hv (Fin.mk_le_mk.mpr hd)
      have hβd : 0 ≤ β (j + d) - β (j + d + 1) := sub_nonneg.mpr (posVec_anti hβ (by omega))
      have h2 : (β (j + d) - β (j + d + 1)) * v i ≤
          (β (j + d) - β (j + d + 1)) * v ⟨j + d + 1, hlt⟩ := mul_le_mul_of_nonneg_left hvle hβd
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      have := ih (by omega)
      nlinarith
  have hk := key ((i : ℕ) - j) (by omega)
  have hij : (j : ℕ) + ((i : ℕ) - j) = i := by omega
  rw [hij, Finset.sum_eq_sum_Ico_succ_bot (Fin.lt_def.mp hji)] at hk
  linarith

lemma pp_pad {n : ℕ} (x : Fin n → ℝ) {t : ℕ} (h : t < n) : padBids x t = x ⟨t, h⟩ := by
  simp [padBids, h]

theorem pp_main {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (hNE : IsPDEquilibrium (payV k α) β v b (Equiv.refl (Fin n))) :
    Antitone (pessimal α β v b) ∧ (∀ i, b i ≤ pessimal α β v b i) ∧
      IsPDEquilibrium (payV k α) β v (pessimal α β v b) (Equiv.refl (Fin n)) ∧
      ∀ (i : ℕ) (h : i + 1 < n),
        (β i - β (i + 1)) * v ⟨i + 1, h⟩ ≤ (α i - α (i + 1)) * pessimal α β v b ⟨i + 1, h⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · refine ⟨fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i h => absurd h (by omega)⟩
  set a := pessimalAux α β (padBids v) (b ⟨0, h0⟩) with ha
  have hp : ∀ i : Fin n, pessimal α β v b i = a i := fun i => rfl
  have hb0 : ∀ i, 0 ≤ b i := hNE.1
  have hb : Antitone b := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact hNE.2.1 i j h
  obtain ⟨h23, h24⟩ := (pp_vcg_iff hkn hα hβ hv0 hv hb0 hb).1 hNE
  have hαd : ∀ t, 0 ≤ α t - α (t + 1) := fun t => sub_nonneg.mpr (posVec_anti hα (Nat.le_succ t))
  have hβd : ∀ t, 0 ≤ β t - β (t + 1) := fun t => sub_nonneg.mpr (posVec_anti hβ (Nat.le_succ t))
  have hstep : ∀ m, a (m + 1) ≤ a m := by
    intro m
    rw [ha, pessimalAux]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have haanti : Antitone a := antitone_nat_of_succ_le hstep
  -- d * a (m+1) = min (d * a m) (β-difference * w m) when the α-step d is nonzero
  have hcap : ∀ m, α m ≠ α (m + 1) →
      (α m - α (m + 1)) * a (m + 1) =
        min ((α m - α (m + 1)) * a m) ((β m - β (m + 1)) * padBids v m) := by
    intro m hm
    have hd : 0 < α m - α (m + 1) := lt_of_le_of_ne (hαd m) (sub_ne_zero.mpr hm).symm
    rw [ha, pessimalAux, if_pos hm, ← ha, mul_min_of_nonneg _ _ hd.le,
      mul_div_cancel₀ _ hd.ne']
  have hloc : ∀ m, (α m - α (m + 1)) * a (m + 1) ≤ (β m - β (m + 1)) * padBids v m := by
    intro m
    by_cases hm : α m = α (m + 1)
    · rw [hm, sub_self, zero_mul]
      apply mul_nonneg (hβd m)
      unfold padBids; split_ifs
      · exact hv0 _
      · exact le_rfl
    · rw [hcap m hm]; exact min_le_right _ _
  have hle : ∀ (m : ℕ) (hm : m < n), b ⟨m, hm⟩ ≤ a m := by
    intro m
    induction m with
    | zero => intro hm; exact le_rfl
    | succ m ih =>
      intro hm
      have h1 : b ⟨m + 1, hm⟩ ≤ a m :=
        (hb (Fin.mk_le_mk.mpr (Nat.le_succ m))).trans (ih (by omega))
      by_cases hαm : α m = α (m + 1)
      · rw [ha, pessimalAux, if_neg (not_not.mpr hαm), ← ha]; exact h1
      · have hd : 0 < α m - α (m + 1) := lt_of_le_of_ne (hαd m) (sub_ne_zero.mpr hαm).symm
        have h2 := h24 ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        simp only [Finset.Ico_self, Finset.sum_empty, sub_zero] at h2
        rw [pp_pad b hm] at h2
        have h3 : (α m - α (m + 1)) * b ⟨m + 1, hm⟩ ≤ (α m - α (m + 1)) * a (m + 1) := by
          rw [hcap m hαm, pp_pad v (show m < n by omega)]
          exact le_min (mul_le_mul_of_nonneg_left h1 hd.le) h2
        exact le_of_mul_le_mul_left h3 hd
  have h27 : ∀ (i : ℕ) (h : i + 1 < n),
      (β i - β (i + 1)) * v ⟨i + 1, h⟩ ≤ (α i - α (i + 1)) * a (i + 1) := by
    intro i h
    have h2 := h23 ⟨i + 1, h⟩ ⟨i, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    simp only [Finset.Ico_self, Finset.sum_empty, sub_zero] at h2
    rw [pp_pad b (show i < n by omega)] at h2
    by_cases hαi : α i = α (i + 1)
    · rw [hαi, sub_self, zero_mul] at h2 ⊢; exact h2
    · rw [hcap i hαi, pp_pad v (show i < n by omega)]
      refine le_min (h2.trans (mul_le_mul_of_nonneg_left (hle i (by omega)) (hαd i))) ?_
      exact mul_le_mul_of_nonneg_left (hv (Fin.mk_le_mk.mpr (Nat.le_succ i))) (hβd i)
  have hpad : ∀ s (hs : s < n), padBids (pessimal α β v b) s = a s := fun s hs => by
    rw [pp_pad _ hs, hp]
  have hpanti : Antitone (pessimal α β v b) := fun i j hij => by
    rw [hp, hp]; exact haanti (Fin.le_iff_val_le_val.mp hij)
  have hpge : ∀ i, b i ≤ pessimal α β v b i := fun i => by rw [hp]; exact hle i i.isLt
  have hp0 : ∀ i, 0 ≤ pessimal α β v b i := fun i => (hb0 i).trans (hpge i)
  have h27' : ∀ (i : ℕ) (h : i + 1 < n),
      (β i - β (i + 1)) * v ⟨i + 1, h⟩ ≤
        (α i - α (i + 1)) * padBids (pessimal α β v b) (i + 1) := fun i h => by
    rw [hpad _ h]; exact h27 i h
  have hloc' : ∀ (t : ℕ) (h : t + 1 < n),
      (α t - α (t + 1)) * padBids (pessimal α β v b) (t + 1) ≤
        (β t - β (t + 1)) * v ⟨t, Nat.lt_of_succ_lt h⟩ := fun t h => by
    rw [hpad _ h, ← pp_pad v (Nat.lt_of_succ_lt h)]; exact hloc t
  have H24 := pp_down24 hkn hα hβ hv0 hv hp0 hpanti hloc'
  have H25 := pp_ef25 hkn hα hβ hv0 hv hp0 hpanti h27'
  refine ⟨hpanti, hpge, (pp_vcg_iff hkn hα hβ hv0 hv hp0 hpanti).2 ⟨fun i j hji => ?_, H24⟩,
    fun i h => by rw [hp]; exact h27 i h⟩
  have h1 := H25 i j hji
  have hji' : (j : ℕ) < i := hji
  have hs : ∑ t ∈ Finset.Ico ((j : ℕ) + 1) i,
        (α t - α (t + 1)) * padBids (pessimal α β v b) (t + 1) ≤
      ∑ t ∈ Finset.Ico ((j : ℕ) + 1) i, (α t - α (t + 1)) * padBids (pessimal α β v b) t := by
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_Ico] at ht
    have := i.isLt
    rw [hpad _ (by omega), hpad _ (by omega)]
    exact mul_le_mul_of_nonneg_left (hstep t) (hαd t)
  have hj : (α j - α (j + 1)) * padBids (pessimal α β v b) (j + 1) ≤
      (α j - α (j + 1)) * padBids (pessimal α β v b) j := by
    have := i.isLt
    rw [hpad _ (by omega), hpad _ (by omega)]
    exact mul_le_mul_of_nonneg_left (hstep j) (hαd j)
  linarith

/-- With `k ≤ n`, the α-VCG payment at rank `r` is the same sum taken up to `n`. -/
lemma payV_eq_sum_Ico_n {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (r : ℕ) :
    payV k α c r = ∑ t ∈ Finset.Ico r n, (α t - α (t + 1)) * c (t + 1) := by
  unfold payV
  apply Finset.sum_subset (Finset.Ico_subset_Ico_right hkn)
  intro t ht hnot
  simp only [Finset.mem_Ico, not_and, not_lt] at ht hnot
  rw [hα.2.2 t (hnot ht.1), hα.2.2 (t + 1) (by have := hnot ht.1; omega)]
  ring

/-- Difference of α-VCG payments between ranks `i ≤ j ≤ n`. -/
lemma payV_sub {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α) (c : ℕ → ℝ)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    payV k α c i - payV k α c j = ∑ t ∈ Finset.Ico i j, (α t - α (t + 1)) * c (t + 1) := by
  rw [payV_eq_sum_Ico_n hkn hα, payV_eq_sum_Ico_n hkn hα,
    ← Finset.sum_Ico_consecutive _ hij hjn]
  ring

theorem ef_iff {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Antitone b) :
    IsEnvyFree (payV k α) β v b (Equiv.refl (Fin n)) ↔
      ((∀ i j : Fin n, i < j →
          (α i - α (i + 1)) * padBids b (i + 1) ≤
            (β i - β j) * v i -
              ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1)) ∧
        (∀ i j : Fin n, j < i →
          (β j - β i) * v i -
              ∑ t ∈ Finset.Ico ((j : ℕ) + 1) i, (α t - α (t + 1)) * padBids b (t + 1)
            ≤ (α j - α (j + 1)) * padBids b (j + 1))) := by
  have hrank : rankBids (Equiv.refl (Fin n)) b = padBids b := rfl
  have key : ∀ i j : Fin n, i < j →
      payV k α (padBids b) i - payV k α (padBids b) j =
        (α i - α (i + 1)) * padBids b (i + 1) +
          ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1) := by
    intro i j hij
    rw [payV_sub hkn hα _ (Fin.lt_def.mp hij).le j.isLt.le,
      Finset.sum_eq_sum_Ico_succ_bot (Fin.lt_def.mp hij)]
  unfold IsEnvyFree
  simp only [hrank, Equiv.refl_apply]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hji => ?_⟩
    · have := h i j; have := key i j hij; linarith
    · have := h i j; have := key j i hji; linarith
  · rintro ⟨h24, h25⟩ i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := h24 i j hij; have := key i j hij; linarith
    · exact le_refl _
    · have := h25 i j hji; have := key j i hji; linarith

lemma l1_eq_reindex {n : ℕ} (pay : PayRule) (β : ℕ → ℝ) (v b : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsPDEquilibrium pay β v b σ ↔
      IsPDEquilibrium pay β (v ∘ σ.symm) (b ∘ σ.symm) (Equiv.refl (Fin n)) := by
  have hR : rankBids (Equiv.refl (Fin n)) (b ∘ σ.symm) = rankBids σ b := rfl
  unfold IsPDEquilibrium Orders
  rw [hR]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i => h0 _, fun i j hij => h1 _ _ (by simpa using hij), fun i r => ?_⟩
    simpa using h2 (σ.symm i) r
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i => by simpa using h0 (σ i), fun i j hij => by simpa using h1 (σ i) (σ j) hij,
      fun i r => by simpa using h2 (σ i) r⟩

lemma l1_ef_reindex {n : ℕ} (pay : PayRule) (β : ℕ → ℝ) (v b : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsEnvyFree pay β v b σ ↔
      IsEnvyFree pay β (v ∘ σ.symm) (b ∘ σ.symm) (Equiv.refl (Fin n)) := by
  have hR : rankBids (Equiv.refl (Fin n)) (b ∘ σ.symm) = rankBids σ b := rfl
  unfold IsEnvyFree
  rw [hR]
  constructor
  · intro h i j
    simpa using h (σ.symm i) (σ.symm j)
  · intro h i j
    simpa using h (σ i) (σ j)

theorem l1_main {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : NontruthfulPA.IsPosVec k α)
    (hβ : NontruthfulPA.IsPosVec k β)
    {v : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (h : ∃ (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      NontruthfulPA.IsEfficientEquilibrium (NontruthfulPA.payV k α) β v b σ) :
    ∃ (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      NontruthfulPA.IsEfficientEquilibrium (NontruthfulPA.payV k α) β v b σ ∧
        NontruthfulPA.IsEnvyFree (NontruthfulPA.payV k α) β v b σ := by
  obtain ⟨b, σ, hNE, hvσ⟩ := h
  have hNE' := (l1_eq_reindex _ β v b σ).1 hNE
  have hv0' : ∀ i, 0 ≤ (v ∘ σ.symm) i := fun i => hv0 _
  have hv' : Antitone (v ∘ σ.symm) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hvσ (σ.symm i) (σ.symm j) (by simpa using hlt)
  obtain ⟨hA, -, hE, h27⟩ := pp_main hkn hα hβ hv0' hv' hNE'
  set c := pessimal α β (v ∘ σ.symm) (b ∘ σ.symm) with hc
  have hcc : (c ∘ σ) ∘ σ.symm = c := by funext i; simp
  refine ⟨c ∘ σ, σ, ⟨?_, hvσ⟩, ?_⟩
  · rw [l1_eq_reindex, hcc]; exact hE
  · rw [l1_ef_reindex, hcc]
    have hc0 : ∀ i, 0 ≤ c i := hE.1
    refine (ef_iff hkn hα hβ hv0' hv' hc0 hA).2
      ⟨((pp_vcg_iff hkn hα hβ hv0' hv' hc0 hA).1 hE).2, pp_ef25 hkn hα hβ hv0' hv' hc0 hA ?_⟩
    intro i hi
    rw [pp_pad c hi]
    exact h27 i hi


lemma efe_posVec_nonneg {k : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) (i : ℕ) : 0 ≤ α i := by
  rcases lt_or_ge i k with h | h
  · exact (hα.1 i h).le
  · exact (hα.2.2 i h).ge

lemma efe_posVec_step {k : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) (t : ℕ) :
    0 ≤ α t - α (t + 1) := by
  rcases lt_or_ge (t + 1) k with h | h
  · exact sub_nonneg.mpr (hα.2.1 t (t + 1) (Nat.le_succ t) h)
  · rw [hα.2.2 (t + 1) h]; simpa using efe_posVec_nonneg hα t

lemma efe_rank_step {n : ℕ} {σ : Equiv.Perm (Fin n)} {b : Fin n → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hσ : Orders σ b) (t : ℕ) : rankBids σ b (t + 1) ≤ rankBids σ b t := by
  unfold rankBids padBids
  by_cases h1 : t + 1 < n
  · have h0 : t < n := by omega
    rw [dif_pos h1, dif_pos h0]
    apply hσ
    simp [Fin.lt_def]
  · rw [dif_neg h1]
    split_ifs
    · exact hb0 _
    · exact le_rfl

lemma efe_dev_ge {n : ℕ} {σ : Equiv.Perm (Fin n)} {b : Fin n → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hσ : Orders σ b) (p r : ℕ) (x : ℝ) (t : ℕ) (ht : r < t) :
    rankBids σ b t ≤ devBids (rankBids σ b) p r x t := by
  unfold devBids insertRank removeRank
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs with h
  · have := efe_rank_step hb0 hσ (t - 1)
    rwa [show t - 1 + 1 = t by omega] at this
  · rw [show t - 1 + 1 = t by omega]

theorem efe_main {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) {σ : Equiv.Perm (Fin n)}
    (hb0 : ∀ i, 0 ≤ b i) (hσ : Orders σ b) :
    (IsEnvyFree (payV k α) β v b σ → IsPDEquilibrium (payV k α) β v b σ) ∧
      (IsEnvyFree (payS α) β v b σ → IsPDEquilibrium (payS α) β v b σ) := by
  constructor
  · intro hEF
    refine ⟨hb0, hσ, fun i r => ?_⟩
    have h := hEF i (σ.symm r)
    rw [Equiv.apply_symm_apply] at h
    have hp : payV k α (rankBids σ b) r ≤
        payV k α (devBids (rankBids σ b) (σ i) r (b i)) r := by
      unfold payV
      apply Finset.sum_le_sum
      intro t ht
      rw [Finset.mem_Ico] at ht
      exact mul_le_mul_of_nonneg_left (efe_dev_ge hb0 hσ _ _ _ _ (by omega))
        (efe_posVec_step hα t)
    linarith
  · intro hEF
    refine ⟨hb0, hσ, fun i r => ?_⟩
    have h := hEF i (σ.symm r)
    rw [Equiv.apply_symm_apply] at h
    have hp : payS α (rankBids σ b) r ≤
        payS α (devBids (rankBids σ b) (σ i) r (b i)) r := by
      unfold payS
      exact mul_le_mul_of_nonneg_left (efe_dev_ge hb0 hσ _ _ _ _ (by omega))
        (efe_posVec_nonneg hα _)
    linarith

lemma t1_pad_step {n : ℕ} {c : Fin n → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc : Antitone c) (t : ℕ) :
    padBids c (t + 1) ≤ padBids c t := by
  unfold padBids
  by_cases h1 : t + 1 < n
  · rw [dif_pos h1, dif_pos (by omega : t < n)]
    exact hc (Fin.mk_le_mk.mpr (Nat.le_succ t))
  · rw [dif_neg h1]
    split_ifs
    · exact hc0 _
    · exact le_rfl

lemma t1_pad_nonneg {n : ℕ} {c : Fin n → ℝ} (hc0 : ∀ i, 0 ≤ c i) (t : ℕ) : 0 ≤ padBids c t := by
  unfold padBids; split_ifs
  · exact hc0 _
  · exact le_rfl

lemma t1_P_nonneg {k n : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (r : ℕ) : 0 ≤ payV k α (padBids c) r := by
  unfold payV
  exact Finset.sum_nonneg fun t _ =>
    mul_nonneg (efe_posVec_step hα t) (t1_pad_nonneg hc0 _)

lemma t1_P_succ {k n : ℕ} {α : ℕ → ℝ} {c : Fin n → ℝ} {r : ℕ} (hr : r < k) :
    payV k α (padBids c) r =
      (α r - α (r + 1)) * padBids c (r + 1) + payV k α (padBids c) (r + 1) := by
  unfold payV
  rw [Finset.sum_eq_sum_Ico_succ_bot hr]

lemma t1_P_le {k n : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc : Antitone c) (r : ℕ) :
    payV k α (padBids c) r ≤ α r * padBids c (r + 1) := by
  induction h : k - r generalizing r with
  | zero =>
    have hr : k ≤ r := by omega
    have : payV k α (padBids c) r = 0 := by
      unfold payV; rw [Finset.Ico_eq_empty (by omega)]; simp
    rw [this, hα.2.2 r hr]; simp
  | succ d ih =>
    have hr : r < k := by omega
    have h1 := ih (r + 1) (by omega)
    have h2 := t1_pad_step hc0 hc (r + 1)
    have h3 : 0 ≤ α (r + 1) := efe_posVec_nonneg hα _
    rw [t1_P_succ hr]
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]

lemma t1_f_nonneg {k n : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (m : ℕ) :
    0 ≤ (if 1 ≤ m ∧ m ≤ k ∧ 0 < α (m - 1) then
      payV k α (padBids c) (m - 1) / α (m - 1) else 0) := by
  split_ifs with h
  · exact div_nonneg (t1_P_nonneg hα hc0 _) h.2.2.le
  · exact le_rfl

lemma t1_f_step {k n : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc : Antitone c) {m : ℕ} (hm : 1 ≤ m) :
    (if 1 ≤ m + 1 ∧ m + 1 ≤ k ∧ 0 < α (m + 1 - 1) then
      payV k α (padBids c) (m + 1 - 1) / α (m + 1 - 1) else 0) ≤
    (if 1 ≤ m ∧ m ≤ k ∧ 0 < α (m - 1) then
      payV k α (padBids c) (m - 1) / α (m - 1) else 0) := by
  by_cases hk : m + 1 ≤ k
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have ha1 : 0 < α (r + 1) := hα.1 _ (by omega)
    have ha0 : 0 < α r := hα.1 _ (by omega)
    simp only [Nat.add_sub_cancel]
    rw [if_pos ⟨by omega, hk, ha1⟩, if_pos ⟨by omega, by omega, ha0⟩]
    rw [div_le_div_iff₀ ha1 ha0, t1_P_succ (by omega : r < k)]
    have h1 := t1_P_le hα hc0 hc (r + 1)
    have h2 := t1_pad_step hc0 hc (r + 1)
    have h3 : 0 ≤ α r - α (r + 1) := efe_posVec_step hα r
    have h4 : payV k α (padBids c) (r + 1) ≤ α (r + 1) * padBids c (r + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 ha1.le]
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr h4)]
  · rw [if_neg (by omega)]
    exact t1_f_nonneg hα hc0 m

/-- The entry of `gspImage` at index `m ≥ 1`. -/
noncomputable def t1F (k : ℕ) (α : ℕ → ℝ) {n : ℕ} (c : Fin n → ℝ) (m : ℕ) : ℝ :=
  if 1 ≤ m ∧ m ≤ k ∧ 0 < α (m - 1) then payV k α (padBids c) (m - 1) / α (m - 1) else 0

lemma t1_gsp_eq {k n : ℕ} (α : ℕ → ℝ) (c : Fin n → ℝ) (i : Fin n) :
    gspImage k α c i = t1F k α c (if (i : ℕ) = 0 then 1 else i) := by
  unfold gspImage t1F; dsimp only; split_ifs <;> simp_all

lemma t1_F_mono {k n : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc : Antitone c) {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    t1F k α c (m + d) ≤ t1F k α c m := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (t1_f_step hα hc0 hc (by omega : 1 ≤ m + d)) ih

lemma t1_gsp_anti {k n : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc : Antitone c) : Antitone (gspImage k α c) := by
  intro i j hij
  rw [t1_gsp_eq, t1_gsp_eq]
  have hij' : (i : ℕ) ≤ j := hij
  have key : ∀ a b : ℕ, 1 ≤ a → a ≤ b → t1F k α c b ≤ t1F k α c a := fun a b ha hab => by
    have := t1_F_mono hα hc0 hc ha (b - a)
    rwa [Nat.add_sub_cancel' hab] at this
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · exact key 1 j le_rfl (by omega)
  · exact key i j (by omega) hij'

lemma t1_gsp_nonneg {k n : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (i : Fin n) : 0 ≤ gspImage k α c i := by
  rw [t1_gsp_eq]; exact t1_f_nonneg hα hc0 _

lemma t1_pay_eq {k n : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) {c : Fin n → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc : Antitone c) (r : ℕ) :
    payS α (padBids (gspImage k α c)) r = payV k α (padBids c) r := by
  unfold payS
  by_cases hr : r < k
  · have ha : 0 < α r := hα.1 r hr
    by_cases hn : r + 1 < n
    · rw [pp_pad _ hn, t1_gsp_eq]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      unfold t1F
      simp only [Nat.add_sub_cancel]
      rw [if_pos ⟨by omega, by omega, ha⟩]
      field_simp
    · have h0 : padBids c (r + 1) = 0 := by simp [padBids, hn]
      have h1 : padBids (gspImage k α c) (r + 1) = 0 := by simp [padBids, hn]
      have := t1_P_le hα hc0 hc r
      have := t1_P_nonneg hα hc0 r
      rw [h0] at *; rw [h1]; simp at *; linarith
  · have h0 : payV k α (padBids c) r = 0 := by
      unfold payV; rw [Finset.Ico_eq_empty (by omega)]; simp
    rw [h0, hα.2.2 r (by omega)]; simp

lemma t1_orders_refl {n : ℕ} {x : Fin n → ℝ} :
    Orders (Equiv.refl (Fin n)) x ↔ Antitone x := by
  constructor
  · intro h i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact h i j hlt
  · intro h i j hij; exact h hij.le

lemma t1_gsp_step {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {u c : Fin n → ℝ} (hu0 : ∀ i, 0 ≤ u i)
    (hE : IsEfficientEquilibrium (payV k α) β u c (Equiv.refl (Fin n)))
    (hEF : IsEnvyFree (payV k α) β u c (Equiv.refl (Fin n))) :
    IsEfficientEquilibrium (payS α) β u (gspImage k α c) (Equiv.refl (Fin n)) := by
  have hc0 : ∀ i, 0 ≤ c i := hE.1.1
  have hc : Antitone c := t1_orders_refl.1 hE.1.2.1
  refine ⟨?_, hE.2⟩
  apply (efe_main hkn hα hβ hu0 (t1_gsp_nonneg hα hc0)
    (t1_orders_refl.2 (t1_gsp_anti hα hc0 hc))).2
  intro i j
  have h := hEF i j
  show β j * u i - payS α (padBids (gspImage k α c)) j ≤
    β i * u i - payS α (padBids (gspImage k α c)) i
  rw [t1_pay_eq hα hc0 hc, t1_pay_eq hα hc0 hc]
  exact h

lemma t1_eff_reindex {n : ℕ} (pay : PayRule) (β : ℕ → ℝ) (v b : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsEfficientEquilibrium pay β v b σ ↔
      IsEfficientEquilibrium pay β (v ∘ σ.symm) (b ∘ σ.symm) (Equiv.refl (Fin n)) := by
  unfold IsEfficientEquilibrium
  rw [← l1_eq_reindex]
  refine and_congr_right fun _ => ⟨fun h i j hij => h _ _ (by simpa using hij),
    fun h i j hij => by simpa using h (σ i) (σ j) hij⟩

theorem solution {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : NontruthfulPA.IsPosVec k α)
    (hβ : NontruthfulPA.IsPosVec k β) (v : Fin n → ℝ) (hv0 : ∀ i, 0 ≤ v i)
    (h : NontruthfulPA.HasEfficientEquilibrium (NontruthfulPA.payV k α) β v) :
    NontruthfulPA.HasEfficientEquilibrium (NontruthfulPA.payS α) β v := by
  obtain ⟨b, σ, hE⟩ := h
  have hE1 := (t1_eff_reindex _ β v b σ).1 hE
  have hw0 : ∀ i, 0 ≤ (v ∘ σ.symm) i := fun i => hv0 _
  have hw : Antitone (v ∘ σ.symm) := t1_orders_refl.1 hE1.2
  obtain ⟨b2, ρ, hE2, hEF2⟩ := l1_main hkn hα hβ hw0 hw ⟨_, _, hE1⟩
  have hE3 := (t1_eff_reindex _ β _ b2 ρ).1 hE2
  have hEF3 := (l1_ef_reindex _ β _ b2 ρ).1 hEF2
  have hu0 : ∀ i, 0 ≤ (v ∘ σ.symm ∘ ρ.symm) i := fun i => hv0 _
  have hS := t1_gsp_step hkn hα hβ hu0 hE3 hEF3
  refine ⟨gspImage k α (b2 ∘ ρ.symm) ∘ (σ.trans ρ), σ.trans ρ, ?_⟩
  rw [t1_eff_reindex]
  have h1 : v ∘ (σ.trans ρ).symm = v ∘ σ.symm ∘ ρ.symm := by funext i; simp
  have h2 : (gspImage k α (b2 ∘ ρ.symm) ∘ (σ.trans ρ)) ∘ (σ.trans ρ).symm =
      gspImage k α (b2 ∘ ρ.symm) := by funext i; simp
  rw [h1, h2]
  exact hS
