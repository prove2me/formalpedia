-- Prove2me | solution 1 for TractableComposite.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T22:05:09.093289+00:00
-- url     : https://prove2.me/submissions/bf52bf28-04ab-43dd-a2f4-a53219c303fb

import Mathlib
import Definitions.hex_14.hex_c4.Def_TractableComposite_P
import Definitions.hex_bd.hex_6c.Def_TractableComposite_Q
import Definitions.hex_08.hex_c4.Def_TractableComposite_FJ
import Definitions.hex_d0.hex_be.Def_TractableComposite_gammaJ
import Definitions.hex_4e.hex_6f.Def_TractableComposite_liftS
import Definitions.hex_54.hex_92.Def_TractableComposite_Jof

open TractableComposite

namespace Prop1Helpers

private def weightSet {n : ℕ} (ai : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    Set (Fin (n + 1) → ℝ) :=
  {w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∑ k, w k * ai k = ai j}

private lemma stdBasis_mem_weightSet {n : ℕ} (ai : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (fun k => if k = j then (1 : ℝ) else 0) ∈ weightSet ai j := by
  refine ⟨fun k => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · simp
  · simp

private lemma weightSet_nonempty {n : ℕ} (ai : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (weightSet ai j).Nonempty :=
  ⟨_, stdBasis_mem_weightSet ai j⟩

private lemma weightSet_isCompact {n : ℕ} (ai : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    IsCompact (weightSet ai j) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : weightSet ai j ⊆ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
    intro w hw k _
    refine ⟨hw.1 k, ?_⟩
    have hle : w k ≤ ∑ m, w m :=
      Finset.single_le_sum (fun m _ => hw.1 m) (Finset.mem_univ k)
    linarith [hw.2.1]
  have hcl : IsClosed (weightSet ai j) := by
    have h1 : IsClosed {w : Fin (n + 1) → ℝ | ∀ k, 0 ≤ w k} := by
      have : {w : Fin (n + 1) → ℝ | ∀ k, 0 ≤ w k} = ⋂ k, {w | (0 : ℝ) ≤ w k} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
    have h2 : IsClosed {w : Fin (n + 1) → ℝ | ∑ k, w k = 1} :=
      isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const
    have h3 : IsClosed {w : Fin (n + 1) → ℝ | ∑ k, w k * ai k = ai j} :=
      isClosed_eq
        (continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const)
        continuous_const
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hcl hsub

private lemma liftS_eq_sSup_image {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (i : Fin d) (j : Fin (n + 1)) :
    liftS a u i j = sSup ((fun w => ∑ k, w k * u i k) '' weightSet (a i) j) := by
  unfold liftS weightSet
  congr 1
  ext y
  constructor
  · rintro ⟨w, h1, h2, h3, rfl⟩
    exact ⟨w, ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨w, h1, h2, h3, rfl⟩

private lemma liftS_attained {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (i : Fin d) (j : Fin (n + 1)) :
    ∃ w ∈ weightSet (a i) j, liftS a u i j = ∑ k, w k * u i k := by
  have hcont : Continuous (fun w : Fin (n + 1) → ℝ => ∑ k, w k * u i k) :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
  obtain ⟨w₀, hw₀, hmax⟩ := (weightSet_isCompact (a i) j).exists_isMaxOn
    (weightSet_nonempty (a i) j) hcont.continuousOn
  refine ⟨w₀, hw₀, ?_⟩
  rw [liftS_eq_sSup_image]
  apply le_antisymm
  · apply csSup_le ((weightSet_nonempty (a i) j).image _)
    rintro y ⟨w, hw, rfl⟩
    exact hmax hw
  · apply le_csSup
    · exact ((weightSet_isCompact (a i) j).image hcont).bddAbove
    · exact ⟨w₀, hw₀, rfl⟩

private lemma liftS_ge_of_weight {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (i : Fin d) (j : Fin (n + 1)) {w : Fin (n + 1) → ℝ} (hw : w ∈ weightSet (a i) j) :
    ∑ k, w k * u i k ≤ liftS a u i j := by
  have hcont : Continuous (fun w : Fin (n + 1) → ℝ => ∑ k, w k * u i k) :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
  rw [liftS_eq_sSup_image]
  exact le_csSup ((weightSet_isCompact (a i) j).image hcont).bddAbove ⟨w, hw, rfl⟩

private lemma le_liftS {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (i : Fin d) (j : Fin (n + 1)) :
    u i j ≤ liftS a u i j := by
  have h := liftS_ge_of_weight a u i j (stdBasis_mem_weightSet (a i) j)
  simpa using h

private lemma liftS_concave_comb {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (i : Fin d) (j : Fin (n + 1)) {w : Fin (n + 1) → ℝ} (hw : w ∈ weightSet (a i) j) :
    ∑ k, w k * liftS a u i k ≤ liftS a u i j := by
  choose v hv hveq using fun k => liftS_attained a u i k
  let w' : Fin (n + 1) → ℝ := fun m => ∑ k, w k * v k m
  have hw' : w' ∈ weightSet (a i) j := by
    refine ⟨fun m => Finset.sum_nonneg fun k _ => mul_nonneg (hw.1 k) ((hv k).1 m), ?_, ?_⟩
    · calc ∑ m, ∑ k, w k * v k m
          = ∑ k, ∑ m, w k * v k m := Finset.sum_comm
        _ = ∑ k, w k * ∑ m, v k m := by simp_rw [← Finset.mul_sum]
        _ = ∑ k, w k * 1 := by simp_rw [(hv _).2.1]
        _ = 1 := by simpa using hw.2.1
    · calc ∑ m, (∑ k, w k * v k m) * a i m
          = ∑ m, ∑ k, w k * (v k m * a i m) := by
              simp_rw [Finset.sum_mul, mul_assoc]
        _ = ∑ k, ∑ m, w k * (v k m * a i m) := Finset.sum_comm
        _ = ∑ k, w k * ∑ m, v k m * a i m := by simp_rw [← Finset.mul_sum]
        _ = ∑ k, w k * a i k := by simp_rw [(hv _).2.2]
        _ = a i j := hw.2.2
  calc ∑ k, w k * liftS a u i k
      = ∑ k, w k * ∑ m, v k m * u i m := by simp_rw [hveq]
    _ = ∑ k, ∑ m, w k * (v k m * u i m) := by simp_rw [Finset.mul_sum]
    _ = ∑ m, ∑ k, w k * (v k m * u i m) := Finset.sum_comm
    _ = ∑ m, w' m * u i m := by simp_rw [w', Finset.sum_mul, mul_assoc]
    _ ≤ liftS a u i j := liftS_ge_of_weight a u i j hw'

private lemma liftS_two_point {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d) {k₁ j k₂ : Fin (n + 1)}
    (h1 : k₁ < j) (h2 : j < k₂) :
    let t := (a i j - a i k₁) / (a i k₂ - a i k₁)
    (1 - t) * liftS a u i k₁ + t * liftS a u i k₂ ≤ liftS a u i j := by
  intro t
  have h12 : a i k₁ < a i k₂ := ha i (h1.trans h2)
  have h1j : a i k₁ < a i j := ha i h1
  have hj2 : a i j < a i k₂ := ha i h2
  have hden : 0 < a i k₂ - a i k₁ := sub_pos.mpr h12
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1j.le) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hne : k₁ ≠ k₂ := (h1.trans h2).ne
  let w : Fin (n + 1) → ℝ := fun k => (if k = k₁ then 1 - t else 0) + (if k = k₂ then t else 0)
  have hw : w ∈ weightSet (a i) j := by
    refine ⟨fun k => ?_, ?_, ?_⟩
    · dsimp [w]; split_ifs <;> linarith
    · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · have hsum : ∑ k, w k * a i k = (1 - t) * a i k₁ + t * a i k₂ := by
        simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      dsimp [t]
      field_simp [hden.ne']
      ring
  have h := liftS_concave_comb a u i j hw
  have hsum : ∑ k, w k * liftS a u i k = (1 - t) * liftS a u i k₁ + t * liftS a u i k₂ := by
    simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

private lemma zero_mem_Jof {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d) :
    (0 : Fin (n + 1)) ∈ Jof a u i := by
  classical
  rw [Jof, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨w, hw, hweq⟩ := liftS_attained a u i 0
  have hsum0 : ∑ k, w k * (a i k - a i 0) = 0 := by
    have : ∑ k, w k * (a i k - a i 0) = ∑ k, w k * a i k - (∑ k, w k) * a i 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [this, hw.2.1, hw.2.2]
    ring
  have hwzero : ∀ k, k ≠ 0 → w k = 0 := by
    intro k hk
    have hnn : ∀ m ∈ Finset.univ, 0 ≤ w m * (a i m - a i 0) := fun m _ =>
      mul_nonneg (hw.1 m) (sub_nonneg.mpr ((ha i).monotone (Fin.zero_le m)))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k (Finset.mem_univ k)
    have hpos : 0 < a i k - a i 0 := sub_pos.mpr (ha i (Fin.pos_iff_ne_zero.mpr hk))
    rcases mul_eq_zero.mp hterm with hwk | hdiff
    · exact hwk
    · linarith
  have hw0 : w 0 = 1 := by
    have hsum : ∑ k, w k = w 0 := by
      rw [Finset.sum_eq_single 0]
      · intro k _ hk; exact hwzero k hk
      · simp
    linarith [hw.2.1]
  rw [hweq]
  rw [Finset.sum_eq_single 0]
  · simp [hw0]
  · intro k _ hk; simp [hwzero k hk]
  · simp

private lemma last_mem_Jof {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d) :
    Fin.last n ∈ Jof a u i := by
  classical
  rw [Jof, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨w, hw, hweq⟩ := liftS_attained a u i (Fin.last n)
  have hsum0 : ∑ k, w k * (a i (Fin.last n) - a i k) = 0 := by
    have : ∑ k, w k * (a i (Fin.last n) - a i k) =
        (∑ k, w k) * a i (Fin.last n) - ∑ k, w k * a i k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [this, hw.2.1, hw.2.2]
    ring
  have hwzero : ∀ k, k ≠ Fin.last n → w k = 0 := by
    intro k hk
    have hnn : ∀ m ∈ Finset.univ, 0 ≤ w m * (a i (Fin.last n) - a i m) := fun m _ =>
      mul_nonneg (hw.1 m) (sub_nonneg.mpr ((ha i).monotone (Fin.le_last m)))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k (Finset.mem_univ k)
    have hlt : k < Fin.last n := lt_of_le_of_ne (Fin.le_last k) hk
    have hpos : 0 < a i (Fin.last n) - a i k := sub_pos.mpr (ha i hlt)
    rcases mul_eq_zero.mp hterm with hwk | hdiff
    · exact hwk
    · linarith
  have hwn : w (Fin.last n) = 1 := by
    have hsum : ∑ k, w k = w (Fin.last n) := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · intro k _ hk; exact hwzero k hk
      · simp
    linarith [hw.2.1]
  rw [hweq]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp [hwn]
  · intro k _ hk; simp [hwzero k hk]
  · simp

private lemma liftS_attained_support {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (i : Fin d) (j : Fin (n + 1)) {w : Fin (n + 1) → ℝ}
    (hw : w ∈ weightSet (a i) j) (heq : liftS a u i j = ∑ k, w k * u i k) :
    ∀ k, 0 < w k → k ∈ Jof a u i := by
  classical
  intro k hwk
  rw [Jof, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hsum_le : ∑ m, w m * liftS a u i m ≤ liftS a u i j := liftS_concave_comb a u i j hw
  have hnn : ∀ m ∈ Finset.univ, 0 ≤ w m * (liftS a u i m - u i m) := fun m _ =>
    mul_nonneg (hw.1 m) (sub_nonneg.mpr (le_liftS a u i m))
  have hsum_nonneg : 0 ≤ ∑ m, w m * (liftS a u i m - u i m) := Finset.sum_nonneg hnn
  have hsum_le0 : ∑ m, w m * (liftS a u i m - u i m) ≤ 0 := by
    have : ∑ m, w m * (liftS a u i m - u i m) =
        ∑ m, w m * liftS a u i m - ∑ m, w m * u i m := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hsum0 : ∑ m, w m * (liftS a u i m - u i m) = 0 := le_antisymm hsum_le0 hsum_nonneg
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k (Finset.mem_univ k)
  rcases mul_eq_zero.mp hterm with hwk0 | hdiff
  · linarith
  · linarith

private lemma bracket_props {n : ℕ} (Ji : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ Ji) (hn : Fin.last n ∈ Ji) {j : Fin (n + 1)} (hj : j ∉ Ji) :
    let l := (Ji.filter (· ≤ j)).sup id
    let r := (Ji.filter (j ≤ ·)).inf id
    l ∈ Ji ∧ l < j ∧ (∀ k ∈ Ji, k ≤ j → k ≤ l) ∧
    r ∈ Ji ∧ j < r ∧ (∀ k ∈ Ji, j ≤ k → r ≤ k) := by
  intro l r
  have hl_ne : (Ji.filter (· ≤ j)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, Fin.zero_le j⟩⟩
  have hr_ne : (Ji.filter (j ≤ ·)).Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨hn, Fin.le_last j⟩⟩
  obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ := Finset.exists_mem_eq_sup _ hl_ne id
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf _ hr_ne id
  have hl_eq : l = l₀ := hl₀_eq
  have hr_eq : r = r₀ := hr₀_eq
  have hl_mem : l ∈ Ji := hl_eq ▸ (Finset.mem_filter.mp hl₀_mem).1
  have hl_le : l ≤ j := hl_eq ▸ (Finset.mem_filter.mp hl₀_mem).2
  have hl_lt : l < j := lt_of_le_of_ne hl_le (fun h => hj (h ▸ hl_mem))
  have hr_mem : r ∈ Ji := hr_eq ▸ (Finset.mem_filter.mp hr₀_mem).1
  have hr_ge : j ≤ r := hr_eq ▸ (Finset.mem_filter.mp hr₀_mem).2
  have hr_gt : j < r := lt_of_le_of_ne hr_ge (fun h => hj (h ▸ hr_mem))
  refine ⟨hl_mem, hl_lt, ?_, hr_mem, hr_gt, ?_⟩
  · intro k hk hkj
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hk, hkj⟩)
  · intro k hk hjk
    exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hk, hjk⟩)

private lemma liftS_eq_gammaJ {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) :
    liftS a u = gammaJ a (Jof a u) u := by
  classical
  funext i j
  unfold gammaJ
  by_cases hj : j ∈ Jof a u i
  · rw [if_pos hj]
    have hmem := (Finset.mem_filter.mp hj).2
    exact hmem.symm
  · rw [if_neg hj]
    dsimp only
    set l := ((Jof a u i).filter (· ≤ j)).sup id
    set r := ((Jof a u i).filter (j ≤ ·)).inf id
    set γ := (a i j - a i l) / (a i r - a i l)
    obtain ⟨hl_mem, hl_lt, hl_max, hr_mem, hr_gt, hr_min⟩ :=
      bracket_props (Jof a u i) (zero_mem_Jof a u ha i) (last_mem_Jof a u ha i) hj
    have hul : u i l = liftS a u i l := (Finset.mem_filter.mp hl_mem).2
    have hur : u i r = liftS a u i r := (Finset.mem_filter.mp hr_mem).2
    have hlb : (1 - γ) * u i l + γ * u i r ≤ liftS a u i j := by
      rw [hul, hur]
      exact liftS_two_point a u ha i hl_lt hr_gt
    have hub : liftS a u i j ≤ (1 - γ) * u i l + γ * u i r := by
      have hlr : a i l < a i r := ha i (hl_lt.trans hr_gt)
      have hden : 0 < a i r - a i l := sub_pos.mpr hlr
      let slope := (u i r - u i l) / (a i r - a i l)
      let L : ℝ → ℝ := fun x => u i l + slope * (x - a i l)
      have hLl : L (a i l) = u i l := by simp [L]
      have hLr : L (a i r) = u i r := by
        dsimp [L, slope]; field_simp [hden.ne']; ring
      have hLj : L (a i j) = (1 - γ) * u i l + γ * u i r := by
        dsimp [L, slope, γ]; field_simp [hden.ne']; ring
      have hL_ge : ∀ k, k ≤ l ∨ r ≤ k → u i k ≤ L (a i k) := by
        intro k hk
        rcases hk with hkl | hrk
        · rcases eq_or_lt_of_le hkl with rfl | hk_lt
          · rw [hLl]
          · have h2 := liftS_two_point a u ha i hk_lt (hl_lt.trans hr_gt)
            set t := (a i l - a i k) / (a i r - a i k)
            have hkr : a i k < a i r := ha i (hk_lt.trans (hl_lt.trans hr_gt))
            have hkr_pos : 0 < a i r - a i k := sub_pos.mpr hkr
            have h1mt : 0 < 1 - t := by
              dsimp [t]
              rw [sub_pos, div_lt_one hkr_pos]
              exact sub_lt_sub_right hlr (a i k)
            have hLin : (1 - t) * L (a i k) + t * L (a i r) = L (a i l) := by
              dsimp [L, slope, t]
              field_simp [hden.ne', hkr_pos.ne']
              ring
            have hle1 : (1 - t) * u i k + t * u i r ≤ u i l := by
              have hu_le : u i k ≤ liftS a u i k := le_liftS a u i k
              rw [← hul, ← hur] at h2
              nlinarith
            have hle2 : (1 - t) * u i k ≤ (1 - t) * L (a i k) := by
              rw [hLl, hLr] at hLin
              linarith
            exact le_of_mul_le_mul_left hle2 h1mt
        · rcases eq_or_lt_of_le hrk with rfl | hr_lt
          · rw [hLr]
          · have h2 := liftS_two_point a u ha i (hl_lt.trans hr_gt) hr_lt
            set t := (a i r - a i l) / (a i k - a i l)
            have hlk : a i l < a i k := ha i ((hl_lt.trans hr_gt).trans hr_lt)
            have hlk_pos : 0 < a i k - a i l := sub_pos.mpr hlk
            have ht_pos : 0 < t := div_pos hden hlk_pos
            have hLin : (1 - t) * L (a i l) + t * L (a i k) = L (a i r) := by
              dsimp [L, slope, t]
              field_simp [hden.ne', hlk_pos.ne']
              ring
            have hle1 : (1 - t) * u i l + t * u i k ≤ u i r := by
              have hu_le : u i k ≤ liftS a u i k := le_liftS a u i k
              rw [← hul, ← hur] at h2
              nlinarith
            have hle2 : t * u i k ≤ t * L (a i k) := by
              rw [hLl, hLr] at hLin
              linarith
            exact le_of_mul_le_mul_left hle2 ht_pos
      obtain ⟨w, hw, hweq⟩ := liftS_attained a u i j
      rw [hweq, ← hLj]
      have hterm : ∀ k, w k * u i k ≤ w k * L (a i k) := by
        intro k
        rcases eq_or_lt_of_le (hw.1 k) with hwk0 | hwk_pos
        · simp [← hwk0]
        · have hkJ : k ∈ Jof a u i := liftS_attained_support a u i j hw hweq k hwk_pos
          have hkr : k ≤ l ∨ r ≤ k := by
            rcases le_total k j with hkj | hjk
            · exact Or.inl (hl_max k hkJ hkj)
            · exact Or.inr (hr_min k hkJ hjk)
          exact mul_le_mul_of_nonneg_left (hL_ge k hkr) (hw.1 k)
      calc ∑ k, w k * u i k
          ≤ ∑ k, w k * L (a i k) := Finset.sum_le_sum fun k _ => hterm k
        _ = ∑ k, (w k * (u i l - slope * a i l) + slope * (w k * a i k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [L]; ring
        _ = (∑ k, w k) * (u i l - slope * a i l) + slope * (∑ k, w k * a i k) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = L (a i j) := by
            rw [hw.2.1, hw.2.2]; dsimp [L]; ring
    exact le_antisymm hub hlb

private noncomputable def gammaRow {n : ℕ} (ai : Fin (n + 1) → ℝ)
    (Ji : Finset (Fin (n + 1))) (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j =>
    if j ∈ Ji then v j else
      let l := (Ji.filter (· ≤ j)).sup id
      let r := (Ji.filter (j ≤ ·)).inf id
      let γ := (ai j - ai l) / (ai r - ai l)
      (1 - γ) * v l + γ * v r

private lemma gammaRow_sum {n : ℕ} (ai : Fin (n + 1) → ℝ) (Ji : Finset (Fin (n + 1)))
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    gammaRow ai Ji (∑ k ∈ s, w k • v k) j = ∑ k ∈ s, w k * gammaRow ai Ji (v k) j := by
  unfold gammaRow
  by_cases hj : j ∈ Ji
  · simp [hj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [if_neg hj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    set l := (Ji.filter (· ≤ j)).sup id
    set r := (Ji.filter (j ≤ ·)).inf id
    set γ := (ai j - ai l) / (ai r - ai l)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

private lemma gammaRow_vtx_le {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d) (Ji : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ Ji) (hn : Fin.last n ∈ Ji) (k j : Fin (n + 1)) :
    gammaRow (a i) Ji (vtx a i k) j ≤ vtx a i k j := by
  unfold gammaRow
  by_cases hj : j ∈ Ji
  · simp [hj]
  · rw [if_neg hj]
    dsimp only
    set l := (Ji.filter (· ≤ j)).sup id
    set r := (Ji.filter (j ≤ ·)).inf id
    set γ := (a i j - a i l) / (a i r - a i l)
    obtain ⟨_, hl_lt, _, _, hr_gt, _⟩ := bracket_props Ji h0 hn hj
    have hlr : a i l < a i r := ha i (hl_lt.trans hr_gt)
    have hden : 0 < a i r - a i l := sub_pos.mpr hlr
    have hγ0 : 0 < γ := div_pos (sub_pos.mpr (ha i hl_lt)) hden
    have hγ1 : γ < 1 := (div_lt_one hden).mpr (by linarith [ha i hr_gt])
    have hlin : (1 - γ) * a i l + γ * a i r = a i j := by
      dsimp [γ]; field_simp [hden.ne']; ring
    unfold vtx
    by_cases hkl : k ≤ l
    · have h1 : min l k = k := min_eq_right hkl
      have h2 : min r k = k := min_eq_right (hkl.trans (hl_lt.trans hr_gt).le)
      have h3 : min j k = k := min_eq_right (hkl.trans hl_lt.le)
      rw [h1, h2, h3]; linarith
    · push Not at hkl
      by_cases hrk : r ≤ k
      · have h1 : min l k = l := min_eq_left ((hl_lt.trans hr_gt).le.trans hrk)
        have h2 : min r k = r := min_eq_left hrk
        have h3 : min j k = j := min_eq_left (hr_gt.le.trans hrk)
        rw [h1, h2, h3]; linarith
      · push Not at hrk
        have h1 : min l k = l := min_eq_left hkl.le
        have h2 : min r k = k := min_eq_right hrk.le
        rw [h1, h2]
        have hak_lt_ar : a i k < a i r := ha i hrk
        have hal_lt_ak : a i l < a i k := ha i hkl
        rcases le_total j k with hjk | hkj
        · rw [min_eq_left hjk]
          nlinarith
        · rw [min_eq_right hkj]
          nlinarith

private lemma gammaRow_vtx_eq_of_mem {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d) (Ji : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ Ji) (hn : Fin.last n ∈ Ji) {k : Fin (n + 1)} (hk : k ∈ Ji)
    (j : Fin (n + 1)) :
    gammaRow (a i) Ji (vtx a i k) j = vtx a i k j := by
  unfold gammaRow
  by_cases hj : j ∈ Ji
  · simp [hj]
  · rw [if_neg hj]
    dsimp only
    set l := (Ji.filter (· ≤ j)).sup id
    set r := (Ji.filter (j ≤ ·)).inf id
    set γ := (a i j - a i l) / (a i r - a i l)
    obtain ⟨_, hl_lt, hl_max, _, hr_gt, hr_min⟩ := bracket_props Ji h0 hn hj
    have hlr : a i l < a i r := ha i (hl_lt.trans hr_gt)
    have hden : 0 < a i r - a i l := sub_pos.mpr hlr
    have hlin : (1 - γ) * a i l + γ * a i r = a i j := by
      dsimp [γ]; field_simp [hden.ne']; ring
    unfold vtx
    rcases le_total k j with hkj | hjk
    · have hkl : k ≤ l := hl_max k hk hkj
      rw [min_eq_right hkl, min_eq_right (hkl.trans (hl_lt.trans hr_gt).le),
        min_eq_right (hkl.trans hl_lt.le)]
      ring
    · have hrk : r ≤ k := hr_min k hk hjk
      rw [min_eq_left ((hl_lt.trans hr_gt).le.trans hrk), min_eq_left hrk,
        min_eq_left (hr_gt.le.trans hrk)]
      exact hlin

private lemma gammaRow_vtx_lt_self_of_not_mem {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (ha : ∀ i, StrictMono (a i)) (i : Fin d) (Ji : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ Ji) (hn : Fin.last n ∈ Ji) {k : Fin (n + 1)} (hk : k ∉ Ji) :
    gammaRow (a i) Ji (vtx a i k) k < vtx a i k k := by
  unfold gammaRow
  rw [if_neg hk]
  dsimp only
  set l := (Ji.filter (· ≤ k)).sup id
  set r := (Ji.filter (k ≤ ·)).inf id
  set γ := (a i k - a i l) / (a i r - a i l)
  obtain ⟨_, hl_lt, _, _, hr_gt, _⟩ := bracket_props Ji h0 hn hk
  have hlr : a i l < a i r := ha i (hl_lt.trans hr_gt)
  have hden : 0 < a i r - a i l := sub_pos.mpr hlr
  have hγ0 : 0 < γ := div_pos (sub_pos.mpr (ha i hl_lt)) hden
  have hγ1 : γ < 1 := (div_lt_one hden).mpr (by linarith [ha i hr_gt])
  have hal_lt_ak : a i l < a i k := ha i hl_lt
  unfold vtx
  rw [min_eq_left hl_lt.le, min_eq_right hr_gt.le, min_self]
  nlinarith

private lemma mem_convexHull_range_iff {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Fin (n + 1) → E) (x : E) :
    x ∈ convexHull ℝ (Set.range f) ↔
      ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∑ k, w k • f k = x := by
  classical
  constructor
  · intro hx
    have hrange : Set.range f = ↑(Finset.univ.image f) := by ext y; simp
    rw [hrange, Finset.convexHull_eq] at hx
    rcases hx with ⟨w', hw'0, hw'1, hcm⟩
    choose pre hpre using fun y : Finset.univ.image f =>
      (Finset.mem_image.mp y.2)
    let w : Fin (n + 1) → ℝ := fun k =>
      ∑ y ∈ (Finset.univ.image f).attach, if pre y = k then w' y.1 else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro k
      exact Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact hw'0 y.1 y.2
        · exact le_refl 0
    · calc ∑ k, w k
          = ∑ y ∈ (Finset.univ.image f).attach, ∑ k : Fin (n + 1), if pre y = k then w' y.1 else 0 :=
            Finset.sum_comm
        _ = ∑ y ∈ (Finset.univ.image f).attach, w' y.1 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp
        _ = ∑ y ∈ Finset.univ.image f, w' y := Finset.sum_attach _ _
        _ = 1 := hw'1
    · calc ∑ k, w k • f k
          = ∑ k, ∑ y ∈ (Finset.univ.image f).attach, (if pre y = k then w' y.1 else 0) • f k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_smul]
        _ = ∑ y ∈ (Finset.univ.image f).attach, ∑ k : Fin (n + 1),
              (if pre y = k then w' y.1 else 0) • f k := Finset.sum_comm
        _ = ∑ y ∈ (Finset.univ.image f).attach, w' y.1 • y.1 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have : ∀ k, (if pre y = k then w' y.1 else 0) • f k =
                if pre y = k then w' y.1 • f k else 0 := by
              intro k; split_ifs <;> simp
            simp_rw [this]
            simp [(hpre y).2]
        _ = ∑ y ∈ Finset.univ.image f, w' y • y := Finset.sum_attach _ (fun y => w' y • y)
        _ = x := by
            rw [Finset.centerMass_eq_of_sum_1 _ id hw'1] at hcm
            simpa using hcm
  · rintro ⟨w, hw0, hw1, hsum⟩
    rw [← hsum]
    exact (convex_convexHull ℝ (Set.range f)).sum_mem (fun k _ => hw0 k) hw1
      (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩)

private lemma mem_convexHull_image_finset_iff {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Fin (n + 1) → E) (S : Finset (Fin (n + 1))) (x : E) :
    x ∈ convexHull ℝ (f '' (S : Set (Fin (n + 1)))) ↔
      ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, k ∉ S → w k = 0) ∧
        ∑ k, w k = 1 ∧ ∑ k, w k • f k = x := by
  classical
  constructor
  · intro hx
    rw [← Finset.coe_image, Finset.convexHull_eq] at hx
    rcases hx with ⟨w', hw'0, hw'1, hcm⟩
    choose pre hpre using fun y : S.image f => (Finset.mem_image.mp y.2)
    let w : Fin (n + 1) → ℝ := fun k =>
      ∑ y ∈ (S.image f).attach, if pre y = k then w' y.1 else 0
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro k
      exact Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact hw'0 y.1 y.2
        · exact le_refl 0
    · intro k hk
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [if_neg]
      intro heq
      exact hk (heq ▸ (hpre y).1)
    · calc ∑ k, w k
          = ∑ y ∈ (S.image f).attach, ∑ k : Fin (n + 1), if pre y = k then w' y.1 else 0 :=
            Finset.sum_comm
        _ = ∑ y ∈ (S.image f).attach, w' y.1 := by
            refine Finset.sum_congr rfl fun y _ => by simp
        _ = ∑ y ∈ S.image f, w' y := Finset.sum_attach _ _
        _ = 1 := hw'1
    · calc ∑ k, w k • f k
          = ∑ k, ∑ y ∈ (S.image f).attach, (if pre y = k then w' y.1 else 0) • f k := by
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_smul]
        _ = ∑ y ∈ (S.image f).attach, ∑ k : Fin (n + 1),
              (if pre y = k then w' y.1 else 0) • f k := Finset.sum_comm
        _ = ∑ y ∈ (S.image f).attach, w' y.1 • y.1 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have : ∀ k, (if pre y = k then w' y.1 else 0) • f k =
                if pre y = k then w' y.1 • f k else 0 := by
              intro k; split_ifs <;> simp
            simp_rw [this]
            simp [(hpre y).2]
        _ = ∑ y ∈ S.image f, w' y • y := Finset.sum_attach _ (fun y => w' y • y)
        _ = x := by
            rw [Finset.centerMass_eq_of_sum_1 _ id hw'1] at hcm
            simpa using hcm
  · rintro ⟨w, hw0, hsupp, hw1, hsum⟩
    have hsumS : ∑ k ∈ S, w k = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => hsupp k hk
    have hvecS : ∑ k ∈ S, w k • f k = x := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hsupp k hk]
    rw [← hvecS]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hw0 k) hsumS
      (fun k hk => subset_convexHull ℝ _ ⟨k, hk, rfl⟩)

private lemma liftS_mem_Q {d n : ℕ} (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (u : Fin d → Fin (n + 1) → ℝ) (hu : u ∈ P a) :
    liftS a u ∈ Q a := by
  intro i
  rw [mem_convexHull_range_iff]
  set s := liftS a u i
  have hs0 : s 0 = a i 0 := by
    have h0J : (0 : Fin (n + 1)) ∈ Jof a u i := zero_mem_Jof a u ha i
    have hu0_eq : u i 0 = s 0 := by
      classical
      exact (Finset.mem_filter.mp h0J).2
    have hP0 := hu i 0
    linarith
  have hsn : s (Fin.last n) = u i (Fin.last n) := by
    classical
    exact ((Finset.mem_filter.mp (last_mem_Jof a u ha i)).2).symm
  -- Define consecutive slopes μ m for m : Fin n
  let μ : Fin n → ℝ := fun m => (s m.succ - s m.castSucc) / (a i m.succ - a i m.castSucc)
  have hμ_anti : ∀ (m : ℕ) (hm : m + 1 < n),
      μ ⟨m + 1, hm⟩ ≤ μ ⟨m, Nat.lt_of_succ_lt hm⟩ := by
    intro m hm
    have hlt1 : (⟨m, by omega⟩ : Fin (n + 1)) < ⟨m + 1, by omega⟩ := by simp [Fin.lt_def]
    have hlt2 : (⟨m + 1, by omega⟩ : Fin (n + 1)) < ⟨m + 2, by omega⟩ := by simp [Fin.lt_def]
    have h2 := liftS_two_point a u ha i hlt1 hlt2
    dsimp only at h2
    have hda1 : 0 < a i ⟨m + 1, by omega⟩ - a i ⟨m, by omega⟩ := sub_pos.mpr (ha i hlt1)
    have hda2 : 0 < a i ⟨m + 2, by omega⟩ - a i ⟨m + 1, by omega⟩ := sub_pos.mpr (ha i hlt2)
    have hda12 : 0 < a i ⟨m + 2, by omega⟩ - a i ⟨m, by omega⟩ := sub_pos.mpr (ha i (hlt1.trans hlt2))
    dsimp only [μ, Fin.succ_mk, Fin.castSucc_mk]
    rw [div_le_div_iff₀ hda2 hda1]
    have hmul : (a i ⟨m + 2, by omega⟩ - a i ⟨m, by omega⟩) *
        ((1 - (a i ⟨m + 1, by omega⟩ - a i ⟨m, by omega⟩) /
            (a i ⟨m + 2, by omega⟩ - a i ⟨m, by omega⟩)) * s ⟨m, by omega⟩ +
          (a i ⟨m + 1, by omega⟩ - a i ⟨m, by omega⟩) /
            (a i ⟨m + 2, by omega⟩ - a i ⟨m, by omega⟩) * s ⟨m + 2, by omega⟩) ≤
        (a i ⟨m + 2, by omega⟩ - a i ⟨m, by omega⟩) * s ⟨m + 1, by omega⟩ :=
      mul_le_mul_of_nonneg_left h2 hda12.le
    have hsimp : (a i ⟨m + 2, by omega⟩ - a i ⟨m, by omega⟩) *
        ((1 - (a i ⟨m + 1, by omega⟩ - a i ⟨m, by omega⟩) /
            (a i ⟨m + 2, by omega⟩ - a i ⟨m, by omega⟩)) * s ⟨m, by omega⟩ +
          (a i ⟨m + 1, by omega⟩ - a i ⟨m, by omega⟩) /
            (a i ⟨m + 2, by omega⟩ - a i ⟨m, by omega⟩) * s ⟨m + 2, by omega⟩) =
        (a i ⟨m + 2, by omega⟩ - a i ⟨m + 1, by omega⟩) * s ⟨m, by omega⟩ +
          (a i ⟨m + 1, by omega⟩ - a i ⟨m, by omega⟩) * s ⟨m + 2, by omega⟩ := by
      field_simp [hda12.ne']
      ring
    linarith
  have hμ_last_nonneg : 0 ≤ μ ⟨n - 1, by omega⟩ := by
    dsimp only [μ]
    have hlt : (⟨n - 1, by omega⟩ : Fin n).castSucc < (⟨n - 1, by omega⟩ : Fin n).succ :=
      Fin.castSucc_lt_succ
    have hda : 0 < a i (⟨n - 1, by omega⟩ : Fin n).succ -
        a i (⟨n - 1, by omega⟩ : Fin n).castSucc := sub_pos.mpr (ha i hlt)
    apply div_nonneg _ hda.le
    have hsucc_eq : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by
      ext; simp; omega
    rw [hsucc_eq, hsn]
    obtain ⟨w, hw, hweq⟩ := liftS_attained a u i (⟨n - 1, by omega⟩ : Fin n).castSucc
    have hle : s (⟨n - 1, by omega⟩ : Fin n).castSucc ≤ u i (Fin.last n) := by
      calc s (⟨n - 1, by omega⟩ : Fin n).castSucc
          = ∑ k, w k * u i k := hweq
        _ ≤ ∑ k, w k * u i (Fin.last n) := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hu i k).1 (hw.1 k)
        _ = (∑ k, w k) * u i (Fin.last n) := (Finset.sum_mul ..).symm
        _ = u i (Fin.last n) := by rw [hw.2.1, one_mul]
    linarith
  have hμ_first_le_one : μ ⟨0, by omega⟩ ≤ 1 := by
    dsimp only [μ]
    have hlt : (⟨0, by omega⟩ : Fin n).castSucc < (⟨0, by omega⟩ : Fin n).succ :=
      Fin.castSucc_lt_succ
    have hda : 0 < a i (⟨0, by omega⟩ : Fin n).succ -
        a i (⟨0, by omega⟩ : Fin n).castSucc := sub_pos.mpr (ha i hlt)
    rw [div_le_one hda]
    have hcast0 : (⟨0, by omega⟩ : Fin n).castSucc = 0 := by ext; simp
    rw [hcast0, hs0]
    obtain ⟨w, hw, hweq⟩ := liftS_attained a u i (⟨0, by omega⟩ : Fin n).succ
    have hle : s (⟨0, by omega⟩ : Fin n).succ ≤ a i (⟨0, by omega⟩ : Fin n).succ := by
      calc s (⟨0, by omega⟩ : Fin n).succ
          = ∑ k, w k * u i k := hweq
        _ ≤ ∑ k, w k * a i k := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hu i k).2.2 (hw.1 k)
        _ = a i (⟨0, by omega⟩ : Fin n).succ := hw.2.2
    linarith
  -- Extend μ to Fin (n + 2): μext 0 = 1, μext (m+1) = μ m, μext (n+1) = 0
  let μext : ℕ → ℝ := fun m =>
    if m = 0 then 1
    else if h : m - 1 < n then μ ⟨m - 1, h⟩
    else 0
  have hμext_anti : ∀ m, m < n + 1 → μext (m + 1) ≤ μext m := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      simp [μext, show (0 : ℕ) < n by omega, hμ_first_le_one]
    · by_cases hmn : m < n
      · have h1 : μext m = μ ⟨m - 1, by omega⟩ := by
          simp [μext, hm0, show m - 1 < n by omega]
        have h2 : μext (m + 1) = μ ⟨m, hmn⟩ := by
          simp [μext, hmn]
        rw [h1, h2]
        have heq : (⟨m, hmn⟩ : Fin n) = ⟨(m - 1) + 1, by omega⟩ := by ext; simp; omega
        rw [heq]
        exact hμ_anti (m - 1) (by omega)
      · have hm_eq : m = n := by omega
        rw [hm_eq]
        have h1 : μext n = μ ⟨n - 1, by omega⟩ := by
          simp [μext, show n ≠ 0 by omega, show n - 1 < n by omega]
        have h2 : μext (n + 1) = 0 := by simp [μext]
        rw [h1, h2]
        exact hμ_last_nonneg
  let w : Fin (n + 1) → ℝ := fun k => μext k.val - μext (k.val + 1)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro k
    exact sub_nonneg.mpr (hμext_anti k.val k.isLt)
  · have ht : ∀ M : ℕ, ∑ k ∈ Finset.range M, (μext k - μext (k + 1)) = μext 0 - μext M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum : ∑ k : Fin (n + 1), w k = ∑ k ∈ Finset.range (n + 1), (μext k - μext (k + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => μext k - μext (k + 1))]
    rw [hsum, ht (n + 1)]
    simp [μext]
  · ext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vtx]
    -- Show ∑ k, w k * a i (min l k) = s l by induction on l.val
    have hstep : ∀ (m : ℕ) (hm : m ≤ n),
        ∑ k : Fin (n + 1), w k * a i (min ⟨m, by omega⟩ k) = s ⟨m, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hmin : ∀ k : Fin (n + 1), min (⟨0, by omega⟩ : Fin (n + 1)) k = 0 := fun k =>
          min_eq_left (Fin.zero_le k)
        simp_rw [hmin]
        rw [← Finset.sum_mul]
        have hsum1 : ∑ k : Fin (n + 1), w k = 1 := by
          have ht : ∀ M : ℕ, ∑ k ∈ Finset.range M, (μext k - μext (k + 1)) = μext 0 - μext M := by
            intro M; induction M with
            | zero => simp
            | succ M ih => rw [Finset.sum_range_succ, ih]; ring
          rw [Fin.sum_univ_eq_sum_range (fun k => μext k - μext (k + 1)), ht (n + 1)]
          simp [μext]
        rw [hsum1, one_mul]
        exact hs0.symm
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        have hdiff :
            (∑ k : Fin (n + 1), w k * a i (min ⟨m + 1, by omega⟩ k)) -
            (∑ k : Fin (n + 1), w k * a i (min ⟨m, by omega⟩ k)) =
            s ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩ := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ k : Fin (n + 1),
              w k * a i (min ⟨m + 1, by omega⟩ k) - w k * a i (min ⟨m, by omega⟩ k) =
              if m + 1 ≤ k.val then w k * (a i ⟨m + 1, by omega⟩ - a i ⟨m, by omega⟩) else 0 := by
            intro k
            by_cases hk : m + 1 ≤ k.val
            · rw [if_pos hk]
              have h1 : min (⟨m + 1, by omega⟩ : Fin (n + 1)) k = ⟨m + 1, by omega⟩ :=
                min_eq_left (by simp [Fin.le_def]; omega)
              have h2 : min (⟨m, by omega⟩ : Fin (n + 1)) k = ⟨m, by omega⟩ :=
                min_eq_left (by simp [Fin.le_def]; omega)
              rw [h1, h2]; ring
            · rw [if_neg hk]
              have h1 : min (⟨m + 1, by omega⟩ : Fin (n + 1)) k = k :=
                min_eq_right (by simp [Fin.le_def]; omega)
              have h2 : min (⟨m, by omega⟩ : Fin (n + 1)) k = k :=
                min_eq_right (by simp [Fin.le_def]; omega)
              rw [h1, h2]; ring
          simp_rw [hterm]
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => m + 1 ≤ k.val), w k =
              μext (m + 1) := by
            have h1 : ∑ k : Fin (n + 1), w k = 1 := by
              have ht : ∀ M : ℕ, ∑ k ∈ Finset.range M, (μext k - μext (k + 1)) =
                  μext 0 - μext M := by
                intro M; induction M with
                | zero => simp
                | succ M ih => rw [Finset.sum_range_succ, ih]; ring
              rw [Fin.sum_univ_eq_sum_range (fun k => μext k - μext (k + 1)), ht (n + 1)]
              simp [μext]
            have hhead : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => ¬ m + 1 ≤ k.val), w k =
                1 - μext (m + 1) := by
              have hbij :
                  ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => ¬ m + 1 ≤ k.val), w k =
                  ∑ j ∈ Finset.range (m + 1), (μext j - μext (j + 1)) := by
                refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
                · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
                  exact Finset.mem_range.mpr hk
                · intro k₁ _ k₂ _ h; exact Fin.ext h
                · intro j hj
                  have hj' : j < m + 1 := Finset.mem_range.mp hj
                  refine ⟨⟨j, by omega⟩, ?_, rfl⟩
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
                  exact hj'
                · intro k _; rfl
              rw [hbij]
              have ht : ∀ M : ℕ, ∑ k ∈ Finset.range M, (μext k - μext (k + 1)) =
                  μext 0 - μext M := by
                intro M; induction M with
                | zero => simp
                | succ M ih => rw [Finset.sum_range_succ, ih]; ring
              rw [ht (m + 1)]
              simp [μext]
            have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun k : Fin (n + 1) => m + 1 ≤ k.val) w
            linarith
          rw [htail]
          have hμm : μext (m + 1) = μ ⟨m, by omega⟩ := by
            simp [μext, show m < n by omega]
          rw [hμm]
          dsimp only [μ, Fin.succ_mk, Fin.castSucc_mk]
          have hda : a i ⟨m + 1, by omega⟩ - a i ⟨m, by omega⟩ ≠ 0 :=
            (sub_pos.mpr (ha i (by simp [Fin.lt_def]))).ne'
          field_simp [hda]
        linarith
    exact hstep l.val (Nat.lt_succ_iff.mp l.isLt)

end Prop1Helpers

theorem solution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i)) (u : Fin d → Fin (n + 1) → ℝ) (hu : u ∈ P a) :
    liftS a u = gammaJ a (Jof a u) u ∧
    (∀ s ∈ Q a, ∀ i j, gammaJ a (Jof a u) s i j ≤ s i j) ∧
    FJ a (Jof a u) = {s | s ∈ Q a ∧ ∀ i j, s i j ≤ gammaJ a (Jof a u) s i j} ∧
    liftS a u ∈ FJ a (Jof a u) := by
  have h1 : liftS a u = gammaJ a (Jof a u) u := Prop1Helpers.liftS_eq_gammaJ a u ha
  have h2 : ∀ s ∈ Q a, ∀ i j, gammaJ a (Jof a u) s i j ≤ s i j := by
    intro s hs i j
    have hsi : s i ∈ convexHull ℝ (Set.range (vtx a i)) := hs i
    rw [Prop1Helpers.mem_convexHull_range_iff] at hsi
    rcases hsi with ⟨w, hw0, hw1, hsum⟩
    have hgamma_eq : gammaJ a (Jof a u) s i j = Prop1Helpers.gammaRow (a i) (Jof a u i) (s i) j := rfl
    rw [hgamma_eq, ← hsum, Prop1Helpers.gammaRow_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_left
      (Prop1Helpers.gammaRow_vtx_le a ha i (Jof a u i)
        (Prop1Helpers.zero_mem_Jof a u ha i) (Prop1Helpers.last_mem_Jof a u ha i) k j)
      (hw0 k)
  have h3 : FJ a (Jof a u) = {s | s ∈ Q a ∧ ∀ i j, s i j ≤ gammaJ a (Jof a u) s i j} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hs
      refine ⟨?_, ?_⟩
      · intro i
        have hsub : vtx a i '' (Jof a u i : Set (Fin (n + 1))) ⊆ Set.range (vtx a i) := by
          rintro _ ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
        exact convexHull_mono hsub (hs i)
      · intro i j
        have hsi := hs i
        rw [Prop1Helpers.mem_convexHull_image_finset_iff] at hsi
        rcases hsi with ⟨w, hw0, hsupp, hw1, hsum⟩
        have hgamma_eq : gammaJ a (Jof a u) s i j =
            Prop1Helpers.gammaRow (a i) (Jof a u i) (s i) j := rfl
        rw [hgamma_eq, ← hsum, Prop1Helpers.gammaRow_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply le_of_eq
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ Jof a u i
        · rw [Prop1Helpers.gammaRow_vtx_eq_of_mem a ha i (Jof a u i)
            (Prop1Helpers.zero_mem_Jof a u ha i) (Prop1Helpers.last_mem_Jof a u ha i) hk j]
        · simp [hsupp k hk]
    · rintro ⟨hsQ, hsle⟩ i
      have hsi := hsQ i
      rw [Prop1Helpers.mem_convexHull_range_iff] at hsi
      rcases hsi with ⟨w, hw0, hw1, hsum⟩
      rw [Prop1Helpers.mem_convexHull_image_finset_iff]
      refine ⟨w, hw0, ?_, hw1, hsum⟩
      intro k₀ hk₀
      have hle_k₀ : s i k₀ ≤ gammaJ a (Jof a u) s i k₀ := hsle i k₀
      have hgamma_eq : gammaJ a (Jof a u) s i k₀ =
          Prop1Helpers.gammaRow (a i) (Jof a u i) (s i) k₀ := rfl
      rw [hgamma_eq, ← hsum, Prop1Helpers.gammaRow_sum] at hle_k₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hle_k₀
      have hnn : ∀ k ∈ Finset.univ,
          0 ≤ w k * (vtx a i k k₀ - Prop1Helpers.gammaRow (a i) (Jof a u i) (vtx a i k) k₀) :=
        fun k _ => mul_nonneg (hw0 k) (sub_nonneg.mpr
          (Prop1Helpers.gammaRow_vtx_le a ha i (Jof a u i)
            (Prop1Helpers.zero_mem_Jof a u ha i) (Prop1Helpers.last_mem_Jof a u ha i) k k₀))
      have hsum_le0 :
          ∑ k, w k * (vtx a i k k₀ - Prop1Helpers.gammaRow (a i) (Jof a u i) (vtx a i k) k₀) ≤ 0 := by
        have : ∑ k, w k * (vtx a i k k₀ - Prop1Helpers.gammaRow (a i) (Jof a u i) (vtx a i k) k₀) =
            ∑ k, w k * vtx a i k k₀ -
              ∑ k, w k * Prop1Helpers.gammaRow (a i) (Jof a u i) (vtx a i k) k₀ := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      have hsum0 :
          ∑ k, w k * (vtx a i k k₀ - Prop1Helpers.gammaRow (a i) (Jof a u i) (vtx a i k) k₀) = 0 :=
        le_antisymm hsum_le0 (Finset.sum_nonneg hnn)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k₀ (Finset.mem_univ k₀)
      have hpos : 0 < vtx a i k₀ k₀ -
          Prop1Helpers.gammaRow (a i) (Jof a u i) (vtx a i k₀) k₀ :=
        sub_pos.mpr (Prop1Helpers.gammaRow_vtx_lt_self_of_not_mem a ha i (Jof a u i)
          (Prop1Helpers.zero_mem_Jof a u ha i) (Prop1Helpers.last_mem_Jof a u ha i) hk₀)
      rcases mul_eq_zero.mp hterm with hwk0 | hdiff
      · exact hwk0
      · linarith
  have h4 : liftS a u ∈ FJ a (Jof a u) := by
    rw [h3]
    refine ⟨Prop1Helpers.liftS_mem_Q hn a ha u hu, ?_⟩
    intro i j
    have hgamma_eq : gammaJ a (Jof a u) (liftS a u) i j = gammaJ a (Jof a u) u i j := by
      classical
      unfold gammaJ
      by_cases hj : j ∈ Jof a u i
      · rw [if_pos hj, if_pos hj]
        exact ((Finset.mem_filter.mp hj).2).symm
      · rw [if_neg hj, if_neg hj]
        dsimp only
        obtain ⟨hl_mem, _, _, hr_mem, _, _⟩ := Prop1Helpers.bracket_props (Jof a u i)
          (Prop1Helpers.zero_mem_Jof a u ha i) (Prop1Helpers.last_mem_Jof a u ha i) hj
        have hl_eq : liftS a u i (((Jof a u i).filter (· ≤ j)).sup id) =
            u i (((Jof a u i).filter (· ≤ j)).sup id) := ((Finset.mem_filter.mp hl_mem).2).symm
        have hr_eq : liftS a u i (((Jof a u i).filter (j ≤ ·)).inf id) =
            u i (((Jof a u i).filter (j ≤ ·)).inf id) := ((Finset.mem_filter.mp hr_mem).2).symm
        rw [hl_eq, hr_eq]
    rw [hgamma_eq]
    exact le_of_eq (congrFun (congrFun h1 i) j)
  exact ⟨h1, h2, h3, h4⟩
