-- Prove2me | solution 1 for SimpleMenus.theorem_1_lambda_reduction
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-10T15:22:05.48862+00:00
-- url     : https://prove2.me/submissions/f599d59d-cfe8-45b7-b351-b53141375c41

import Mathlib
import Definitions.hex_6c.hex_2e.Def_SimpleMenus_phiLow
import Definitions.hex_10.hex_7b.Def_SimpleMenus_Rsum
import Definitions.hex_77.hex_6b.Def_SimpleMenus_IsMergedGrid
import Definitions.hex_34.hex_e8.Def_SimpleMenus_valueEC8
import Definitions.hex_da.hex_9b.Def_SimpleMenus_value4

open MeasureTheory Set SimpleMenus

private lemma extGrid_range {vbar : ℝ} {n : ℕ} {v : Fin n → ℝ} {B : Finset ℝ}
    {u : Fin (n + B.card) → ℝ} (hB : (B : Set ℝ) ⊆ Ioo 0 vbar)
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hu : IsMergedGrid v B u) (hvbar : 0 ≤ vbar) :
    ∀ j, extGrid u vbar j ∈ Icc 0 vbar := by
  intro j
  unfold extGrid
  split_ifs with hj
  · have hmem : u ⟨j, hj⟩ ∈ Multiset.map u Finset.univ.val :=
      Multiset.mem_map_of_mem u (Finset.mem_univ (⟨j, hj⟩ : Fin (n + B.card)))
    rw [hu.2, Multiset.mem_add] at hmem
    rcases hmem with hv | hb
    · rw [Multiset.mem_map] at hv
      rcases hv with ⟨i, _, hi⟩
      rw [← hi]
      exact hv_range i
    · have hb' : u ⟨j, hj⟩ ∈ (B : Set ℝ) := hb
      exact Ioo_subset_Icc_self (hB hb')
  · exact ⟨hvbar, le_refl vbar⟩

private lemma extGrid_monotone {vbar : ℝ} {n : ℕ} {v : Fin n → ℝ} {B : Finset ℝ}
    {u : Fin (n + B.card) → ℝ} (hB : (B : Set ℝ) ⊆ Ioo 0 vbar)
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hu : IsMergedGrid v B u) (hvbar : 0 ≤ vbar) :
    Monotone (extGrid u vbar) := by
  intro i j hij
  unfold extGrid
  split_ifs with hi hj
  · exact hu.1 (Fin.mk_le_mk.mpr hij)
  · have hmem := extGrid_range hB hv_range hu hvbar i
    unfold extGrid at hmem
    rw [dif_pos hi] at hmem
    exact hmem.2
  · omega
  · exact le_refl vbar

private lemma extGrid_last {N : ℕ} (u : Fin N → ℝ) (vbar : ℝ) :
    extGrid u vbar (Fin.last N) = vbar := by
  unfold extGrid
  simp

private lemma ereal_le_of_forall_lt_one {r : ℝ} {E : EReal} (hr : 0 ≤ r)
    {t₀ : ℝ} (ht₀ : t₀ < 1) (h : ∀ t ∈ Ioo t₀ 1, ((t * r : ℝ) : EReal) ≤ E) :
    ((r : ℝ) : EReal) ≤ E := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have ht : (t₀ + 1) / 2 ∈ Ioo t₀ 1 := ⟨by linarith, by linarith⟩
    simpa using h _ ht
  · cases E with
    | bot =>
      exfalso
      have ht : (t₀ + 1) / 2 ∈ Ioo t₀ 1 := ⟨by linarith, by linarith⟩
      exact not_le_of_gt (EReal.bot_lt_coe _) (h _ ht)
    | top => exact le_top
    | coe c =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      let t := max ((t₀ + 1) / 2) ((c / r + 1) / 2)
      have ht_gt : t₀ < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hc_div : c / r < 1 := (div_lt_one hr_pos).mpr hlt
      have ht_lt : t < 1 := max_lt (by linarith) (by linarith)
      have htr : c < t * r := by
        have h1 : (c / r + 1) / 2 ≤ t := le_max_right _ _
        have h2 : c / r < (c / r + 1) / 2 := by linarith
        exact (div_lt_iff₀ hr_pos).mp (lt_of_lt_of_le h2 h1)
      have hle : t * r ≤ c := EReal.coe_le_coe_iff.mp (h t ⟨ht_gt, ht_lt⟩)
      linarith

theorem solution (vbar : ℝ) {K : ℕ} (phi : Fin K → ℝ → ℝ) (B : Finset ℝ)
    (hB : (B : Set ℝ) ⊆ Ioo 0 vbar) {n : ℕ} (v : Fin n → ℝ) (hv_mono : Monotone v)
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (u : Fin (n + B.card) → ℝ) (hu : IsMergedGrid v B u)
    (x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    valueEC8 vbar phi v x (extGrid u vbar) = value4 phi v x (extGrid u vbar) := by
  have hn : 0 < n := by
    by_contra h
    push_neg at h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn0
    have hsum := hx.2
    simp at hsum
  have hvbar : 0 ≤ vbar := by
    have h0 := hv_range ⟨0, hn⟩
    exact le_trans h0.1 h0.2
  set g := extGrid u vbar
  have hg_range : ∀ j, g j ∈ Icc 0 vbar := extGrid_range hB hv_range hu hvbar
  have hg_mono : Monotone g := extGrid_monotone hB hv_range hu hvbar
  have hg_last : g (Fin.last (n + B.card)) = vbar := extGrid_last u vbar
  apply le_antisymm
  · -- valueEC8 ≤ value4
    unfold valueEC8
    refine iSup_le fun r => iSup_le fun lam => iSup_le fun hfeas => ?_
    rcases hfeas with ⟨hr, hlam_nn, hcons⟩
    -- Find t₀ ∈ [0, 1) bounding g j / g i for all i, j with g j < g i
    let ratios : Finset ℝ :=
      (Finset.univ.product Finset.univ).filter (fun ij => g ij.2 < g ij.1) |>.image
        (fun ij => g ij.2 / g ij.1)
    let t₀ : ℝ := insert (0 : ℝ) ratios |>.max' (Finset.insert_nonempty _ _)
    have ht₀_lt : t₀ < 1 := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · norm_num
      · rw [Finset.mem_image] at hy
        rcases hy with ⟨⟨i, j⟩, hij, rfl⟩
        rw [Finset.mem_filter] at hij
        have hgi_pos : 0 < g i := lt_of_le_of_lt (hg_range j).1 hij.2
        exact (div_lt_one hgi_pos).mpr hij.2
    have ht₀_nn : 0 ≤ t₀ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    refine ereal_le_of_forall_lt_one hr ht₀_lt fun t ht => ?_
    have ht_pos : 0 < t := lt_of_le_of_lt ht₀_nn ht.1
    have ht_lt : t < 1 := ht.2
    let lam' : Fin K → Fin (n + B.card + 1) → ℝ := fun k i =>
      if g i = 0 then lam 0 k else lam (t * g i) k
    have hfeas4 : Feasible4 phi v x g (t * r) lam' := by
      refine ⟨mul_nonneg (le_of_lt ht_pos) hr, ?_, ?_⟩
      · intro k i
        dsimp only [lam']
        split_ifs <;> exact hlam_nn _ _
      · intro i j
        dsimp only [lam']
        split_ifs with hgi0
        · -- g i = 0
          have h0_mem : (0 : ℝ) ∈ Icc 0 vbar := ⟨le_refl 0, hvbar⟩
          have hj_bound : ∑ k, phiLow phi g k j * lam 0 k ≤ Rsum v x g j := by
            rcases eq_or_lt_of_le (hg_range j).1 with hgj0 | hgj_pos
            · exact (hcons 0 h0_mem j).1 (by linarith)
            · have := (hcons 0 h0_mem j).2 hgj_pos
              linarith
          refine ⟨fun _ => hj_bound, fun _ => ?_⟩
          rw [hgi0, mul_zero, zero_add]
          exact hj_bound
        · -- g i > 0
          have hgi_pos : 0 < g i := lt_of_le_of_ne (hg_range i).1 (Ne.symm hgi0)
          have hp_mem : t * g i ∈ Icc 0 vbar :=
            ⟨mul_nonneg (le_of_lt ht_pos) (le_of_lt hgi_pos),
             le_trans (mul_le_of_le_one_left (le_of_lt hgi_pos) (le_of_lt ht_lt)) (hg_range i).2⟩
          refine ⟨fun hji => ?_, fun hij => ?_⟩
          · rcases lt_or_ge (g j) (g i) with hlt | hge
            · have hmem : g j / g i ∈ insert (0 : ℝ) ratios := by
                apply Finset.mem_insert_of_mem
                rw [Finset.mem_image]
                exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩, rfl⟩
              have hdiv_le : g j / g i ≤ t₀ := Finset.le_max' _ _ hmem
              have hgj_le : g j ≤ t * g i := by
                have h1 : g j / g i < t := lt_of_le_of_lt hdiv_le ht.1
                exact le_of_lt ((div_lt_iff₀ hgi_pos).mp h1)
              exact (hcons (t * g i) hp_mem j).1 hgj_le
            · have hp_lt : t * g i < g j :=
                lt_of_lt_of_le (mul_lt_of_lt_one_left hgi_pos ht_lt) hge
              have h1 := (hcons (t * g i) hp_mem j).2 hp_lt
              have hnn : 0 ≤ r * (t * g i) := mul_nonneg hr hp_mem.1
              linarith
          · have hge : g i ≤ g j := hg_mono hij
            have hp_lt : t * g i < g j :=
              lt_of_lt_of_le (mul_lt_of_lt_one_left hgi_pos ht_lt) hge
            have h1 := (hcons (t * g i) hp_mem j).2 hp_lt
            have hmul : t * r * g i = r * (t * g i) := by ring
            rw [hmul]
            exact h1
    unfold value4
    exact le_iSup_of_le (t * r) (le_iSup_of_le lam' (le_iSup_of_le hfeas4 (le_refl _)))
  · -- value4 ≤ valueEC8
    unfold value4
    refine iSup_le fun r => iSup_le fun lam' => iSup_le fun hfeas => ?_
    rcases hfeas with ⟨hr, hlam_nn, hcons⟩
    classical
    let pickIdx (p : ℝ) : Fin (n + B.card + 1) :=
      if h : (Finset.univ.filter (fun i => p < g i)).Nonempty then
        (Finset.univ.filter (fun i => p < g i)).min' h
      else Fin.last (n + B.card)
    let lam : ℝ → Fin K → ℝ := fun p k => lam' k (pickIdx p)
    have hfeasEC8 : FeasibleEC8 vbar phi v x g r lam := by
      refine ⟨hr, fun p k => hlam_nn k (pickIdx p), fun p hp j => ?_⟩
      dsimp only [lam, pickIdx]
      split_ifs with hne
      · set i := (Finset.univ.filter (fun i => p < g i)).min' hne
        have hi_mem : i ∈ Finset.univ.filter (fun i => p < g i) := Finset.min'_mem _ hne
        have hpi : p < g i := (Finset.mem_filter.mp hi_mem).2
        refine ⟨fun hjle => ?_, fun hplt => ?_⟩
        · have hjlt : j < i := by
            by_contra hge
            push_neg at hge
            have := hg_mono hge
            linarith
          exact (hcons i j).1 hjlt
        · have hile : i ≤ j :=
            Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hplt⟩)
          have h1 := (hcons i j).2 hile
          have hrp : r * p ≤ r * g i := mul_le_mul_of_nonneg_left (le_of_lt hpi) hr
          linarith
      · -- No i has p < g i
        have hall : ∀ i, g i ≤ p := by
          intro i
          by_contra hlt
          push_neg at hlt
          exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        refine ⟨fun _ => ?_, fun hplt => absurd (hall j) (not_le_of_gt hplt)⟩
        rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hjlt
        · have h1 := (hcons (Fin.last _) (Fin.last _)).2 (le_refl _)
          have hnn : 0 ≤ r * g (Fin.last _) := mul_nonneg hr (hg_range _).1
          linarith
        · exact (hcons (Fin.last _) j).1 hjlt
    unfold valueEC8
    exact le_iSup_of_le r (le_iSup_of_le lam (le_iSup_of_le hfeasEC8 (le_refl _)))
