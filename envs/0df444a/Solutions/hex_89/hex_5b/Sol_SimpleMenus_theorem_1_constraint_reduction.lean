-- Prove2me | solution 1 for SimpleMenus.theorem_1_constraint_reduction
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-10T15:24:33.372484+00:00
-- url     : https://prove2.me/submissions/95994fb8-a503-42b5-91cd-06ec11f98e3b

import Mathlib
import Definitions.hex_f2.hex_2b.Def_SimpleMenus_pay
import Definitions.hex_1a.hex_77.Def_SimpleMenus_IsPiece
import Definitions.hex_44.hex_bc.Def_SimpleMenus_BreakpointAssumption
import Definitions.hex_f0.hex_e4.Def_SimpleMenus_ClosingSide
import Definitions.hex_62.hex_7b.Def_SimpleMenus_value3
import Definitions.hex_77.hex_6b.Def_SimpleMenus_IsMergedGrid
import Definitions.hex_6c.hex_2e.Def_SimpleMenus_phiLow
import Definitions.hex_10.hex_7b.Def_SimpleMenus_Rsum
import Definitions.hex_34.hex_e8.Def_SimpleMenus_valueEC8

open MeasureTheory Set Filter Topology SimpleMenus

private lemma pay_nonneg_cr {vbar : ℝ} {n : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n)) (w : ℝ) :
    0 ≤ pay v x w := by
  unfold pay
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (hx.1 l) (hv_range l).1
  · exact le_refl 0

private lemma Rsum_nonneg {vbar : ℝ} {n M : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n))
    (g : Fin M → ℝ) (j : Fin M) : 0 ≤ Rsum v x g j := by
  unfold Rsum
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (hv_range l).1 (hx.1 l)
  · exact le_refl 0

private lemma Rsum_le_pay {vbar : ℝ} {n M : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (hx : x ∈ stdSimplex ℝ (Fin n))
    (g : Fin M → ℝ) (j : Fin M) : Rsum v x g j ≤ pay v x (g j) := by
  unfold Rsum pay
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with h1 h2
  · rw [mul_comm]
  · exact absurd (le_of_lt h1) h2
  · exact mul_nonneg (hx.1 l) (hv_range l).1
  · exact le_refl 0

private lemma pay_zero_eq_zero {vbar : ℝ} {n : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) : pay v x 0 = 0 := by
  unfold pay
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with h
  · have h0 : v l = 0 := le_antisymm h (hv_range l).1
    rw [h0, mul_zero]
  · rfl

private lemma Rsum_zero_eq_zero {vbar : ℝ} {n M : ℕ} {v x : Fin n → ℝ}
    (hv_range : ∀ i, v i ∈ Icc 0 vbar) (g : Fin M → ℝ) (j : Fin M) (hj : g j = 0) :
    Rsum v x g j = 0 := by
  unfold Rsum
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with h
  · rw [hj] at h
    linarith [(hv_range l).1]
  · rfl

private lemma extGrid_range_cr {vbar : ℝ} {n : ℕ} {v : Fin n → ℝ} {B : Finset ℝ}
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

private lemma extGrid_last_cr {N : ℕ} (u : Fin N → ℝ) (vbar : ℝ) :
    extGrid u vbar (Fin.last N) = vbar := by
  unfold extGrid
  simp

private lemma v_in_extGrid {vbar : ℝ} {n : ℕ} {v : Fin n → ℝ} {B : Finset ℝ}
    {u : Fin (n + B.card) → ℝ} (hu : IsMergedGrid v B u) (l : Fin n) :
    ∃ j, extGrid u vbar j = v l := by
  have hmem : v l ∈ Multiset.map u Finset.univ.val := by
    rw [hu.2, Multiset.mem_add]
    exact Or.inl (Multiset.mem_map_of_mem v (Finset.mem_univ l))
  rw [Multiset.mem_map] at hmem
  rcases hmem with ⟨i, _, hi⟩
  refine ⟨Fin.castSucc i, ?_⟩
  unfold extGrid
  simp [hi]

private lemma B_in_extGrid {vbar : ℝ} {n : ℕ} {v : Fin n → ℝ} {B : Finset ℝ}
    {u : Fin (n + B.card) → ℝ} (hu : IsMergedGrid v B u) {b : ℝ} (hb : b ∈ B) :
    ∃ j, extGrid u vbar j = b := by
  have hmem : b ∈ Multiset.map u Finset.univ.val := by
    rw [hu.2, Multiset.mem_add]
    exact Or.inr hb
  rw [Multiset.mem_map] at hmem
  rcases hmem with ⟨i, _, hi⟩
  refine ⟨Fin.castSucc i, ?_⟩
  unfold extGrid
  simp [hi]

private lemma exists_piece_of_disjoint {vbar a b : ℝ} {B : Finset ℝ}
    (ha : 0 ≤ a) (hb : b ≤ vbar) (hab : a < b) (hdisj : ∀ c ∈ B, c ∉ Ioo a b) :
    ∃ a' b', a' ≤ a ∧ b ≤ b' ∧ IsPiece vbar B a' b' := by
  classical
  let S : Finset ℝ := insert 0 (insert vbar B)
  let Sle := S.filter (· ≤ a)
  let Sge := S.filter (b ≤ ·)
  have hSle : Sle.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ha⟩⟩
  have hSge : Sge.Nonempty :=
    ⟨vbar, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hb⟩⟩
  refine ⟨Sle.max' hSle, Sge.min' hSge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.max'_mem Sle hSle)).2
  · exact (Finset.mem_filter.mp (Finset.min'_mem Sge hSge)).2
  · have hmem := (Finset.mem_filter.mp (Finset.max'_mem Sle hSle)).1
    simpa [S] using hmem
  · have hmem := (Finset.mem_filter.mp (Finset.min'_mem Sge hSge)).1
    simpa [S] using hmem
  · have h1 := (Finset.mem_filter.mp (Finset.max'_mem Sle hSle)).2
    have h2 := (Finset.mem_filter.mp (Finset.min'_mem Sge hSge)).2
    linarith
  · intro c hc hcin
    have hcS : c ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
    rcases le_or_gt c a with hca | hca
    · have hle : c ≤ Sle.max' hSle := Finset.le_max' Sle c (Finset.mem_filter.mpr ⟨hcS, hca⟩)
      linarith [hcin.1]
    · rcases le_or_gt b c with hbc | hbc
      · have hge : Sge.min' hSge ≤ c := Finset.min'_le Sge c (Finset.mem_filter.mpr ⟨hcS, hbc⟩)
        linarith [hcin.2]
      · exact hdisj c hc ⟨hca, hbc⟩

private lemma tendsto_leftLim_of_monotone_bdd {f : ℝ → ℝ} {a x C : ℝ} (hax : a < x)
    (hmono : MonotoneOn f (Ioo a x)) (hbdd : ∀ w ∈ Ioo a x, |f w| ≤ C) :
    Tendsto f (𝓝[<] x) (𝓝 (Function.leftLim f x)) := by
  let L := sSup (f '' Ioo a x)
  have hne : (f '' Ioo a x).Nonempty := ⟨f ((a + x) / 2), ⟨(a + x) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hba : BddAbove (f '' Ioo a x) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (abs_le.mp (hbdd w hw)).2
  have htend : Tendsto f (𝓝[<] x) (𝓝 L) := by
    rw [tendsto_order]
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have hex : ∃ z ∈ f '' Ioo a x, y < z := exists_lt_of_lt_csSup hne hy
      rcases hex with ⟨_, ⟨w₀, hw₀, rfl⟩, hyw₀⟩
      have hmem : Ioo w₀ x ∈ 𝓝[<] x := Ioo_mem_nhdsLT hw₀.2
      filter_upwards [hmem] with w hw
      have hle : f w₀ ≤ f w := hmono hw₀ ⟨lt_trans hw₀.1 hw.1, hw.2⟩ (le_of_lt hw.1)
      exact lt_of_lt_of_le hyw₀ hle
    · have hmem : Ioo a x ∈ 𝓝[<] x := Ioo_mem_nhdsLT hax
      filter_upwards [hmem] with w hw
      exact lt_of_le_of_lt (le_csSup hba ⟨w, hw, rfl⟩) hy
  have hEq : Function.leftLim f x = L := leftLim_eq_of_tendsto htend
  rwa [hEq]

private lemma tendsto_phiLow {vbar : ℝ} {K M : ℕ} {phi : Fin K → ℝ → ℝ} {B : Finset ℝ}
    (hB : BreakpointAssumption vbar phi B) {g : Fin M → ℝ}
    (hg_range : ∀ j, g j ∈ Icc 0 vbar) (k : Fin K) (j : Fin M) (hpos : 0 < g j) :
    Tendsto (phi k) (𝓝[<] (g j)) (𝓝 (phiLow phi g k j)) := by
  classical
  have hne0 : g j ≠ 0 := ne_of_gt hpos
  unfold phiLow
  rw [if_neg hne0]
  let B_lt := insert (0 : ℝ) (B.filter (· < g j))
  have hB_lt_ne : B_lt.Nonempty := Finset.insert_nonempty _ _
  let a := B_lt.max' hB_lt_ne
  have ha_ge : 0 ≤ a := Finset.le_max' B_lt 0 (Finset.mem_insert_self _ _)
  have ha_lt : a < g j := by
    rw [Finset.max'_lt_iff]
    intro c hc
    rw [Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · exact hpos
    · exact (Finset.mem_filter.mp hc).2
  have hdisj : ∀ c ∈ B, c ∉ Ioo a (g j) := by
    intro c hc hcin
    have hcmem : c ∈ B_lt := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hcin.2⟩)
    have hle : c ≤ a := Finset.le_max' B_lt c hcmem
    linarith [hcin.1]
  rcases exists_piece_of_disjoint ha_ge (hg_range j).2 ha_lt hdisj with ⟨a', b', ha', hb', hpiece⟩
  rcases (hB.2 k).1 with ⟨C, hC⟩
  have hsub : Ioo a (g j) ⊆ Ioo a' b' := fun w hw => ⟨lt_of_le_of_lt ha' hw.1, lt_of_lt_of_le hw.2 hb'⟩
  have hmono : MonotoneOn (phi k) (Ioo a (g j)) := ((hB.2 k).2.1 a' b' hpiece).2.mono hsub
  have hbdd : ∀ w ∈ Ioo a (g j), |phi k w| ≤ C := fun w hw =>
    hC w ⟨le_trans ha_ge (le_of_lt hw.1), le_trans (le_of_lt hw.2) (hg_range j).2⟩
  exact tendsto_leftLim_of_monotone_bdd ha_lt hmono hbdd

private lemma phiLow_eq_of_left_cont {K M : ℕ} {phi : Fin K → ℝ → ℝ}
    {g : Fin M → ℝ} (k : Fin K) (j : Fin M) (hpos : 0 < g j)
    (hcont : ContinuousWithinAt (phi k) (Iic (g j)) (g j)) :
    phiLow phi g k j = phi k (g j) := by
  unfold phiLow
  rw [if_neg (ne_of_gt hpos)]
  have htend : Tendsto (phi k) (𝓝[<] (g j)) (𝓝 (phi k (g j))) :=
    hcont.tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  exact leftLim_eq_of_tendsto htend

private lemma ereal_le_of_forall_lt_one_cr {r : ℝ} {E : EReal} (hr : 0 ≤ r)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ((t * r : ℝ) : EReal) ≤ E) :
    ((r : ℝ) : EReal) ≤ E := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa using h (1 / 2) ⟨by norm_num, by norm_num⟩
  · cases E with
    | bot =>
      exfalso
      exact not_le_of_gt (EReal.bot_lt_coe _) (h (1 / 2) ⟨by norm_num, by norm_num⟩)
    | top => exact le_top
    | coe c =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      let t := max ((1 : ℝ) / 2) ((c / r + 1) / 2)
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hc_div : c / r < 1 := (div_lt_one hr_pos).mpr hlt
      have ht_lt : t < 1 := max_lt (by norm_num) (by linarith)
      have htr : c < t * r := by
        have h1 : (c / r + 1) / 2 ≤ t := le_max_right _ _
        have h2 : c / r < (c / r + 1) / 2 := by linarith
        exact (div_lt_iff₀ hr_pos).mp (lt_of_lt_of_le h2 h1)
      have hle : t * r ≤ c := EReal.coe_le_coe_iff.mp (h t ⟨ht_pos, ht_lt⟩)
      linarith

theorem solution (vbar : ℝ) {K : ℕ} (phi : Fin K → ℝ → ℝ)
    (B : Finset ℝ) (hB : BreakpointAssumption vbar phi B) (hCS : ClosingSide phi B) {n : ℕ}
    (v : Fin n → ℝ) (hv_mono : Monotone v) (hv_range : ∀ i, v i ∈ Icc 0 vbar)
    (u : Fin (n + B.card) → ℝ) (hu : IsMergedGrid v B u) (x : Fin n → ℝ)
    (hx : x ∈ stdSimplex ℝ (Fin n)) :
    value3 vbar phi v x = valueEC8 vbar phi v x (extGrid u vbar) := by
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
  have hg_range : ∀ j, g j ∈ Icc 0 vbar := extGrid_range_cr hB.1 hv_range hu hvbar
  have hg_last : g (Fin.last (n + B.card)) = vbar := extGrid_last_cr u vbar
  have hzero_le_EC8 : ((0 : ℝ) : EReal) ≤ valueEC8 vbar phi v x g := by
    have hfeas0 : FeasibleEC8 vbar phi v x g 0 (fun _ _ => 0) := by
      refine ⟨le_refl 0, fun _ _ => le_refl 0, fun p _ j => ?_⟩
      simp [Rsum_nonneg hv_range hx g j]
    unfold valueEC8
    exact le_iSup_of_le 0 (le_iSup_of_le (fun _ _ => 0) (le_iSup_of_le hfeas0 (le_refl _)))
  apply le_antisymm
  · -- value3 ≤ valueEC8
    unfold value3
    refine iSup_le fun r => iSup_le fun lam => iSup_le fun hfeas => ?_
    rcases le_or_gt r 0 with hr_le | hr_pos
    · exact (EReal.coe_le_coe_iff.mpr hr_le).trans hzero_le_EC8
    · have hfeasEC8 : FeasibleEC8 vbar phi v x g r lam := by
        refine ⟨le_of_lt hr_pos, hfeas.1, fun p hp j => ?_⟩
        rcases eq_or_lt_of_le (hg_range j).1 with hgj0 | hgj_pos
        · -- g j = 0
          have hgj0' : g j = 0 := hgj0.symm
          have hR0 : Rsum v x g j = 0 := Rsum_zero_eq_zero hv_range g j hgj0'
          have hpay0 : pay v x 0 = 0 := pay_zero_eq_zero hv_range
          have hphi0 : ∀ k, phiLow phi g k j = phi k 0 := fun k => by simp [phiLow, hgj0']
          refine ⟨fun _ => ?_, fun hplt => by linarith [hp.1]⟩
          simp only [hphi0, hR0]
          rcases eq_or_lt_of_le hp.1 with hp0 | hp_pos
          · have h1 := (hfeas.2 p hp).2 0 ⟨by linarith, hvbar⟩
            have hmul0 : r * p = 0 := by rw [← hp0, mul_zero]
            rw [hmul0, zero_add, hpay0] at h1
            exact h1
          · have h1 := (hfeas.2 p hp).1 0 ⟨le_refl 0, hp_pos⟩
            rwa [hpay0] at h1
        · -- 0 < g j
          classical
          let V_lt := insert (0 : ℝ) ((Finset.univ.image v).filter (· < g j))
          let c := V_lt.max' (Finset.insert_nonempty _ _)
          have hc_ge : 0 ≤ c := Finset.le_max' V_lt 0 (Finset.mem_insert_self _ _)
          have hc_lt : c < g j := by
            rw [Finset.max'_lt_iff]
            intro y hy
            rw [Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact hgj_pos
            · exact (Finset.mem_filter.mp hy).2
          have hpay_eq : ∀ w ∈ Ioo c (g j), pay v x w = Rsum v x g j := by
            intro w hw
            unfold pay Rsum
            refine Finset.sum_congr rfl fun l _ => ?_
            have hiff : v l ≤ w ↔ v l < g j := by
              constructor
              · intro hle; exact lt_of_le_of_lt hle hw.2
              · intro hlt
                have hmem : v l ∈ V_lt := Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ l), hlt⟩)
                have hle_c : v l ≤ c := Finset.le_max' V_lt (v l) hmem
                exact le_of_lt (lt_of_le_of_lt hle_c hw.1)
            by_cases h1 : v l ≤ w
            · rw [if_pos h1, if_pos (hiff.mp h1), mul_comm]
            · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
          have htend_sum : Tendsto (fun w => ∑ k, phi k w * lam p k) (𝓝[<] (g j))
              (𝓝 (∑ k, phiLow phi g k j * lam p k)) := by
            refine tendsto_finsetSum _ fun k _ => ?_
            exact (tendsto_phiLow hB hg_range k j hgj_pos).mul_const (lam p k)
          refine ⟨fun hgle => ?_, fun hplt => ?_⟩
          · refine le_of_tendsto htend_sum ?_
            filter_upwards [Ioo_mem_nhdsLT hc_lt] with w hw
            have hw_Ico : w ∈ Ico 0 p := ⟨le_trans hc_ge (le_of_lt hw.1), lt_of_lt_of_le hw.2 hgle⟩
            rw [← hpay_eq w hw]
            exact (hfeas.2 p hp).1 w hw_Ico
          · have htend_add : Tendsto (fun w => r * p + ∑ k, phi k w * lam p k) (𝓝[<] (g j))
                (𝓝 (r * p + ∑ k, phiLow phi g k j * lam p k)) :=
              tendsto_const_nhds.add htend_sum
            refine le_of_tendsto htend_add ?_
            have hmax_lt : max c p < g j := max_lt hc_lt hplt
            filter_upwards [Ioo_mem_nhdsLT hmax_lt] with w hw
            have hw_Ioo : w ∈ Ioo c (g j) := ⟨lt_of_le_of_lt (le_max_left _ _) hw.1, hw.2⟩
            have hw_Icc : w ∈ Icc p vbar :=
              ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) hw.1),
               le_trans (le_of_lt hw.2) (hg_range j).2⟩
            rw [← hpay_eq w hw_Ioo]
            exact (hfeas.2 p hp).2 w hw_Icc
      unfold valueEC8
      exact le_iSup_of_le r (le_iSup_of_le lam (le_iSup_of_le hfeasEC8 (le_refl _)))
  · -- valueEC8 ≤ value3
    unfold valueEC8
    refine iSup_le fun r => iSup_le fun lam => iSup_le fun hfeas => ?_
    rcases hfeas with ⟨hr, hlam_nn, hcons⟩
    refine ereal_le_of_forall_lt_one_cr hr fun t ht => ?_
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < 1 := ht.2
    classical
    -- Grid value set G
    let G : Finset ℝ := Finset.univ.image g
    -- For each p ∈ (0, vbar], pick p' ∈ (max (a(p)) (t * p), p)
    let pickP (p : ℝ) : ℝ :=
      let G_lt := insert (0 : ℝ) (G.filter (· < p))
      let a := G_lt.max' (Finset.insert_nonempty _ _)
      max ((a + p) / 2) (t * p)
    let lam3 : ℝ → Fin K → ℝ := fun p =>
      if p ∈ Ioc 0 vbar then lam (pickP p) else fun _ => 0
    have hfeas3 : Feasible3 vbar phi v x (t * r) lam3 := by
      refine ⟨fun p k => ?_, fun p hp => ?_⟩
      · dsimp only [lam3]
        split_ifs
        · exact hlam_nn _ _
        · exact le_refl 0
      · rcases eq_or_lt_of_le hp.1 with hp0 | hp_pos
        · subst hp0
          have hnot : ¬ ((0 : ℝ) ∈ Ioc 0 vbar) := fun h => lt_irrefl 0 h.1
          dsimp only [lam3]
          rw [if_neg hnot]
          refine ⟨fun w hw => absurd hw.2 (not_lt_of_ge hw.1), fun w _ => ?_⟩
          simp [pay_nonneg_cr hv_range hx w]
        · have hp_Ioc : p ∈ Ioc 0 vbar := ⟨hp_pos, hp.2⟩
          dsimp only [lam3]
          rw [if_pos hp_Ioc]
          set p' := pickP p
          set lam_p := lam p'
          have hlam_p_nn : ∀ k, 0 ≤ lam_p k := fun k => hlam_nn p' k
          -- Properties of p'
          let G_lt := insert (0 : ℝ) (G.filter (· < p))
          let a_p := G_lt.max' (Finset.insert_nonempty _ _)
          have ha_p_ge : 0 ≤ a_p := Finset.le_max' G_lt 0 (Finset.mem_insert_self _ _)
          have ha_p_lt : a_p < p := by
            rw [Finset.max'_lt_iff]
            intro y hy
            rw [Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact hp_pos
            · exact (Finset.mem_filter.mp hy).2
          have hp'_gt_a : a_p < p' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hp'_ge_tp : t * p ≤ p' := le_max_right _ _
          have hp'_lt_p : p' < p := max_lt (by linarith) (mul_lt_of_lt_one_left hp_pos ht_lt)
          have hp'_mem : p' ∈ Icc 0 vbar :=
            ⟨le_trans ha_p_ge (le_of_lt hp'_gt_a), le_trans (le_of_lt hp'_lt_p) hp.2⟩
          -- Key grid inequalities (I1) and (I2)
          have hI1 : ∀ j, g j < p → ∑ k, phiLow phi g k j * lam_p k ≤ Rsum v x g j := by
            intro j hgj_lt
            have hmem : g j ∈ G_lt := Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g (Finset.mem_univ j), hgj_lt⟩)
            have hle_a : g j ≤ a_p := Finset.le_max' G_lt (g j) hmem
            exact (hcons p' hp'_mem j).1 (le_of_lt (lt_of_le_of_lt hle_a hp'_gt_a))
          have hI2 : ∀ j, p ≤ g j →
              t * r * p + ∑ k, phiLow phi g k j * lam_p k ≤ Rsum v x g j := by
            intro j hgj_ge
            have hlt : p' < g j := lt_of_lt_of_le hp'_lt_p hgj_ge
            have h1 := (hcons p' hp'_mem j).2 hlt
            have h2 : t * r * p ≤ r * p' := by
              calc t * r * p = r * (t * p) := by ring
                _ ≤ r * p' := mul_le_mul_of_nonneg_left hp'_ge_tp hr
            linarith
          have hI_all : ∀ j, ∑ k, phiLow phi g k j * lam_p k ≤ Rsum v x g j := by
            intro j
            rcases lt_or_ge (g j) p with hlt | hge
            · exact hI1 j hlt
            · have h1 := hI2 j hge
              have hnn : 0 ≤ t * r * p := mul_nonneg (mul_nonneg (le_of_lt ht_pos) hr) (le_of_lt hp_pos)
              linarith
          -- Helper: Case A for w ∈ Ioo 0 vbar with w ∉ G
          have hCaseA : ∀ w ∈ Icc 0 vbar, w ∉ G → 0 < w →
              (w < p → ∑ k, phi k w * lam_p k ≤ pay v x w) ∧
              (p ≤ w → t * r * p + ∑ k, phi k w * lam_p k ≤ pay v x w) := by
            intro w hw hw_notG hw_pos
            have hG_gt_ne : (G.filter (w < ·)).Nonempty := by
              refine ⟨vbar, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
              · rw [← hg_last]
                exact Finset.mem_image_of_mem g (Finset.mem_univ _)
              · refine lt_of_le_of_ne hw.2 fun hEq => hw_notG ?_
                rw [hEq, ← hg_last]
                exact Finset.mem_image_of_mem g (Finset.mem_univ _)
            let b := (G.filter (w < ·)).min' hG_gt_ne
            have hb_mem_filt := Finset.min'_mem (G.filter (w < ·)) hG_gt_ne
            have hb_in_G : b ∈ G := (Finset.mem_filter.mp hb_mem_filt).1
            have hw_lt_b : w < b := (Finset.mem_filter.mp hb_mem_filt).2
            rcases Finset.mem_image.mp hb_in_G with ⟨j, _, hgj_eq⟩
            have hb_pos : 0 < g j := by rw [hgj_eq]; exact lt_trans hw_pos hw_lt_b
            -- No point of G lies in Ioo w b
            have hnoG : ∀ y ∈ G, y ∉ Ioo w b := by
              intro y hy hyin
              have hle : b ≤ y := Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hyin.1⟩)
              linarith [hyin.2]
            -- Also no point of B lies in Ioo w b
            have hnoB : ∀ c ∈ B, c ∉ Ioo w b := by
              intro c hc
              rcases B_in_extGrid (vbar := vbar) hu hc with ⟨j', hj'⟩
              exact hnoG c (hj' ▸ Finset.mem_image_of_mem g (Finset.mem_univ j'))
            -- Monotonicity of phi k on Ioo w b (actually on piece containing Ioo w b)
            -- Even simpler: find piece containing w!
            let G_le := insert (0 : ℝ) (G.filter (· < w))
            let a := G_le.max' (Finset.insert_nonempty _ _)
            have ha_ge : 0 ≤ a := Finset.le_max' G_le 0 (Finset.mem_insert_self _ _)
            have ha_lt_w : a < w := by
              rw [Finset.max'_lt_iff]
              intro y hy
              rw [Finset.mem_insert] at hy
              rcases hy with rfl | hy
              · exact hw_pos
              · exact (Finset.mem_filter.mp hy).2
            have hnoG_ab : ∀ y ∈ G, y ∉ Ioo a b := by
              intro y hy hyin
              rcases lt_trichotomy y w with hlt | rfl | hgt
              · have hle : y ≤ a := Finset.le_max' G_le y
                  (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, hlt⟩))
                linarith [hyin.1]
              · exact hw_notG hy
              · exact hnoG y hy ⟨hgt, hyin.2⟩
            have hnoB_ab : ∀ c ∈ B, c ∉ Ioo a b := by
              intro c hc
              rcases B_in_extGrid (vbar := vbar) hu hc with ⟨j', hj'⟩
              exact hnoG_ab c (hj' ▸ Finset.mem_image_of_mem g (Finset.mem_univ j'))
            have hb_le_vbar : b ≤ vbar := hgj_eq ▸ (hg_range j).2
            rcases exists_piece_of_disjoint ha_ge hb_le_vbar (lt_trans ha_lt_w hw_lt_b) hnoB_ab with
              ⟨a', b', ha', hb', hpiece⟩
            have hphi_le : ∀ k, phi k w ≤ phiLow phi g k j := by
              intro k
              have htend := tendsto_phiLow hB hg_range k j hb_pos
              rw [hgj_eq] at htend
              refine ge_of_tendsto htend ?_
              filter_upwards [Ioo_mem_nhdsLT hw_lt_b] with y hy
              have hw_in : w ∈ Ioo a' b' :=
                ⟨lt_of_le_of_lt ha' ha_lt_w, lt_of_lt_of_le hw_lt_b hb'⟩
              have hy_in : y ∈ Ioo a' b' :=
                ⟨lt_of_le_of_lt ha' (lt_trans ha_lt_w hy.1), lt_of_lt_of_le hy.2 hb'⟩
              exact ((hB.2 k).2.1 a' b' hpiece).2 hw_in hy_in (le_of_lt hy.1)
            have hsum_le : ∑ k, phi k w * lam_p k ≤ ∑ k, phiLow phi g k j * lam_p k :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hphi_le k) (hlam_p_nn k)
            have hpay_eq_R : pay v x w = Rsum v x g j := by
              unfold pay Rsum
              refine Finset.sum_congr rfl fun l _ => ?_
              have hiff : v l ≤ w ↔ v l < g j := by
                rw [hgj_eq]
                constructor
                · intro hle; exact lt_of_le_of_lt hle hw_lt_b
                · intro hlt
                  by_contra hgt
                  push_neg at hgt
                  rcases v_in_extGrid (vbar := vbar) hu l with ⟨j', hj'⟩
                  exact hnoG (v l) (hj' ▸ Finset.mem_image_of_mem g (Finset.mem_univ j')) ⟨hgt, hlt⟩
              by_cases h1 : v l ≤ w
              · rw [if_pos h1, if_pos (hiff.mp h1), mul_comm]
              · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
            rw [hpay_eq_R]
            refine ⟨fun _ => hsum_le.trans (hI_all j), fun hpw => ?_⟩
            have hpgj : p ≤ g j := by rw [hgj_eq]; exact le_of_lt (lt_of_le_of_lt hpw hw_lt_b)
            linarith [hI2 j hpgj]
          -- Helper: right-limit deduction when F is right-continuous at w < vbar
          have hRightCont : ∀ w ∈ Icc 0 vbar, w < vbar →
              (∀ k, ContinuousWithinAt (phi k) (Ici w) w) →
              (w < p → ∑ k, phi k w * lam_p k ≤ pay v x w) ∧
              (p ≤ w → t * r * p + ∑ k, phi k w * lam_p k ≤ pay v x w) := by
            intro w hw hw_lt_vbar hrc
            have hG_gt_ne : (G.filter (w < ·)).Nonempty := by
              refine ⟨vbar, Finset.mem_filter.mpr ⟨?_, hw_lt_vbar⟩⟩
              rw [← hg_last]
              exact Finset.mem_image_of_mem g (Finset.mem_univ _)
            let b := (G.filter (w < ·)).min' hG_gt_ne
            have hb_mem := Finset.min'_mem (G.filter (w < ·)) hG_gt_ne
            have hw_lt_b : w < b := (Finset.mem_filter.mp hb_mem).2
            have hb_le_vbar : b ≤ vbar := by
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hb_mem).1 with ⟨j, _, hgj⟩
              change g j = b at hgj
              rw [← hgj]
              exact (hg_range j).2
            have hnoG : ∀ y ∈ G, y ∉ Ioo w b := by
              intro y hy hyin
              have hle : b ≤ y := Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hyin.1⟩)
              linarith [hyin.2]
            have hpay_const : ∀ w' ∈ Ioo w b, pay v x w' = pay v x w := by
              intro w' hw'
              unfold pay
              refine Finset.sum_congr rfl fun l _ => ?_
              have hiff : v l ≤ w' ↔ v l ≤ w := by
                constructor
                · intro hle
                  by_contra hgt
                  push_neg at hgt
                  rcases v_in_extGrid (vbar := vbar) hu l with ⟨j', hj'⟩
                  exact hnoG (v l) (hj' ▸ Finset.mem_image_of_mem g (Finset.mem_univ j'))
                    ⟨hgt, lt_of_le_of_lt hle hw'.2⟩
                · intro hle; exact le_trans hle (le_of_lt hw'.1)
              by_cases h1 : v l ≤ w'
              · rw [if_pos h1, if_pos (hiff.mp h1)]
              · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
            have htend : Tendsto (fun w' => ∑ k, phi k w' * lam_p k) (𝓝[>] w)
                (𝓝 (∑ k, phi k w * lam_p k)) := by
              refine tendsto_finsetSum _ fun k _ => ?_
              exact ((hrc k).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).mul_const _
            refine ⟨fun hwp => ?_, fun hpw => ?_⟩
            · refine le_of_tendsto htend ?_
              have hmin_gt : w < min b p := lt_min hw_lt_b hwp
              filter_upwards [Ioo_mem_nhdsGT hmin_gt] with w' hw'
              have hw'_Ioo : w' ∈ Ioo w b := ⟨hw'.1, lt_of_lt_of_le hw'.2 (min_le_left _ _)⟩
              have hw'_Icc : w' ∈ Icc 0 vbar :=
                ⟨le_trans hw.1 (le_of_lt hw'.1), le_trans (le_of_lt hw'_Ioo.2) hb_le_vbar⟩
              have hw'_notG : w' ∉ G := fun h => hnoG w' h hw'_Ioo
              have hw'_pos : 0 < w' := lt_of_le_of_lt hw.1 hw'.1
              rw [← hpay_const w' hw'_Ioo]
              exact (hCaseA w' hw'_Icc hw'_notG hw'_pos).1 (lt_of_lt_of_le hw'.2 (min_le_right _ _))
            · have htend_add : Tendsto (fun w' => t * r * p + ∑ k, phi k w' * lam_p k) (𝓝[>] w)
                  (𝓝 (t * r * p + ∑ k, phi k w * lam_p k)) :=
                tendsto_const_nhds.add htend
              refine le_of_tendsto htend_add ?_
              filter_upwards [Ioo_mem_nhdsGT hw_lt_b] with w' hw'
              have hw'_Icc : w' ∈ Icc 0 vbar :=
                ⟨le_trans hw.1 (le_of_lt hw'.1), le_trans (le_of_lt hw'.2) hb_le_vbar⟩
              have hw'_notG : w' ∉ G := fun h => hnoG w' h hw'
              have hw'_pos : 0 < w' := lt_of_le_of_lt hw.1 hw'.1
              rw [← hpay_const w' hw']
              exact (hCaseA w' hw'_Icc hw'_notG hw'_pos).2 (le_of_lt (lt_of_le_of_lt hpw hw'.1))
          -- Now prove both branches of Feasible3 for all w ∈ Icc 0 vbar!
          have hAll : ∀ w ∈ Icc 0 vbar,
              (w < p → ∑ k, phi k w * lam_p k ≤ pay v x w) ∧
              (p ≤ w → t * r * p + ∑ k, phi k w * lam_p k ≤ pay v x w) := by
            intro w hw
            rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
            · -- w = 0 < p ≤ vbar
              exact hRightCont 0 hw (lt_of_lt_of_le hp_pos hp.2) (fun k => (hB.2 k).2.2.1)
            · by_cases hwG : w ∈ G
              · rcases Finset.mem_image.mp hwG with ⟨j, _, hgj_eq⟩
                have hgj_pos : 0 < g j := hgj_eq ▸ hw_pos
                -- Helper when all phi k are left-continuous at w
                have hLeftCont : (∀ k, ContinuousWithinAt (phi k) (Iic w) w) →
                    (w < p → ∑ k, phi k w * lam_p k ≤ pay v x w) ∧
                    (p ≤ w → t * r * p + ∑ k, phi k w * lam_p k ≤ pay v x w) := by
                  intro hlc
                  have hsum_eq : ∑ k, phi k w * lam_p k = ∑ k, phiLow phi g k j * lam_p k := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [← hgj_eq, phiLow_eq_of_left_cont k j hgj_pos (hgj_eq ▸ hlc k)]
                  have hR_le : Rsum v x g j ≤ pay v x w := by
                    rw [← hgj_eq]
                    exact Rsum_le_pay hv_range hx g j
                  rw [hsum_eq]
                  refine ⟨fun hwp => (hI1 j (hgj_eq ▸ hwp)).trans hR_le,
                          fun hpw => (hI2 j (hgj_eq ▸ hpw)).trans hR_le⟩
                rcases eq_or_lt_of_le hw.2 with rfl | hw_lt_vbar
                · -- w = vbar
                  exact hLeftCont (fun k => (hB.2 k).2.2.2)
                · -- 0 < w < vbar
                  by_cases hwB : w ∈ B
                  · rcases hCS w hwB with hlc | hrc
                    · exact hLeftCont hlc
                    · exact hRightCont w hw hw_lt_vbar hrc
                  · -- w ∉ B and 0 < w < vbar: w lies inside a single open piece of B!
                    let B_lt := insert (0 : ℝ) (B.filter (· < w))
                    let B_gt := insert vbar (B.filter (w < ·))
                    let a := B_lt.max' (Finset.insert_nonempty _ _)
                    let b := B_gt.min' (Finset.insert_nonempty _ _)
                    have ha_ge : 0 ≤ a := Finset.le_max' B_lt 0 (Finset.mem_insert_self _ _)
                    have ha_lt : a < w := by
                      rw [Finset.max'_lt_iff]
                      intro c hc
                      rw [Finset.mem_insert] at hc
                      rcases hc with rfl | hc
                      · exact hw_pos
                      · exact (Finset.mem_filter.mp hc).2
                    have hb_le : b ≤ vbar := Finset.min'_le B_gt vbar (Finset.mem_insert_self _ _)
                    have hw_lt_b : w < b := by
                      rw [Finset.lt_min'_iff]
                      intro c hc
                      rw [Finset.mem_insert] at hc
                      rcases hc with rfl | hc
                      · exact hw_lt_vbar
                      · exact (Finset.mem_filter.mp hc).2
                    have hnoB : ∀ c ∈ B, c ∉ Ioo a b := by
                      intro c hc hcin
                      rcases lt_trichotomy c w with hlt | rfl | hgt
                      · have hle : c ≤ a := Finset.le_max' B_lt c
                          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hlt⟩))
                        linarith [hcin.1]
                      · exact hwB hc
                      · have hge : b ≤ c := Finset.min'_le B_gt c
                          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hgt⟩))
                        linarith [hcin.2]
                    rcases exists_piece_of_disjoint ha_ge hb_le (lt_trans ha_lt hw_lt_b) hnoB with
                      ⟨a', b', ha', hb', hpiece⟩
                    have hlc : ∀ k, ContinuousWithinAt (phi k) (Iic w) w := by
                      intro k
                      have hcont_at : ContinuousAt (phi k) w :=
                        ((hB.2 k).2.1 a' b' hpiece).1.continuousAt
                          (Ioo_mem_nhds (lt_of_le_of_lt ha' ha_lt) (lt_of_lt_of_le hw_lt_b hb'))
                      exact hcont_at.continuousWithinAt
                    exact hLeftCont hlc
              · exact hCaseA w hw hwG hw_pos
          exact ⟨fun w hw => (hAll w ⟨hw.1, le_trans (le_of_lt hw.2) hp.2⟩).1 hw.2,
                 fun w hw => (hAll w ⟨le_trans hp.1 hw.1, hw.2⟩).2 hw.1⟩
    unfold value3
    exact le_iSup_of_le (t * r) (le_iSup_of_le lam3 (le_iSup_of_le hfeas3 (le_refl _)))
