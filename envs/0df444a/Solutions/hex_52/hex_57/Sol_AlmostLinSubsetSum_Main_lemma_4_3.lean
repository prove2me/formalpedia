-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:34:46.730738+00:00
-- url     : https://prove2.me/submissions/e52f3e83-7114-4c6b-8dee-8993412814f2

import Definitions.hex_66.hex_8f.Def_AlmostLinSubsetSum_Main_Basic

set_option autoImplicit false

open AlmostLinSubsetSum.Main
open scoped BigOperators

theorem solution {ι : Type*} [DecidableEq ι] {r : ℕ} (u : ι → Fin r → ℤ)
    (IR IG : Finset ι) (hdisj : Disjoint IR IG)
    (γ : Fin r → ℕ) (hγ : ∀ j, 1 ≤ γ j)
    (hu : ∀ i ∈ IR ∪ IG, toReal (u i) ∈ box (fun j => (γ j : ℝ)))
    (lam : ℝ) (hlam : (r : ℝ) ≤ lam)
    (hfill : ∀ z : Fin r → ℤ, toReal z ∈ dilate lam (box (fun j => (γ j : ℝ))) →
      z ∈ subsetSums IR u) :
    ∀ z : Fin r → ℤ, toReal z ∈ zonotope IG (fun i => toReal (u i)) →
      z ∈ subsetSums (IR ∪ IG) u := by
  classical
  intro z hz
  let w (i : ι) := toReal (u i)
  let frac (c : ι → ℝ) := IG.filter (fun i => 0 < c i ∧ c i < 1)
  let valid (c : ι → ℝ) : Prop :=
    (∀ i ∈ IG, 0 ≤ c i ∧ c i ≤ 1) ∧ toReal z = ∑ i ∈ IG, c i • w i
  have hex : ∃ k : ℕ, ∃ c, valid c ∧ (frac c).card = k := by
    obtain ⟨c, hc, hsum⟩ := hz
    exact ⟨_, c, ⟨hc, hsum⟩, rfl⟩
  obtain ⟨c, hc, hcard⟩ := Nat.find_spec hex
  have few : (frac c).card ≤ r := by
    by_contra! hlarge
    let F := frac c
    have dep : ¬ LinearIndependent ℝ (fun i : F => w i) := by
      intro hind
      have hr := hind.fintype_card_le_finrank
      simp only [Fintype.card_coe, Module.finrank_fin_fun] at hr
      exact (not_le_of_gt hlarge) hr
    obtain ⟨a, ha, j, hj⟩ := Fintype.not_linearIndependent_iff.mp dep
    let b : ι → ℝ := Subtype.val.extend a 0
    have b_in (i : ι) (hi : i ∈ F) : b i = a ⟨i, hi⟩ :=
      Subtype.val_injective.extend_apply a 0 ⟨i, hi⟩
    have b_out (i : ι) (hi : i ∉ F) : b i = 0 :=
      Function.extend_apply' (f := (Subtype.val : F → ι)) a (fun _ => 0) i
        (fun ⟨j, hj⟩ => hi (hj ▸ j.property))
    have zero_sum : ∑ i ∈ IG, b i • w i = 0 := by
      calc
        _ = ∑ i ∈ F, b i • w i := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i _ hi
          rw [b_out i hi, zero_smul]
        _ = ∑ i : F, a i • w i := by
          rw [← Finset.sum_finset_coe]
          apply Finset.sum_congr rfl
          intro i _
          rw [b_in i i.property]
          rfl
        _ = 0 := ha
    let nonzero := F.filter (fun i => b i ≠ 0)
    have hnz : nonzero.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨j.property, by rwa [b_in j j.property]⟩⟩
    let limit (i : ι) := if 0 < b i then (1 - c i) / b i else c i / (-(b i))
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image nonzero limit hnz
    let δ := limit i₀
    have pos_limit (i : ι) (hi : i ∈ nonzero) : 0 < limit i := by
      obtain ⟨hF, hb⟩ := Finset.mem_filter.mp hi
      have hci := (Finset.mem_filter.mp hF).2
      dsimp [limit]
      split_ifs with hbi
      · exact div_pos (sub_pos.mpr hci.2) hbi
      · exact div_pos hci.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hbi) hb))
    have hδ := pos_limit i₀ hi₀
    let c' (i : ι) := c i + δ * b i
    have hcb (i : ι) (hi : i ∈ IG) : 0 ≤ c' i ∧ c' i ≤ 1 := by
      obtain ⟨hlo, hhi⟩ := hc.1 i hi
      by_cases hb : b i = 0
      · simpa [c', hb] using hc.1 i hi
      have hF : i ∈ F := by
        by_contra h
        exact hb (b_out i h)
      have hδle := hmin i (Finset.mem_filter.mpr ⟨hF, hb⟩)
      by_cases hbpos : 0 < b i
      · rw [show limit i = (1 - c i) / b i by simp [limit, hbpos]] at hδle
        exact ⟨add_nonneg hlo (mul_nonneg hδ.le hbpos.le), by
          dsimp [c']
          linarith [(le_div_iff₀ hbpos).mp hδle]⟩
      · have hbneg : 0 < -(b i) := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hbpos) hb)
        rw [show limit i = c i / (-(b i)) by simp [limit, hbpos]] at hδle
        refine ⟨?_, ?_⟩ <;> dsimp [c']
        · linarith [(le_div_iff₀ hbneg).mp hδle]
        · linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le (le_of_not_gt hbpos)]
    have hval : valid c' := by
      refine ⟨hcb, ?_⟩
      rw [hc.2]
      simp only [c', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
        zero_sum, smul_zero, add_zero]
    have hsubset : frac c' ⊆ F := by
      intro i hi
      by_contra hout
      have hci : c' i = c i := by simp [c', b_out i hout]
      have := Finset.mem_filter.mp hi
      exact hout (Finset.mem_filter.mpr ⟨this.1, by simpa only [hci] using this.2⟩)
    have hi₀F := (Finset.mem_filter.mp hi₀).1
    have hexclude : i₀ ∉ frac c' := by
      have hb := (Finset.mem_filter.mp hi₀).2
      intro hi
      have h := (Finset.mem_filter.mp hi).2
      by_cases hbpos : 0 < b i₀
      · have heq : c' i₀ = 1 := by
          simp only [c', δ, limit, if_pos hbpos]
          field_simp
          <;> ring
        linarith [h.2]
      · have heq : c' i₀ = 0 := by
          simp only [c', δ, limit, if_neg hbpos]
          field_simp
          <;> ring
        linarith [h.1]
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsubset, fun heq => hexclude (heq ▸ hi₀F)⟩)
    have hle := Nat.find_min' hex ⟨c', hval, rfl⟩
    exact (not_lt_of_ge hle) (hcard ▸ hlt)
  let X := IG.filter (fun i => c i = 1)
  let e := z - ∑ i ∈ X, u i
  have e_sum : toReal e = ∑ i ∈ frac c, c i • w i := by
    have hsplit :
        (∑ i ∈ IG, c i • w i) =
          (∑ i ∈ X, w i) + ∑ i ∈ frac c, c i • w i := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hci : c i = 1
      · simp [hci]
      · by_cases hzero : c i = 0
        · simp [hzero]
        · have hp : 0 < c i := lt_of_le_of_ne (hc.1 i hi).1 (Ne.symm hzero)
          have hlt : c i < 1 := lt_of_le_of_ne (hc.1 i hi).2 hci
          simp [hci, hp, hlt]
    have he : toReal e = toReal z - ∑ i ∈ X, w i := by
      ext j
      simp [e, w, toReal, Finset.sum_apply, Int.cast_sum, Int.cast_sub]
    rw [he, hc.2, hsplit, add_sub_cancel_left]
  have e_bound (j : Fin r) : |toReal e j| ≤ lam * (γ j : ℝ) := by
    rw [e_sum, Finset.sum_apply]
    calc
      _ ≤ ∑ i ∈ frac c, |(c i • w i) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ frac c, (γ j : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiG := (Finset.mem_filter.mp hi).1
        have h := hu i (Finset.mem_union_right _ hiG) j
        change |c i * w i j| ≤ _
        rw [abs_mul, abs_of_nonneg (hc.1 i hiG).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hc.1 i hiG).2).trans h
      _ = ((frac c).card : ℝ) * γ j := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr few).trans hlam) (by positivity)
  have elam : toReal e ∈ dilate lam (box (fun j => (γ j : ℝ))) := by
    have hnonneg : 0 ≤ lam := le_trans (by positivity : 0 ≤ (r : ℝ)) hlam
    by_cases hl : 0 < lam
    · refine ⟨fun j => toReal e j / lam, ?_, ?_⟩
      · intro j
        rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
        simpa only [mul_comm] using e_bound j
      · ext j
        change lam * (toReal e j / lam) = _
        field_simp
    · have hzero : lam = 0 := le_antisymm (le_of_not_gt hl) hnonneg
      refine ⟨0, fun _ => by simp, ?_⟩
      simp only [hzero, zero_smul]
      ext j
      have h := e_bound j
      simp [hzero] at h
      exact h.symm
  obtain ⟨R, hR, hRsum⟩ := hfill e elam
  have hX : X ⊆ IG := Finset.filter_subset _ _
  refine ⟨R ∪ X, Finset.union_subset_union hR hX, ?_⟩
  rw [Finset.sum_union (hdisj.mono hR hX), hRsum]
  exact sub_add_cancel _ _


