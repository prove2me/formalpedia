-- Prove2me | solution 1 for SecondBestMatch.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:37:14.233481+00:00
-- url     : https://prove2.me/submissions/cf5c0934-bb86-448f-bd3a-f19dc47acf7e

import Mathlib
import Definitions.hex_37.hex_2d.Def_MatchingGFT_TightE_Regularity
import Definitions.hex_c3.hex_7b.Def_MatchingGFT_TightE_Quantile
import Definitions.hex_69.hex_54.Def_MatchingGFT_TightE_Regions
import Definitions.hex_7c.hex_af.Def_SecondBestMatch_IsFiniteSupportLaw
import Definitions.hex_37.hex_af.Def_SecondBestMatch_discVirtualValue
import Definitions.hex_e7.hex_9c.Def_SecondBestMatch_gCoeff
import Definitions.hex_ef.hex_b5.Def_SecondBestMatch_betaExpect
import Definitions.hex_01.hex_5d.Def_SecondBestMatch_contractRegion
import Definitions.hex_63.hex_f4.Def_SecondBestMatch_LibQ

open MeasureTheory Set Filter Topology MatchingGFT.TightE

set_option linter.unusedSectionVars false

namespace SecondBestMatch.L44Aux

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem atoms_finite (hfin : IsFiniteSupportLaw μ) : (atoms μ).Finite := by
  obtain ⟨s, hs⟩ := hfin
  refine s.finite_toSet.subset fun x hx => ?_
  by_contra hxs
  have : μ {x} ≤ μ (↑s)ᶜ := measure_mono (by simpa using hxs)
  rw [hs] at this
  exact (lt_irrefl _ (lt_of_lt_of_le hx this))

theorem atoms_subset (hμ : IsSupportedOnUnit μ) : atoms μ ⊆ Icc 0 1 := by
  intro x hx
  by_contra hxs
  have h0 : μ (Icc (0:ℝ) 1)ᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_Icc).2 hμ
  have : μ {x} ≤ μ (Icc (0:ℝ) 1)ᶜ := measure_mono (by simpa using hxs)
  rw [h0] at this
  exact (lt_irrefl _ (lt_of_lt_of_le hx this))

theorem null_of_no_atoms (hfin : IsFiniteSupportLaw μ) (T : Set ℝ) (hT : ∀ x ∈ T, x ∉ atoms μ) :
    μ T = 0 := by
  obtain ⟨s, hs⟩ := hfin
  have h1 : μ (T ∩ ↑s) = 0 := by
    have hc : (T ∩ ↑s).Countable := (s.finite_toSet.subset inter_subset_right).countable
    rw [← biUnion_of_singleton (T ∩ ↑s)]
    refine (measure_biUnion_null_iff hc).2 fun x hx => ?_
    have := hT x hx.1
    simp only [atoms, mem_setOf_eq, not_lt, nonpos_iff_eq_zero] at this
    exact this
  refine measure_mono_null (t := (T ∩ ↑s) ∪ (↑s)ᶜ) ?_ (measure_union_null h1 hs)
  intro x hx
  by_cases h : x ∈ (s : Set ℝ)
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr h

theorem real_pos_of_atom {w : ℝ} (hw : w ∈ atoms μ) : 0 < μ.real {w} := by
  unfold Measure.real
  exact ENNReal.toReal_pos (ne_of_gt hw) (measure_ne_top _ _)

theorem Ici_split (w : ℝ) : μ.real (Ici w) = μ.real (Ioi w) + μ.real {w} := by
  rw [← Ioi_insert, insert_eq, measureReal_union (by simp) measurableSet_Ioi]; ring

/-- the next atom above `w` and the tail-mass identity -/
theorem next_atom (hfin : IsFiniteSupportLaw μ) (w : ℝ) (hne : (atoms μ ∩ Ioi w).Nonempty) :
    sInf (atoms μ ∩ Ioi w) ∈ atoms μ ∩ Ioi w ∧
      μ.real (Ici (sInf (atoms μ ∩ Ioi w))) = μ.real (Ioi w) := by
  have hf : (atoms μ ∩ Ioi w).Finite := (atoms_finite μ hfin).subset inter_subset_left
  have hmem := hne.csInf_mem hf
  refine ⟨hmem, ?_⟩
  set w' := sInf (atoms μ ∩ Ioi w)
  have hsub : Ici w' ⊆ Ioi w := Ici_subset_Ioi.2 hmem.2
  have hnull : μ (Ioo w w') = 0 := by
    refine null_of_no_atoms μ hfin _ fun x hx hxa => ?_
    have : w' ≤ x := csInf_le hf.bddBelow ⟨hxa, hx.1⟩
    exact absurd hx.2 (not_lt.2 this)
  apply le_antisymm (measureReal_mono hsub)
  have : Ioi w ⊆ Ioo w w' ∪ Ici w' := by
    intro x hx; by_cases h : x < w'
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (not_lt.1 h)
  calc μ.real (Ioi w) ≤ μ.real (Ioo w w' ∪ Ici w') := measureReal_mono this
    _ ≤ μ.real (Ioo w w') + μ.real (Ici w') := measureReal_union_le _ _
    _ = μ.real (Ici w') := by rw [measureReal_def, hnull]; simp

theorem no_next_atom (hfin : IsFiniteSupportLaw μ) (w : ℝ) (hne : ¬ (atoms μ ∩ Ioi w).Nonempty) :
    μ.real (Ioi w) = 0 := by
  have : μ (Ioi w) = 0 := null_of_no_atoms μ hfin _ fun x hx hxa => hne ⟨x, hxa, hx⟩
  rw [measureReal_def, this]; rfl

/-- quantile is constant on the rank interval of an atom -/
theorem quantile_eq_of_mem (w r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (h1 : μ.real (Ioi w) < r) (h2 : r ≤ μ.real (Ici w)) : buyerQuantile μ r = w := by
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    have := (Bridge.AuxB.bq_ge_iff μ hr (buyerQuantile μ r)).1 le_rfl
    have h3 : μ.real (Ici (buyerQuantile μ r)) ≤ μ.real (Ioi w) :=
      measureReal_mono (Ici_subset_Ioi.2 hlt)
    linarith
  · exact (Bridge.AuxB.bq_ge_iff μ hr w).2 h2

theorem atoms_nonempty (hfin : IsFiniteSupportLaw μ) : (atoms μ).Nonempty := by
  by_contra h
  have : μ univ = 0 := null_of_no_atoms μ hfin _ fun x _ hx => h ⟨x, hx⟩
  simp at this

theorem min_atom_mass (hfin : IsFiniteSupportLaw μ) :
    μ.real (Ici (sInf (atoms μ))) = 1 := by
  have hf := atoms_finite μ hfin
  set w0 := sInf (atoms μ)
  have hnull : μ (Iio w0) = 0 := null_of_no_atoms μ hfin _ fun x hx hxa =>
    absurd hx (not_lt.2 (csInf_le hf.bddBelow hxa))
  have : μ (Ici w0) = 1 := by
    rw [← compl_Iio, prob_compl_eq_one_iff measurableSet_Iio]; exact hnull
  rw [measureReal_def, this]; rfl

/-- the quantile at an interior rank is an atom whose rank interval contains the rank -/
theorem quantile_atom (hfin : IsFiniteSupportLaw μ) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    buyerQuantile μ r ∈ atoms μ ∧ μ.real (Ioi (buyerQuantile μ r)) < r ∧
      r ≤ μ.real (Ici (buyerQuantile μ r)) := by
  have hf := atoms_finite μ hfin
  set C := {w | w ∈ atoms μ ∧ r ≤ μ.real (Ici w)}
  have hCf : C.Finite := hf.subset fun w hw => hw.1
  have hCne : C.Nonempty := ⟨sInf (atoms μ), (atoms_nonempty μ hfin).csInf_mem hf,
    by rw [min_atom_mass μ hfin]; exact hr.2.le⟩
  have hw := hCne.csSup_mem hCf
  set w := sSup C
  have hlt : μ.real (Ioi w) < r := by
    by_cases hne : (atoms μ ∩ Ioi w).Nonempty
    · obtain ⟨⟨ha, hgt⟩, heq⟩ := next_atom μ hfin w hne
      rw [← heq]
      by_contra hle; push Not at hle
      have : sInf (atoms μ ∩ Ioi w) ≤ w := le_csSup hCf.bddAbove ⟨ha, hle⟩
      exact absurd hgt (not_lt.2 this)
    · rw [no_next_atom μ hfin w hne]; exact hr.1
  have hq := quantile_eq_of_mem μ w r hr hlt hw.2
  rw [hq]
  exact ⟨hw.1, hlt, hw.2⟩


theorem Q_of_nonpos {r : ℝ} (hr : r ≤ 0) : buyerQuantile μ r = 0 := by
  unfold buyerQuantile
  have : {x : ℝ | r ≤ μ.real (Ici x)} = univ :=
    eq_univ_of_forall fun x => le_trans hr measureReal_nonneg
  rw [this, Real.sSup_univ]

theorem Q_of_gt_one {r : ℝ} (hr : 1 < r) : buyerQuantile μ r = 0 := by
  unfold buyerQuantile
  have : {x : ℝ | r ≤ μ.real (Ici x)} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => absurd (le_trans hx measureReal_le_one) (not_le.2 hr)
  rw [this, Real.sSup_empty]

theorem range_Q_finite (hfin : IsFiniteSupportLaw μ) : (range (buyerQuantile μ)).Finite := by
  refine (((atoms_finite μ hfin).insert (buyerQuantile μ 1)).insert 0).subset ?_
  rintro _ ⟨r, rfl⟩
  rcases le_or_gt r 0 with h | h
  · exact Or.inl (Q_of_nonpos μ h)
  rcases lt_trichotomy r 1 with h1 | h1 | h1
  · exact Or.inr (Or.inr (quantile_atom μ hfin r ⟨h, h1⟩).1)
  · exact Or.inr (Or.inl (by rw [h1]))
  · exact Or.inl (Q_of_gt_one μ h1)

theorem measurable_comp_Q (hfin : IsFiniteSupportLaw μ) (ψ : ℝ → ℝ) :
    Measurable fun r => ψ (buyerQuantile μ r) := by
  intro t _
  have : (fun r => ψ (buyerQuantile μ r)) ⁻¹' t =
      buyerQuantile μ ⁻¹' (ψ ⁻¹' t ∩ range (buyerQuantile μ)) := by
    ext r; simp
  rw [this]
  exact Bridge.measurable_buyerQuantile μ
    (((range_Q_finite μ hfin).subset inter_subset_right).countable.measurableSet)

theorem bdd_comp_Q (hfin : IsFiniteSupportLaw μ) (ψ : ℝ → ℝ) :
    ∃ M, ∀ r, |ψ (buyerQuantile μ r)| ≤ M := by
  obtain ⟨M, hM⟩ := (((range_Q_finite μ hfin).image ψ).image abs).bddAbove
  exact ⟨M, fun r => hM (mem_image_of_mem _ (mem_image_of_mem _ (mem_range_self r)))⟩

theorem intervalIntegrable_comp_Q (hfin : IsFiniteSupportLaw μ) (ψ : ℝ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun r => ψ (buyerQuantile μ r)) volume a b := by
  obtain ⟨M, hM⟩ := bdd_comp_Q μ hfin ψ
  have h : ∀ s : Set ℝ, volume s ≠ ⊤ → IntegrableOn (fun r => ψ (buyerQuantile μ r)) s volume :=
    fun s hs => Measure.integrableOn_of_bounded hs
      (measurable_comp_Q μ hfin ψ).aestronglyMeasurable (Eventually.of_forall fun r => (Real.norm_eq_abs _).trans_le (hM r))
  exact ⟨h _ (by simp), h _ (by simp)⟩

theorem integral_const_on {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hg : ∀ r ∈ Ioo a b, g r = c) :
    ∫ r in a..b, g r = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hg, setIntegral_const, Real.volume_real_Ioo_of_le hab,
    smul_eq_mul]

/-- `P(x) = ∫_0^x φ(Q r) dr` -/
noncomputable def P (x : ℝ) : ℝ := ∫ r in (0:ℝ)..x, discVirtualValue μ (buyerQuantile μ r)

theorem P_split (hfin : IsFiniteSupportLaw μ) (w : ℝ) (hw : w ∈ atoms μ) (x : ℝ)
    (hx1 : μ.real (Ioi w) ≤ x) (hx2 : x ≤ μ.real (Ici w)) :
    P μ x = P μ (μ.real (Ioi w)) + (x - μ.real (Ioi w)) * discVirtualValue μ w := by
  unfold P
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := μ.real (Ioi w))
    (intervalIntegrable_comp_Q μ hfin _ _ _) (intervalIntegrable_comp_Q μ hfin _ _ _)]
  congr 1
  refine integral_const_on hx1 fun r hr => ?_
  have h0 : 0 ≤ μ.real (Ioi w) := measureReal_nonneg
  have h1 : μ.real (Ici w) ≤ 1 := measureReal_le_one
  rw [quantile_eq_of_mem μ w r ⟨by linarith [hr.1], by linarith [hr.2]⟩ hr.1 (by linarith [hr.2])]

theorem phi_top (w : ℝ) (h : μ.real (Ioi w) = 0) : discVirtualValue μ w = w := by
  unfold discVirtualValue; rw [h]; simp

theorem P_atom (hfin : IsFiniteSupportLaw μ) :
    ∀ n : ℕ, ∀ w ∈ atoms μ, (atoms μ ∩ Ioi w).ncard ≤ n →
      P μ (μ.real (Ici w)) = μ.real (Ici w) * w := by
  intro n
  induction n with
  | zero =>
    intro w hw hn
    have hne : ¬ (atoms μ ∩ Ioi w).Nonempty := fun h =>
      absurd ((Set.ncard_pos ((atoms_finite μ hfin).subset inter_subset_left)).2 h) (by omega)
    have hT := no_next_atom μ hfin w hne
    rw [P_split μ hfin w hw _ (by rw [Ici_split]; linarith [measureReal_nonneg (μ := μ) (s := {w})])
      le_rfl, hT, phi_top μ w hT]
    simp [P, Ici_split, hT]
  | succ n ih =>
    intro w hw hn
    by_cases hne : (atoms μ ∩ Ioi w).Nonempty
    · obtain ⟨⟨ha, hgt⟩, heq⟩ := next_atom μ hfin w hne
      set w' := sInf (atoms μ ∩ Ioi w)
      have hsub : atoms μ ∩ Ioi w' ⊂ atoms μ ∩ Ioi w := by
        refine ⟨fun x hx => ⟨hx.1, mem_Ioi.2 (lt_trans (mem_Ioi.1 hgt) (mem_Ioi.1 hx.2))⟩, fun h => ?_⟩
        exact lt_irrefl _ (mem_Ioi.1 (h ⟨ha, hgt⟩).2)
      have hlt := Set.ncard_lt_ncard hsub ((atoms_finite μ hfin).subset inter_subset_left)
      have ih' := ih w' ha (by omega)
      rw [heq] at ih'
      have hm := real_pos_of_atom μ hw
      rw [P_split μ hfin w hw _ (by rw [Ici_split]; linarith) le_rfl, ih']
      unfold discVirtualValue
      rw [Ici_split]
      field_simp
      ring
    · have hT := no_next_atom μ hfin w hne
      rw [P_split μ hfin w hw _ (by rw [Ici_split]; linarith [measureReal_nonneg (μ := μ) (s := {w})])
        le_rfl, hT, phi_top μ w hT]
      simp [P, Ici_split, hT]

theorem P_ge (hfin : IsFiniteSupportLaw μ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    x * buyerQuantile μ x ≤ P μ x := by
  obtain ⟨hw, hlt, hle⟩ := quantile_atom μ hfin x hx
  set w := buyerQuantile μ x
  rw [P_split μ hfin w hw x hlt.le hle]
  by_cases hne : (atoms μ ∩ Ioi w).Nonempty
  · obtain ⟨⟨ha, hgt⟩, heq⟩ := next_atom μ hfin w hne
    have h1 := P_atom μ hfin _ _ ha le_rfl
    rw [heq] at h1
    rw [h1]
    have hgt' : w < sInf (atoms μ ∩ Ioi w) := hgt
    have hm := real_pos_of_atom μ hw
    have hT : 0 ≤ μ.real (Ioi w) := measureReal_nonneg
    have hS := Ici_split μ w
    unfold discVirtualValue
    set w' := sInf (atoms μ ∩ Ioi w)
    set k := (w' - w) * μ.real (Ioi w) / μ.real {w}
    have hk : k * μ.real {w} = (w' - w) * μ.real (Ioi w) := div_mul_cancel₀ _ hm.ne'
    have hk0 : 0 ≤ k := div_nonneg (mul_nonneg (by linarith) hT) hm.le
    have : (x - μ.real (Ioi w)) * k ≤ μ.real {w} * k := mul_le_mul_of_nonneg_right (by linarith) hk0
    nlinarith
  · have hT := no_next_atom μ hfin w hne
    rw [hT, phi_top μ w hT]
    simp [P]


noncomputable def G (x : ℝ) : ℝ := ∫ r in (0:ℝ)..x, buyerQuantile μ r

noncomputable def F (α x : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..x, (buyerQuantile μ r + α * discVirtualValue μ (buyerQuantile μ r))

noncomputable def K (α x : ℝ) : ℝ := G μ x + α * x * buyerQuantile μ x

theorem iiQ (hfin : IsFiniteSupportLaw μ) (a b : ℝ) :
    IntervalIntegrable (buyerQuantile μ) volume a b :=
  intervalIntegrable_comp_Q μ hfin (fun v => v) a b

theorem measurable_Q : Measurable (buyerQuantile μ) := Bridge.measurable_buyerQuantile μ

theorem F_eq (hfin : IsFiniteSupportLaw μ) (α x : ℝ) : F μ α x = G μ x + α * P μ x := by
  unfold F G P
  rw [intervalIntegral.integral_add (iiQ μ hfin 0 x)
    ((intervalIntegrable_comp_Q μ hfin _ 0 x).const_mul α), intervalIntegral.integral_const_mul]

theorem K_le_F (hfin : IsFiniteSupportLaw μ) {α : ℝ} (hα : 0 < α) (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
    K μ α x ≤ F μ α x := by
  rw [F_eq μ hfin]
  unfold K
  rcases hx.1.eq_or_lt with h | h
  · subst h; simp [P]
  · have := P_ge μ hfin x ⟨h, hx.2⟩
    nlinarith

theorem continuous_G (hfin : IsFiniteSupportLaw μ) : Continuous (G μ) :=
  intervalIntegral.continuous_primitive (iiQ μ hfin) 0

theorem continuous_F (hfin : IsFiniteSupportLaw μ) (α : ℝ) : Continuous (F μ α) :=
  intervalIntegral.continuous_primitive (fun a b => (iiQ μ hfin a b).add
    ((intervalIntegrable_comp_Q μ hfin _ a b).const_mul α)) 0

theorem measurable_K (hfin : IsFiniteSupportLaw μ) (α : ℝ) : Measurable (K μ α) := by
  unfold K
  exact (continuous_G μ hfin).measurable.add ((measurable_const.mul measurable_id).mul (measurable_Q μ))

theorem G_bound (hfin : IsFiniteSupportLaw μ) (M : ℝ) (hM : ∀ r, |buyerQuantile μ r| ≤ M) (y : ℝ)
    (hy : y ∈ Icc (0:ℝ) 1) : |G μ y| ≤ M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (C := M)
    (f := buyerQuantile μ) (fun x _ => (Real.norm_eq_abs _).trans_le (hM x))
  rw [Real.norm_eq_abs] at this
  unfold G
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  calc _ ≤ M * |y - 0| := this
    _ ≤ M * 1 := by gcongr; rw [sub_zero, abs_of_nonneg hy.1]; exact hy.2
    _ = M := mul_one M

theorem F_bound (hfin : IsFiniteSupportLaw μ) (α : ℝ) :
    ∃ M, ∀ y ∈ Icc (0:ℝ) 1, |F μ α y| ≤ M := by
  obtain ⟨M, hM⟩ := bdd_comp_Q μ hfin (fun v => v + α * discVirtualValue μ v)
  refine ⟨M, fun y hy => ?_⟩
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (C := M)
    (f := fun r => buyerQuantile μ r + α * discVirtualValue μ (buyerQuantile μ r))
    (fun x _ => (Real.norm_eq_abs _).trans_le (hM x))
  rw [Real.norm_eq_abs] at this
  unfold F
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  calc _ ≤ M * |y - 0| := this
    _ ≤ M * 1 := by gcongr; rw [sub_zero, abs_of_nonneg hy.1]; exact hy.2
    _ = M := mul_one M

theorem K_bound (hfin : IsFiniteSupportLaw μ) {α : ℝ} (hα : 0 < α) :
    ∃ M, ∀ y ∈ Icc (0:ℝ) 1, |K μ α y| ≤ M := by
  obtain ⟨M, hM⟩ := bdd_comp_Q μ hfin (fun v => v)
  refine ⟨M + α * M, fun y hy => ?_⟩
  have h1 := G_bound μ hfin M hM y hy
  have h2 : |α * y * buyerQuantile μ y| ≤ α * M := by
    rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg hy.1]
    have := hM y
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
    calc α * y * |buyerQuantile μ y| ≤ α * 1 * M := by gcongr; exact hy.2
      _ = α * M := by ring
  unfold K
  calc _ ≤ |G μ y| + |α * y * buyerQuantile μ y| := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

theorem G_zero : G μ 0 = 0 := by simp [G]
theorem K_zero (α : ℝ) : K μ α 0 = 0 := by simp [K, G]
theorem F_zero (α : ℝ) : F μ α 0 = 0 := by simp [F]

/-- integrability of `z^(a-1) Φ(z^c ℓ)` on `(0,1]` -/
theorem integrableOn_rpow_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (M : ℝ) (hM : ∀ y ∈ Icc (0:ℝ) 1, |Φ y| ≤ M) (ℓ : ℝ) (hℓ : ℓ ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun z : ℝ => z ^ (a - 1) * Φ (z ^ c * ℓ)) (Ioc 0 1) := by
  have h1 : IntegrableOn (fun z : ℝ => z ^ (a - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine h1.mul_bdd (c := M) ?_ ?_
  · exact (hΦ.comp ((Real.continuous_rpow_const hc.le).measurable.mul_const ℓ)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_eq_abs]
    refine hM _ ⟨mul_nonneg (Real.rpow_nonneg hz.1.le _) hℓ.1, ?_⟩
    calc z ^ c * ℓ ≤ 1 * 1 := mul_le_mul (Real.rpow_le_one hz.1.le hz.2 hc.le) hℓ.2 hℓ.1 zero_le_one
      _ = 1 := one_mul 1

/-- Step D: `∫_0^1 a z^(a-1) K(z^c ℓ) dz = G(ℓ)` -/
theorem stepD (hfin : IsFiniteSupportLaw μ) {α a c : ℝ} (hα : 0 < α) (ha : 0 < a) (hc : 0 < c)
    (hac : a + c = 1) (haα : a * α = c) (ℓ : ℝ) (hℓ : ℓ ∈ Icc (0:ℝ) 1) :
    ∫ z in (0:ℝ)..1, a * (z ^ (a - 1) * K μ α (z ^ c * ℓ)) = G μ ℓ := by
  rcases hℓ.1.eq_or_lt with h0 | hℓ0
  · subst h0; simp [K_zero, G_zero]
  set E : Set ℝ := (fun w => μ.real (Ici w)) '' atoms μ
  have hE : E.Finite := (atoms_finite μ hfin).image _
  set s : Set ℝ := (fun e => (e / ℓ) ^ c⁻¹) '' E
  have hs : s.Countable := (hE.image _).countable
  have key := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun z => z ^ a * G μ (z ^ c * ℓ)) (fun z => a * (z ^ (a - 1) * K μ α (z ^ c * ℓ)))
    zero_le_one hs ?_ ?_ ?_
  · rw [key]; simp [Real.zero_rpow ha.ne']
  · exact ((Real.continuous_rpow_const ha.le).mul ((continuous_G μ hfin).comp
      ((Real.continuous_rpow_const hc.le).mul continuous_const))).continuousOn
  · intro z ⟨hz, hzs⟩
    set y := z ^ c * ℓ with hy_def
    have hzc0 : 0 < z ^ c := Real.rpow_pos_of_pos hz.1 c
    have hzc1 : z ^ c < 1 := Real.rpow_lt_one hz.1.le hz.2 hc
    have hy : y ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hzc0 hℓ0, by nlinarith [hℓ.2]⟩
    have hyE : y ∉ E := by
      intro hyE
      apply hzs
      refine ⟨y, hyE, ?_⟩
      simp only [hy_def]
      rw [mul_div_assoc, div_self hℓ0.ne', mul_one, Real.rpow_rpow_inv hz.1.le hc.ne']
    obtain ⟨hw, hlt, hle⟩ := quantile_atom μ hfin y hy
    set w := buyerQuantile μ y
    have hlt2 : y < μ.real (Ici w) := lt_of_le_of_ne hle fun h => hyE ⟨w, hw, h.symm⟩
    have hcont : ContinuousAt (buyerQuantile μ) y := by
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ => w) y).congr ?_
      filter_upwards [Ioo_mem_nhds hlt hlt2] with r hr
      have h0 : 0 ≤ μ.real (Ioi w) := measureReal_nonneg
      have h1 : μ.real (Ici w) ≤ 1 := measureReal_le_one
      exact (quantile_eq_of_mem μ w r ⟨by linarith [hr.1], by linarith [hr.2]⟩ hr.1 hr.2.le).symm
    have hG : HasDerivAt (G μ) (buyerQuantile μ y) y :=
      intervalIntegral.integral_hasDerivAt_right (iiQ μ hfin 0 y)
        (measurable_Q μ).stronglyMeasurable.stronglyMeasurableAtFilter hcont
    have hin : HasDerivAt (fun z => z ^ c * ℓ) (c * z ^ (c - 1) * ℓ) z :=
      (Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')).mul_const ℓ
    have hprod := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hz.1.ne')).mul (hG.comp z hin)
    refine hprod.congr_deriv ?_
    have e1 : z ^ a * z ^ (c - 1) = 1 := by
      rw [← Real.rpow_add hz.1, show a + (c - 1) = 0 by linarith, Real.rpow_zero]
    have e2 : z ^ (a - 1) * z ^ c = 1 := by
      rw [← Real.rpow_add hz.1, show a - 1 + c = 0 by linarith, Real.rpow_zero]
    simp only [Function.comp, K]
    rw [← hy_def]
    linear_combination (c * ℓ * buyerQuantile μ y) * e1 - (a * α * ℓ * buyerQuantile μ y) * e2
      - (ℓ * buyerQuantile μ y) * haα
  · obtain ⟨M, hM⟩ := K_bound μ hfin hα
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_rpow_mul ha hc _ (measurable_K μ hfin α) M hM ℓ hℓ).const_mul a


end SecondBestMatch.L44Aux

namespace SecondBestMatch.L44Aux

/-- Fubini over buyer sections of a set sandwiched between `Ioo 0 L` and `Ioc 0 L` -/
theorem setIntegral_sections (D : Set (ℝ × ℝ)) (hDm : MeasurableSet D) (hDf : volume D ≠ ⊤)
    (g : ℝ → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (L : ℝ → ℝ)
    (hL0 : ∀ σ, 0 ≤ L σ) (hL1 : ∀ σ, Ioo 0 (L σ) ⊆ {ρ | (ρ, σ) ∈ D})
    (hL2 : ∀ σ, {ρ | (ρ, σ) ∈ D} ⊆ Ioc 0 (L σ)) :
    ∫ p in D, g p.1 = ∫ σ, ∫ ρ in (0:ℝ)..L σ, g ρ := by
  have hint : Integrable (D.indicator fun p : ℝ × ℝ => g p.1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hDm]
    exact Measure.integrableOn_of_bounded hDf (hg.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hM p.1))
  rw [← integral_indicator hDm, Measure.volume_eq_prod, integral_prod_symm _ hint]
  congr 1; funext σ
  have hsec : (fun ρ => D.indicator (fun p : ℝ × ℝ => g p.1) (ρ, σ)) =
      ((fun ρ => (ρ, σ)) ⁻¹' D).indicator g := by
    funext ρ; by_cases h : (ρ, σ) ∈ D <;> simp [indicator, h]
  rw [hsec, integral_indicator (measurable_prodMk_right hDm),
    intervalIntegral.integral_of_le (hL0 σ), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (t := {L σ}) (fun ρ hρ => ?_) (measure_singleton _)
    have h1 := hL2 σ hρ.1
    have h2 := hρ.2
    simp only [mem_Ioo, not_and, not_lt] at h2
    exact le_antisymm h1.2 (h2 h1.1)
  · exact measure_mono_null (fun ρ hρ => absurd (hL1 σ hρ.1) hρ.2) measure_empty

variable {D : Set (ℝ × ℝ)}

theorem sec_nonneg (σ : ℝ) : 0 ≤ sectionLengthBuyer D σ :=
  Real.sSup_nonneg fun _ h => h.1.1.le

theorem sec_le_one (σ : ℝ) : sectionLengthBuyer D σ ≤ 1 :=
  Real.sSup_le (fun _ h => h.1.2.le) zero_le_one

theorem sec_out (hD : IsRankDownSet D) (σ : ℝ) (hσ : σ ∉ Ioo (0:ℝ) 1) :
    sectionLengthBuyer D σ = 0 := by
  unfold sectionLengthBuyer
  have : {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} = ∅ :=
    eq_empty_of_forall_notMem fun ρ h => hσ (hD.subset h.2).2
  rw [this, Real.sSup_empty]

theorem sec_upper (hD : IsRankDownSet D) (σ : ℝ) :
    {ρ | (ρ, σ) ∈ D} ⊆ Ioc 0 (sectionLengthBuyer D σ) := by
  intro ρ h
  have hρ := (hD.subset h).1
  exact ⟨hρ.1, le_csSup ⟨1, fun _ h => h.1.2.le⟩ ⟨hρ, h⟩⟩

theorem sec_lower (hD : IsRankDownSet D) (σ : ℝ) :
    Ioo 0 (sectionLengthBuyer D σ) ⊆ {ρ | (ρ, σ) ∈ D} := by
  intro ρ hρ
  have hne : {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : sectionLengthBuyer D σ = 0 := by unfold sectionLengthBuyer; rw [h, Real.sSup_empty]
    linarith [hρ.1, hρ.2]
  obtain ⟨ρ', ⟨_, hρ'D⟩, hlt⟩ := exists_lt_of_lt_csSup hne hρ.2
  exact hD.down ρ' σ ρ σ hρ'D hρ.1 hlt.le (hD.subset hρ'D).2.1 le_rfl

theorem sec_measurable (hD : IsRankDownSet D) : Measurable (sectionLengthBuyer D) := by
  have h : sectionLengthBuyer D = fun σ => (volume ((fun ρ => (ρ, σ)) ⁻¹' D)).toReal := by
    funext σ
    have hae : ((fun ρ => (ρ, σ)) ⁻¹' D : Set ℝ) =ᵐ[volume] Ioo 0 (sectionLengthBuyer D σ) := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · refine measure_mono_null (t := {sectionLengthBuyer D σ}) (fun ρ hρ => ?_)
          (measure_singleton _)
        have h1 := sec_upper hD σ hρ.1
        have h2 := hρ.2
        simp only [mem_Ioo, not_and, not_lt] at h2
        exact le_antisymm h1.2 (h2 h1.1)
      · exact measure_mono_null (fun ρ hρ => absurd (sec_lower hD σ hρ.1) hρ.2) measure_empty
    rw [measure_congr hae, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (sec_nonneg σ)]
  rw [h]
  exact (measurable_measure_prodMk_right hD.measurable).ennreal_toReal

/-- the contracted region, its membership test -/
theorem mem_contract {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (x y : ℝ) :
    (x, y) ∈ (fun p : ℝ × ℝ => (θ * p.1, η * p.2)) '' D ↔ (x / θ, y / η) ∈ D := by
  constructor
  · rintro ⟨⟨p1, p2⟩, hp, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rwa [mul_div_cancel_left₀ _ hθ.ne', mul_div_cancel_left₀ _ hη.ne']
  · intro h
    refine ⟨(x / θ, y / η), h, ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨mul_div_cancel₀ _ hθ.ne', mul_div_cancel₀ _ hη.ne'⟩

theorem contract_integral (hD : IsRankDownSet D) {θ η : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (g : ℝ → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) :
    ∫ p in (fun p : ℝ × ℝ => (θ * p.1, η * p.2)) '' D, g p.1 =
      η * ∫ σ, ∫ ρ in (0:ℝ)..θ * sectionLengthBuyer D σ, g ρ := by
  set D' := (fun p : ℝ × ℝ => (θ * p.1, η * p.2)) '' D
  have hpre : D' = (fun p : ℝ × ℝ => (p.1 / θ, p.2 / η)) ⁻¹' D := by
    ext ⟨x, y⟩; exact mem_contract hθ hη x y
  have hD'm : MeasurableSet D' := by
    rw [hpre]
    exact hD.measurable.preimage ((measurable_fst.div_const θ).prodMk (measurable_snd.div_const η))
  have hD'f : volume D' ≠ ⊤ := by
    refine ne_top_of_le_ne_top ((isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).measure_lt_top (μ := volume)).ne (measure_mono ?_)
    rintro ⟨x, y⟩ h
    rw [hpre] at h
    have h' := hD.subset h
    simp only [mem_prod, mem_Ioo] at h'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h'
    rw [lt_div_iff₀ hθ, zero_mul] at h1
    rw [div_lt_iff₀ hθ, one_mul] at h2
    rw [lt_div_iff₀ hη, zero_mul] at h3
    rw [div_lt_iff₀ hη, one_mul] at h4
    exact ⟨⟨h1.le, by linarith⟩, h3.le, by linarith⟩
  rw [setIntegral_sections D' hD'm hD'f g hg M hM (fun σ => θ * sectionLengthBuyer D (σ / η))
    (fun σ => mul_nonneg hθ.le (sec_nonneg _)) ?_ ?_]
  · rw [Measure.integral_comp_div (fun σ => ∫ ρ in (0:ℝ)..θ * sectionLengthBuyer D σ, g ρ) η,
      abs_of_pos hη, smul_eq_mul]
  · intro σ ρ hρ
    show (ρ, σ) ∈ D'
    rw [mem_contract hθ hη]
    refine sec_lower hD (σ / η) ⟨div_pos hρ.1 hθ, ?_⟩
    rw [div_lt_iff₀ hθ, mul_comm]; exact hρ.2
  · intro σ ρ hρ
    have hρ' : (ρ, σ) ∈ D' := hρ
    rw [mem_contract hθ hη] at hρ'
    obtain ⟨h1, h2⟩ := sec_upper hD (σ / η) hρ'
    refine ⟨(div_pos_iff_of_pos_right hθ).1 h1, ?_⟩
    rw [div_le_iff₀ hθ, mul_comm] at h2; exact h2

/-- product integrability of `z^(a-1) Φ(z^c L σ)` on `(0,1) × ℝ` -/
theorem prodInt {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (Φ : ℝ → ℝ) (hΦ : Measurable Φ) (hΦ0 : Φ 0 = 0)
    (M : ℝ) (hM : ∀ y ∈ Icc (0:ℝ) 1, |Φ y| ≤ M) (L : ℝ → ℝ) (hLm : Measurable L)
    (hL : ∀ σ, L σ ∈ Icc (0:ℝ) 1) (hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → L σ = 0) :
    Integrable (Function.uncurry fun z σ => z ^ (a - 1) * Φ (z ^ c * L σ))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  have hf : Integrable (fun z : ℝ => z ^ (a - 1)) (volume.restrict (Ioo (0:ℝ) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  have hg : Integrable ((Ioo (0:ℝ) 1).indicator fun _ => M) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  refine (hf.mul_prod hg).mono' ?_ ?_
  · exact (Measurable.mul (measurable_fst.pow_const _)
      (hΦ.comp ((measurable_fst.pow_const _).mul (hLm.comp measurable_snd)))).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    obtain ⟨z, σ⟩ := p
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
    have hz : z ∈ Ioo (0:ℝ) 1 := hp
    have hza : 0 ≤ z ^ (a - 1) := Real.rpow_nonneg hz.1.le _
    rw [abs_mul, abs_of_nonneg hza]
    by_cases hσ : σ ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hσ]
      refine mul_le_mul_of_nonneg_left (hM _ ⟨mul_nonneg (Real.rpow_nonneg hz.1.le _) (hL σ).1, ?_⟩) hza
      calc z ^ c * L σ ≤ 1 * 1 :=
            mul_le_mul (Real.rpow_le_one hz.1.le hz.2.le hc.le) (hL σ).2 (hL σ).1 zero_le_one
        _ = 1 := one_mul 1
    · rw [indicator_of_notMem hσ, hL0 σ hσ, mul_zero, hΦ0, abs_zero]

end SecondBestMatch.L44Aux

open SecondBestMatch SecondBestMatch.L44Aux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsSupportedOnUnit μ)
    (hfin : IsFiniteSupportLaw μ) (D : Set (ℝ × ℝ)) (hD : IsRankDownSet D) (α : ℝ) (hα : 0 < α) :
    gCoeff α * ∫ p in D, buyerQuantile μ p.1 ≤
      betaExpect (1 / (1 + α)) (1 / (1 + α)) fun z =>
        ∫ p in contractRegion α z D,
          (buyerQuantile μ p.1 + α * discVirtualValue μ (buyerQuantile μ p.1)) := by
  unfold betaExpect gCoeff
  set a : ℝ := 1 / (1 + α) with ha_def
  set c : ℝ := α / (1 + α) with hc_def
  have h1α : 0 < 1 + α := by linarith
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  have hac : a + c = 1 := by rw [ha_def, hc_def, ← add_div, div_self h1α.ne']
  have haα : a * α = c := by rw [ha_def, hc_def, one_div, inv_mul_eq_div]
  have ha1 : a * (1 + α) = 1 := by rw [ha_def, one_div, inv_mul_cancel₀ h1α.ne']
  set B := betaFn a a with hB_def
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one fun u hu =>
    mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.rpow_nonneg (by linarith [hu.2]) _)
  set ℓ := sectionLengthBuyer D with hℓ_def
  have hfm : Measurable fun r => buyerQuantile μ r + α * discVirtualValue μ (buyerQuantile μ r) :=
    measurable_comp_Q μ hfin (fun v => v + α * discVirtualValue μ v)
  obtain ⟨Mf, hMf⟩ := bdd_comp_Q μ hfin (fun v => v + α * discVirtualValue μ v)
  obtain ⟨MQ, hMQ⟩ := bdd_comp_Q μ hfin (fun v => v)
  obtain ⟨MK, hMK⟩ := K_bound μ hfin hα
  obtain ⟨MF, hMF⟩ := F_bound μ hfin α
  have hLm : Measurable ℓ := sec_measurable hD
  have hL : ∀ σ, ℓ σ ∈ Icc (0:ℝ) 1 := fun σ => ⟨sec_nonneg σ, sec_le_one σ⟩
  have hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → ℓ σ = 0 := sec_out hD
  have hDf : volume D ≠ ⊤ := ne_top_of_le_ne_top ((isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).measure_lt_top (μ := volume)).ne
    (measure_mono fun p hp => prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hD.subset hp))
  have hLHS : ∫ p in D, buyerQuantile μ p.1 = ∫ σ, G μ (ℓ σ) :=
    setIntegral_sections D hD.measurable hDf _ (measurable_Q μ) MQ hMQ ℓ (fun σ => sec_nonneg σ)
      (sec_lower hD) (sec_upper hD)
  have hH : ∀ z ∈ Ioo (0:ℝ) 1, (∫ p in contractRegion α z D,
      (buyerQuantile μ p.1 + α * discVirtualValue μ (buyerQuantile μ p.1))) =
        (1 - z) ^ c * ∫ σ, F μ α (z ^ c * ℓ σ) := by
    intro z hz
    have hθ : 0 < z ^ c := Real.rpow_pos_of_pos hz.1 c
    have hθ1 : z ^ c ≤ 1 := Real.rpow_le_one hz.1.le hz.2.le hc.le
    have hη : 0 < (1 - z) ^ c := Real.rpow_pos_of_pos (by linarith [hz.2]) c
    have hη1 : (1 - z) ^ c ≤ 1 := Real.rpow_le_one (by linarith [hz.2]) (by linarith [hz.1]) hc.le
    exact contract_integral hD hθ hθ1 hη hη1 _ hfm Mf hMf
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo
      (g := fun z => (z ^ (a - 1) * ∫ σ, F μ α (z ^ c * ℓ σ)) / B) ?_]
  · rw [integral_div, hLHS, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hB
    have IK := prodInt ha hc (K μ α) (measurable_K μ hfin α) (K_zero μ α) MK hMK ℓ hLm hL hL0
    have IF := prodInt ha hc (F μ α) (continuous_F μ hfin α).measurable (F_zero μ α) MF hMF ℓ hLm
      hL hL0
    calc (1 + α) * ∫ σ, G μ (ℓ σ)
        = ∫ σ, ∫ z in Ioo (0:ℝ) 1, z ^ (a - 1) * K μ α (z ^ c * ℓ σ) := by
          rw [← integral_const_mul]; congr 1; funext σ
          have := stepD μ hfin hα ha hc hac haα (ℓ σ) (hL σ)
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo] at this
          linear_combination (-(1 + α)) * this +
            (∫ z in Ioo (0:ℝ) 1, z ^ (a - 1) * K μ α (z ^ c * ℓ σ)) * ha1
      _ = ∫ z in Ioo (0:ℝ) 1, ∫ σ, z ^ (a - 1) * K μ α (z ^ c * ℓ σ) :=
          (integral_integral_swap IK).symm
      _ ≤ ∫ z in Ioo (0:ℝ) 1, ∫ σ, z ^ (a - 1) * F μ α (z ^ c * ℓ σ) := by
          refine integral_mono_ae ?_ ?_ ?_
          · exact IK.integral_prod_left
          · exact IF.integral_prod_left
          filter_upwards [IK.prod_right_ae, IF.prod_right_ae, ae_restrict_mem measurableSet_Ioo]
            with z h1 h2 hz
          refine integral_mono ?_ ?_ fun σ => ?_
          · exact h1
          · exact h2
          have hzc1 : z ^ c < 1 := Real.rpow_lt_one hz.1.le hz.2 hc
          have hz0 : 0 ≤ z ^ c := Real.rpow_nonneg hz.1.le _
          exact mul_le_mul_of_nonneg_left (K_le_F μ hfin hα _ ⟨mul_nonneg hz0 (hL σ).1,
            lt_of_le_of_lt (mul_le_of_le_one_right hz0 (hL σ).2) hzc1⟩) (Real.rpow_nonneg hz.1.le _)
      _ = ∫ z in Ioo (0:ℝ) 1, z ^ (a - 1) * ∫ σ, F μ α (z ^ c * ℓ σ) := by
          congr 1; funext z; rw [integral_const_mul]
  · intro z hz
    have e : (1 - z) ^ c * (1 - z) ^ (a - 1) = 1 := by
      rw [← Real.rpow_add (by linarith [hz.2]), show c + (a - 1) = 0 by linarith, Real.rpow_zero]
    simp only
    rw [hH z hz]
    simp only [div_eq_mul_inv]
    linear_combination (z ^ (a - 1) * (∫ σ, F μ α (z ^ c * ℓ σ)) * B⁻¹) * e
