-- Prove2me | solution 1 for PrivPrivSPA.no_crossing_forces_truth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:47:40.676273+00:00
-- url     : https://prove2.me/submissions/f912d5fd-a336-41a8-b25b-4a4c1ca5b3cc

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}
private lemma uniform_prob {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (uniformIoo a b) := by
  constructor
  simp [uniformIoo,Real.volume_Ioo,ENNReal.inv_mul_cancel,ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)]

theorem solution {N : ℕ} (a b : ℝ) (hab : a < b) (i : Fin N) (τ : Kernel ℝ ℝ) [IsMarkovKernel τ]
    (H : ∀ᵐ s ∂Measure.pi (fun _ : Fin N => uniformIoo a b), ∀ᵐ x ∂τ (s i),
      ¬ ((∀ j ≠ i, x < s j ∧ s j < s i) ∨ (∀ j ≠ i, s i < s j ∧ s j < x))) :
    ∀ᵐ t ∂uniformIoo a b, τ t = Measure.dirac t := by
  classical
  let ν := uniformIoo a b
  let : IsProbabilityMeasure ν := uniform_prob hab
  let μ := Measure.pi (fun _ : Fin N => ν)
  have box (T : Set ℝ) (hT : MeasurableSet T) (c d : ℝ) (hac : a < c) (hcd : c < d) (hdb : d < b)
      (h : ∀ᵐ s ∂μ, s i ∈ T → ¬ ∀ j ≠ i, s j ∈ Set.Ioo c d) : ν T = 0 := by
    let B (j : Fin N) := if j=i then T else Set.Ioo c d
    have hz : μ (Set.univ.pi B) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [h] with s hs hB
      apply hs (by simpa [B] using hB i (Set.mem_univ i))
      intro j hj
      simpa [B,hj] using hB j (Set.mem_univ j)
    have hpos : ν (Set.Ioo c d) ≠ 0 := by
      have hsub : Set.Ioo c d ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hac.le hdb.le
      simp [ν,uniformIoo,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub,Real.volume_Ioo,ENNReal.ofReal_eq_zero,not_le.mpr (sub_pos.mpr hcd)]
    change Measure.pi _ _ = 0 at hz
    rw [Measure.pi_pi,Finset.prod_eq_zero_iff] at hz
    obtain ⟨j,_,hj⟩ := hz
    by_cases he : j=i
    · simpa [B,he] using hj
    · exact (hpos (by simpa [B,he] using hj)).elim
  have both (c d : ℚ) (hac : a < (c:ℝ)) (hcd : (c:ℝ) < (d:ℝ)) (hdb : (d:ℝ) < b) :
      ∀ᵐ t ∂ν, ((d:ℝ) < t → τ t (Set.Iio (c:ℝ)) = 0) ∧ (t < (c:ℝ) → τ t (Set.Ioi (d:ℝ)) = 0) := by
    have h1 : ν {t | (d:ℝ) < t ∧ τ t (Set.Iio (c:ℝ)) ≠ 0} = 0 := by
      apply box _ (measurableSet_Ioi.inter (measurableSet_eq_fun (Kernel.measurable_coe _ measurableSet_Iio) measurable_const).compl) c d hac hcd hdb
      filter_upwards [H] with s hs ht hall
      apply ht.2
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hs] with x hx hxc
      exact hx (Or.inl fun j hj => ⟨lt_trans hxc (hall j hj).1,(hall j hj).2.trans ht.1⟩)
    have h2 : ν {t | t < (c:ℝ) ∧ τ t (Set.Ioi (d:ℝ)) ≠ 0} = 0 := by
      apply box _ (measurableSet_Iio.inter (measurableSet_eq_fun (Kernel.measurable_coe _ measurableSet_Ioi) measurable_const).compl) c d hac hcd hdb
      filter_upwards [H] with s hs ht hall
      apply ht.2
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hs] with x hx hdx
      exact hx (Or.inr fun j hj => ⟨lt_trans ht.1 (hall j hj).1,(hall j hj).2.trans hdx⟩)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1,measure_eq_zero_iff_ae_notMem.mp h2] with t h1 h2
    exact ⟨fun ht => by_contra fun hn => h1 ⟨ht,hn⟩,fun ht => by_contra fun hn => h2 ⟨ht,hn⟩⟩
  have allCD (c d : ℚ) : ∀ᵐ t ∂ν, a < (c:ℝ) → (c:ℝ) < (d:ℝ) → (d:ℝ) < b →
      ((d:ℝ) < t → τ t (Set.Iio (c:ℝ)) = 0) ∧ (t < (c:ℝ) → τ t (Set.Ioi (d:ℝ)) = 0) := by
    by_cases h : a < (c:ℝ) ∧ (c:ℝ) < (d:ℝ) ∧ (d:ℝ) < b
    · exact (both c d h.1 h.2.1 h.2.2).mono fun _ ht _ _ _ => ht
    · filter_upwards with t ha hc hd using (h ⟨ha,hc,hd⟩).elim
  have hbds : ∀ᵐ t ∂ν, t ∈ Set.Ioo a b := Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  filter_upwards [ae_all_iff.mpr (fun c => ae_all_iff.mpr (allCD c)),hbds] with t ht htb
  have hX (c d : ℚ) : ∀ᵐ x ∂τ t, (a < (c:ℝ) ∧ (c:ℝ) < (d:ℝ) ∧ (d:ℝ) < t → ¬ x < (c:ℝ)) ∧
      (t < (c:ℝ) ∧ (c:ℝ) < (d:ℝ) ∧ (d:ℝ) < b → ¬ (d:ℝ) < x) := by
    apply Filter.Eventually.and
    · by_cases h : a < (c:ℝ) ∧ (c:ℝ) < (d:ℝ) ∧ (d:ℝ) < t
      · exact (measure_eq_zero_iff_ae_notMem.mp ((ht c d h.1 h.2.1 (h.2.2.trans htb.2)).1 h.2.2)).mono fun _ hx _ => hx
      · filter_upwards with x hx using (h hx).elim
    · by_cases h : t < (c:ℝ) ∧ (c:ℝ) < (d:ℝ) ∧ (d:ℝ) < b
      · exact (measure_eq_zero_iff_ae_notMem.mp ((ht c d (htb.1.trans h.1) h.2.1 h.2.2).2 h.1)).mono fun _ hx _ => hx
      · filter_upwards with x hx using (h hx).elim
  have hEq : ∀ᵐ x ∂τ t, x = t := by
    filter_upwards [ae_all_iff.mpr (fun c => ae_all_iff.mpr (hX c))] with x hx
    rcases lt_trichotomy x t with h|h|h
    · obtain ⟨c,hc,hct⟩ := exists_rat_btwn (max_lt htb.1 h)
      obtain ⟨d,hcd,hdt⟩ := exists_rat_btwn hct
      exact ((hx c d).1 ⟨(le_max_left _ _).trans_lt hc,hcd,hdt⟩ ((le_max_right _ _).trans_lt hc)).elim
    · exact h
    · obtain ⟨d,htd,hd⟩ := exists_rat_btwn (lt_min htb.2 h)
      obtain ⟨c,htc,hcd⟩ := exists_rat_btwn htd
      exact ((hx c d).2 ⟨htc,hcd,hd.trans_le (min_le_left _ _)⟩ (hd.trans_le (min_le_right _ _))).elim
  calc
    τ t = (τ t).map id := Measure.map_id.symm
    _ = (τ t).map (fun _ => t) := Measure.map_congr hEq
    _ = _ := by simp
