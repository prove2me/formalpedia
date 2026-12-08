-- Prove2me | solution 1 for BOLDSelect.Balance.bold_poisson_inconsistent_with_positive_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:34:35.005639+00:00
-- url     : https://prove2.me/submissions/a7bf9ea6-300d-4d8f-9ef1-610e03674380

import Theorems.hex_4a.hex_dc.Thm_BOLDSelect_Balance_bold_poisson_never_resamples_zero_mean

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ =
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
include hFam

lemma pf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((u * Real.log (u / θ) - u + θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x u θ hθ, if_pos hu]

lemma pp_rateE_ne_top (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) : rateE Fam x u θ ≠ ⊤ := by
  unfold rateE
  rw [pf_rateI_pos Fam hFam x u θ hu hθ]
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _)]
  exact ENNReal.ofReal_ne_top

end family

lemma pp_root_pos {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (b y : Fin M) (hb : 0 < θ b) (hy : 0 < θ y) : 0 < root Fam N θ b y := by
  classical
  unfold root
  split_ifs with h
  · have hm : h.choose ∈ uIcc (θ b) (θ y) := h.choose_spec.1
    generalize h.choose = r at hm ⊢
    rcases le_total (θ b) (θ y) with hl | hl
    · rw [uIcc_of_le hl] at hm; linarith [hm.1]
    · rw [uIcc_of_ge hl] at hm; linarith [hm.1]
  · exact hb

lemma pp_sampleCount_succ {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma pp_mean_pos {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (y : Fin M)
    (hθ0 : 0 < θ0 y) (hw : ∀ k, 0 ≤ w y k) (hw0 : 0 < w y 0) (n : ℕ) :
    0 < sampleMean θ0 w xs n y := by
  unfold sampleMean
  split_ifs with h
  · exact hθ0
  · have hN : 0 < sampleCount xs n y := Nat.pos_of_ne_zero h
    have hs : w y 0 ≤ ∑ k ∈ Finset.range (sampleCount xs n y), w y k :=
      Finset.single_le_sum (f := fun k => w y k) (fun k _ => hw k) (Finset.mem_range.2 hN)
    exact div_pos (by linarith) (by exact_mod_cast hN)

lemma pp_mean_one {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (z : Fin M)
    (n : ℕ) (h : sampleCount xs n z = 1) : sampleMean θ0 w xs n z = w z 0 := by
  unfold sampleMean; rw [h]; simp

/-- Pathwise freeze for Poisson BOLD: if all observations are nonnegative, every initial mean
is positive, the first observation of `z` is `0` and the first observation of every other
alternative is positive, then `z` is sampled at most once. -/
lemma pp_freeze {M : ℕ} (hM : 2 < M) (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (w : Fin M → ℕ → ℝ) (hw : ∀ x k, 0 ≤ w x k)
    (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs) (z : Fin M) (hz : w z 0 = 0)
    (hy : ∀ y, y ≠ z → 0 < w y 0) : ∀ n, sampleCount xs n z ≤ 1 := by
  classical
  have hpos : ∀ n y, y ≠ z → 0 < sampleMean θ0 w xs n y := fun n y hyz =>
    pp_mean_pos θ0 w xs y (hθ0 y) (hw y) (hy y hyz) n
  -- a third alternative besides any two
  have hthird : ∀ b : Fin M, ∃ y, y ≠ b ∧ y ≠ z := by
    intro b
    have hc : 0 < ((Finset.univ.erase b).erase z).card := by
      have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase b) (a := z)
      have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin M))) (a := b)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
    exact ⟨y, hy.2, hy.1⟩
  intro n
  induction n with
  | zero => simp [sampleCount]
  | succ n ih =>
    rw [pp_sampleCount_succ]
    rcases Nat.lt_or_ge (sampleCount xs n z) 1 with h0 | h1
    · split_ifs <;> omega
    have hN1 : sampleCount xs n z = 1 := le_antisymm ih h1
    have hθz : sampleMean θ0 w xs n z = 0 := by rw [pp_mean_one θ0 w xs z n hN1, hz]
    have hne : xs n ≠ z := by
      have hc := hxs n
      -- `z` is not a current best
      obtain ⟨y0, hy0, -⟩ := hthird z
      have hzarg : z ∉ argmaxSet (sampleMean θ0 w xs n) := by
        intro hm
        simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have := hm y0
        rw [hθz] at this
        linarith [hpos n y0 hy0]
      by_cases hcard : (argmaxSet (sampleMean θ0 w xs n)).card = 1
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
        have hbz : z ≠ b := by
          intro h; apply hzarg; rw [hb, h]; exact Finset.mem_singleton_self _
        obtain ⟨y, hyb, hyz⟩ := hthird b
        have hθb := hpos n b (Ne.symm hbz)
        have hθy := hpos n y hyz
        have hfin : gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y ≠ ⊤ := by
          have hr := pp_root_pos Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y hθb hθy
          unfold gammaRate
          exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (pp_rateE_ne_top Fam hFam b _ _ hr hθb), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (pp_rateE_ne_top Fam hFam y _ _ hr hθy)⟩
        exact bold_poisson_never_resamples_zero_mean Fam hFam (sampleCount xs n)
          (sampleMean θ0 w xs n) b z y hb hθb hbz hθz (by omega) hyb hfin (xs n) hc
      · intro hxz
        exact hzarg (hxz ▸ (hc.1 hcard).1)
    rw [if_neg hne]; omega

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) (z : Fin M) :
    0 < P {ω | ∀ n, sampleCount (fun m => X m ω) n z ≤ 1} ∧
      0 < P {ω | ¬ Tendsto (fun n => sampleCount (fun m => X m ω) n z) atTop atTop} := by
  classical
  suffices h : 0 < P {ω | ∀ n, sampleCount (fun m => X m ω) n z ≤ 1} by
    refine ⟨h, lt_of_lt_of_le h (measure_mono ?_)⟩
    intro ω hω ht
    obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually_gt_atTop 1)
    exact absurd (hω n) (not_le.2 (hn n le_rfl))
  -- laws of the observations
  have hlaw : ∀ x k (S : Set ℝ), MeasurableSet S →
      P ((W x k) ⁻¹' S) = (poissonMeasure (μ x).toNNReal) ((Nat.cast : ℕ → ℝ) ⁻¹' S) := by
    intro x k S hS
    rw [← Measure.map_apply (hW.meas x k) hS, hW.law x k, hFam, if_pos (hμpos x),
      Measure.map_apply measurable_from_nat hS]
  -- observations are a.s. nonnegative
  have hnn : ∀ᵐ ω ∂P, ∀ x k, 0 ≤ W x k ω := by
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro k
    rw [ae_iff]
    have hset : {ω | ¬ 0 ≤ W x k ω} = (W x k) ⁻¹' Iio 0 := by
      ext ω; simp
    rw [hset, hlaw x k _ measurableSet_Iio]
    have : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 0 = ∅ := by
      ext n; simp
    rw [this, measure_empty]
  -- the event on the first observations
  set S : Fin M → Set ℝ := fun x => if x = z then {0} else Ioi 0 with hSdef
  have hSm : ∀ x, MeasurableSet (S x) := by
    intro x; simp only [hSdef]; split_ifs
    · exact measurableSet_singleton 0
    · exact measurableSet_Ioi
  have hind : iIndepFun (fun x : Fin M => W x 0) P :=
    hW.indep.precomp (g := fun x : Fin M => (x, 0)) (fun a b h => (Prod.mk.inj h).1)
  have hprod : P (⋂ x, (W x 0) ⁻¹' S x) = ∏ x, P ((W x 0) ⁻¹' S x) :=
    hind.meas_iInter (fun x => ⟨S x, hSm x, rfl⟩)
  have hfac : ∀ x, P ((W x 0) ⁻¹' S x) ≠ 0 := by
    intro x
    rw [hlaw x 0 _ (hSm x)]
    have hr : 0 < (μ x).toNNReal := Real.toNNReal_pos.2 (hμpos x)
    simp only [hSdef]
    split_ifs
    · have : (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} := by ext n; simp
      rw [this, poissonMeasure_singleton]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    · have hsub : ({1} : Set ℕ) ⊆ (Nat.cast : ℕ → ℝ) ⁻¹' Ioi 0 := by
        intro n hn; rw [Set.mem_singleton_iff] at hn; subst hn; simp
      refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
      rw [poissonMeasure_singleton]
      exact ENNReal.ofReal_pos.2 (by positivity)
  have hEpos : 0 < P (⋂ x, (W x 0) ⁻¹' S x) := by
    rw [hprod]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun x _ => hfac x)
  refine lt_of_lt_of_le hEpos (measure_mono_ae ?_)
  filter_upwards [hnn] with ω hω hmem
  have hmem' : ∀ x, W x 0 ω ∈ S x := by
    intro x; exact Set.mem_iInter.1 hmem x
  have hz : W z 0 ω = 0 := by
    have := hmem' z; simpa [hSdef] using this
  have hy : ∀ y, y ≠ z → 0 < W y 0 ω := by
    intro y hyz; have := hmem' y; simpa [hSdef, hyz] using this
  exact pp_freeze hM Fam hFam θ0 hθ0 (fun x k => W x k ω) hω (fun n => X n ω) (hX ω) z hz hy
