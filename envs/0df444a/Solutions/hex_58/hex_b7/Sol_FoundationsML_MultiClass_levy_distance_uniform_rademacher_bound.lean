-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_distance_uniform_rademacher_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:22:46.174472+00:00
-- url     : https://prove2.me/submissions/67a4af4b-ea96-4e40-9b6a-e09011a21df1

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Theorems.hex_90.hex_3a.Thm_FoundationsML_MultiClass_rademacher_bound_measurable_suprema
import Theorems.hex_8e.hex_9a.Thm_FoundationsML_MultiClass_ledoux_talagrand_contraction_abs_bounded_index
import Theorems.hex_81.hex_09.Thm_FoundationsML_MultiClass_rademacher_average_abs_le_root_mean_square
import Theorems.hex_a7.hex_73.Thm_FoundationsML_MultiClass_levy_distance_shifted_comparison_bound
open MeasureTheory ProbabilityTheory Finset

namespace KPT10Aux

noncomputable def kc (u : ℝ) : ℝ := max 0 (min 1 u)

lemma kc_lip (u v : ℝ) : |kc u - kc v| ≤ |u - v| := by
  unfold kc
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

lemma kc_nonneg (u : ℝ) : 0 ≤ kc u := le_max_left _ _
lemma kc_le_one (u : ℝ) : kc u ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma kc_of_one_le {u : ℝ} (h : 1 ≤ u) : kc u = 1 := by
  simp [kc, min_eq_left h]
lemma kc_of_nonpos {u : ℝ} (h : u ≤ 0) : kc u = 0 := by
  unfold kc; exact max_eq_left ((min_le_right _ _).trans h)
lemma kc_half : kc (1 / 2) = 1 / 2 := by
  unfold kc; norm_num
lemma kc_continuous : Continuous kc := continuous_const.max (continuous_const.min continuous_id)

lemma abs_sum_sign_le {n : ℕ} (σ : Fin n → Bool) (w : Fin n → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) :
    |∑ i, (if σ i then (1 : ℝ) else -1) * w i| ≤ n * C := by
  calc |∑ i, (if σ i then (1 : ℝ) else -1) * w i| ≤ ∑ _i : Fin n, C :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
          rw [abs_mul]; split_ifs <;> simp [hw i])
    _ = n * C := by simp

lemma sum_sign_zero (n : ℕ) :
    ∑ σ : Fin n → Bool, ∑ i, (if σ i then (1 : ℝ) else -1) = 0 := by
  have e := Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin n => Equiv.boolNot)
    (fun σ : Fin n → Bool => ∑ i, (if (!σ i) then (1 : ℝ) else -1))
    (fun σ : Fin n → Bool => ∑ i, (if σ i then (1 : ℝ) else -1)) (fun σ => rfl)
  have hneg : ∀ σ : Fin n → Bool, ∑ i, (if (!σ i) then (1 : ℝ) else -1) =
      -∑ i, (if σ i then (1 : ℝ) else -1) := by
    intro σ; rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    cases σ i <;> simp
  simp only [hneg, sum_neg_distrib] at e
  linarith

lemma toReal_le_integral {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (s : Set S) (hs : MeasurableSet s) (f : S → ℝ) (hf : Integrable f P)
    (h : ∀ x, s.indicator 1 x ≤ f x) : (P s).toReal ≤ ∫ x, f x ∂P := by
  rw [← measureReal_def, ← integral_indicator_one hs]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hs) hf h

lemma integral_le_toReal {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (s : Set S) (hs : MeasurableSet s) (f : S → ℝ) (hf : Integrable f P)
    (h : ∀ x, f x ≤ s.indicator 1 x) : ∫ x, f x ∂P ≤ (P s).toReal := by
  rw [← measureReal_def, ← integral_indicator_one hs]
  exact integral_mono hf ((integrable_const (1 : ℝ)).indicator hs) h

lemma card_filter_real {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) = ∑ i, if p i then (1 : ℝ) else 0 := by
  rw [card_filter]; push_cast; rfl

end KPT10Aux

namespace KPT10Aux

lemma sSup_image_range {S ι : Type} (h : (S → ℝ) → ℝ) (g : ι → S → ℝ) :
    sSup (h '' Set.range g) = ⨆ j, h (g j) := by
  rw [← Set.range_comp]; rfl

lemma abs_iSup_le {ι : Type} [Nonempty ι] (v : ι → ℝ) (C : ℝ) (hv : ∀ j, |v j| ≤ C) :
    |⨆ j, v j| ≤ C := by
  have hb : BddAbove (Set.range v) := ⟨C, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hv j)⟩
  rw [abs_le]; constructor
  · have j := Classical.arbitrary ι
    exact (neg_le.1 ((neg_le_abs (v j)).trans (hv j))).trans (le_ciSup hb j) |>.trans' le_rfl
  · exact ciSup_le fun j => (le_abs_self _).trans (hv j)

theorem main_fixed {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t)
    (Rn : ℝ) (hRn : Rn = ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)) :
    ∃ Gd : Set (Fin n → S),
      (Measure.pi fun _ : Fin n => P) Gdᶜ ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2)) ∧
      ∀ X ∈ Gd, ∀ j, ∀ y : ℝ,
        (1 / (n : ℝ)) * ((univ.filter fun i => F j (X i) ≤ y).card : ℝ) ≤
          (P {x | F j x ≤ y + 2 * Real.sqrt (Rn + M / Real.sqrt n)}).toReal +
            (4 / (2 * Real.sqrt (Rn + M / Real.sqrt n)) * (Rn + M / Real.sqrt n) +
              t / Real.sqrt n) ∧
        (P {x | F j x ≤ y}).toReal ≤
          (1 / (n : ℝ)) * ((univ.filter fun i =>
              F j (X i) ≤ y + 2 * Real.sqrt (Rn + M / Real.sqrt n)).card : ℝ) +
            (4 / (2 * Real.sqrt (Rn + M / Real.sqrt n)) * (Rn + M / Real.sqrt n) +
              t / Real.sqrt n) := by
  classical
  set μ : Measure (Fin n → S) := Measure.pi fun _ : Fin n => P with hμ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  -- the absolute Rademacher average of F
  let Aabs : (Fin n → S) → ℝ := fun X => (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
  have hsgnB : ∀ (σ : Fin n → Bool) (v : Fin n → ℝ) (C : ℝ), (∀ i, |v i| ≤ C) →
      |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * v i| ≤ C := by
    intro σ v C hv
    rw [abs_mul, abs_of_pos (one_div_pos.2 hn')]
    calc 1 / (n : ℝ) * |∑ i, (if σ i then (1 : ℝ) else -1) * v i|
        ≤ 1 / (n : ℝ) * (n * C) := mul_le_mul_of_nonneg_left (abs_sum_sign_le σ v C hv)
          (by positivity)
      _ = C := by field_simp
  have hAabs_m : Measurable Aabs := by
    refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)
    refine Measurable.iSup fun j => ?_
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).abs
    exact measurable_const.mul ((hFm j).comp (measurable_pi_apply i))
  have hAabs_nonneg : ∀ X, 0 ≤ Aabs X := fun X =>
    mul_nonneg (by positivity) (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  have hAabs_le : ∀ X, |Aabs X| ≤ M := by
    intro X
    rw [abs_of_nonneg (hAabs_nonneg X)]
    calc Aabs X ≤ (2 ^ n : ℝ)⁻¹ * ∑ _σ : Fin n → Bool, M := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => ?_) (by positivity)
          refine (le_abs_self _).trans (abs_iSup_le _ M fun j => ?_)
          rw [abs_abs]; exact hsgnB σ _ M fun i => hFb j (X i)
      _ = M := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; field_simp
  have hAabs_int : Integrable Aabs μ :=
    Integrable.of_bound hAabs_m.aestronglyMeasurable M (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs]; exact hAabs_le X)
  have hRn' : Rn = ∫ X, Aabs X ∂μ := hRn
  have hRn0 : 0 ≤ Rn := by rw [hRn']; exact integral_nonneg hAabs_nonneg
  set a : ℝ := Rn + M / Real.sqrt n with ha_def
  have ha : 0 < a := add_pos_of_nonneg_of_pos hRn0 (div_pos hM hsn)
  set δ : ℝ := 2 * Real.sqrt a with hδ_def
  have hδ : 0 < δ := mul_pos two_pos (Real.sqrt_pos.2 ha)
  -- the ramp functions
  let ψ : ℝ → ℝ := fun u => kc (1 / 2 - u) - 1 / 2
  let phi : ℝ → ℝ → ℝ := fun c x => kc (1 / 2 - (x - c) / δ)
  have hphi_eq : ∀ c x, phi c x = 1 / 2 + ψ ((x - c) / δ) := fun c x => by
    simp only [phi, ψ]; ring
  have hphi01 : ∀ c x, phi c x ∈ Set.Icc (0 : ℝ) 1 := fun c x => ⟨kc_nonneg _, kc_le_one _⟩
  have hphim : ∀ (c : ℝ) j, Measurable fun x => phi c (F j x) := fun c j =>
    kc_continuous.measurable.comp (measurable_const.sub (((hFm j).sub measurable_const).div_const δ))
  have hψb : ∀ u, |ψ u| ≤ 1 / 2 := fun u => by
    have h0 := kc_nonneg (1 / 2 - u); have h1 := kc_le_one (1 / 2 - u)
    rw [abs_le]; constructor <;> simp only [ψ] <;> linarith
  have hphi_int : ∀ (c : ℝ) j, Integrable (fun x => phi c (F j x)) P := fun c j =>
    Integrable.of_bound (hphim c j).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hphi01 c _).1]; exact (hphi01 c _).2)
  -- the class
  let Csub := {c : ℚ // |(c : ℝ)| ≤ M}
  haveI : Nonempty Csub := ⟨⟨0, by simp; exact hM.le⟩⟩
  let g : (ι × Csub) × Bool → S → ℝ := fun k x =>
    if k.2 then phi ((k.1.2.1 : ℚ) : ℝ) (F k.1.1 x) else 1 - phi ((k.1.2.1 : ℚ) : ℝ) (F k.1.1 x)
  let G : Set (S → ℝ) := Set.range g
  have hgm : ∀ k, Measurable (g k) := by
    rintro ⟨⟨j, c⟩, b⟩; cases b
    · exact measurable_const.sub (hphim _ j)
    · exact hphim _ j
  have hg01 : ∀ k x, g k x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨⟨j, c⟩, b⟩ x
    have := hphi01 ((c.1 : ℚ) : ℝ) (F j x)
    cases b
    · simp only [g, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · simpa only [g, ↓reduceIte] using this
  set δc : ℝ := Real.exp (-2 * t ^ 2) with hδc
  have hδc0 : 0 < δc := Real.exp_pos _
  have hδc1 : δc < 1 := by rw [hδc, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
  have hsq : Real.sqrt (Real.log (1 / δc) / (2 * n)) = t / Real.sqrt n := by
    rw [one_div, Real.log_inv, hδc, Real.log_exp]
    rw [show -(-2 * t ^ 2) / (2 * (n : ℝ)) = (t / Real.sqrt n) ^ 2 by
      rw [div_pow, Real.sq_sqrt hn'.le]; field_simp]
    exact Real.sqrt_sq (by positivity)
  let Gd : Set (Fin n → S) :=
    {X | ∀ f ∈ G, (∫ z, f z ∂P) ≤ (1 / (n : ℝ)) * ∑ i, f (X i) +
        2 * FoundationsML.MultiClass.RademacherComplexity P G n +
        Real.sqrt (Real.log (1 / δc) / (2 * n))}
  have hGm : ∀ f ∈ G, Measurable f := by rintro _ ⟨k, rfl⟩; exact hgm k
  have hGb : ∀ f ∈ G, ∀ z, f z ∈ Set.Icc (0 : ℝ) 1 := by rintro _ ⟨k, rfl⟩ z; exact hg01 k z
  have hGd_meas : MeasurableSet Gd := by
    have : Gd = ⋂ k, {X : Fin n → S | (∫ z, g k z ∂P) ≤ (1 / (n : ℝ)) * ∑ i, g k (X i) +
        2 * FoundationsML.MultiClass.RademacherComplexity P G n +
        Real.sqrt (Real.log (1 / δc) / (2 * n))} := by
      ext X; simp only [Gd, G, Set.forall_mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine MeasurableSet.iInter fun k => measurableSet_le measurable_const ?_
    refine ((measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).add_const _).add_const _
    exact (hgm k).comp (measurable_pi_apply i)
  have hGd_prob : 1 - δc ≤ (μ Gd).toReal := by
    refine FoundationsML.MultiClass.rademacher_bound_measurable_suprema P G hGb hGm n hn
      ?_ ?_ ?_ δc hδc0 hδc1
    · simp only [G, sSup_image_range]
      refine Measurable.iSup fun k => measurable_const.sub (measurable_const.mul
        (Finset.measurable_sum _ fun i _ => ?_))
      exact (hgm k).comp (measurable_pi_apply i)
    · simp only [G, sSup_image_range]
      refine Measurable.iSup fun k => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact ((hgm k).comp ((measurable_pi_apply i).comp measurable_snd)).sub
        ((hgm k).comp ((measurable_pi_apply i).comp measurable_fst))
    · intro σ
      simp only [G, sSup_image_range]
      refine Measurable.iSup fun k => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
      exact measurable_const.mul ((hgm k).comp (measurable_pi_apply i))
  have hcompl : μ Gdᶜ ≤ ENNReal.ofReal δc := by
    rw [prob_compl_eq_one_sub hGd_meas, tsub_le_iff_right]
    have hfin : μ Gd ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add hδc0.le ENNReal.toReal_nonneg]
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hGd_prob])
  -- pointwise bound on the empirical Rademacher complexity of the ramp class
  have hERC : ∀ X : Fin n → S, FoundationsML.MultiClass.EmpiricalRademacherComplexity G X ≤
      2 / δ * (Aabs X + M / Real.sqrt n) := by
    intro X
    let Ψ : (Fin n → Bool) → ι × Csub → ℝ := fun σ k =>
      (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * ψ ((F k.1 (X i) - (k.2.1 : ℝ)) / δ)
    let s : (Fin n → Bool) → ℝ := fun σ => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1)
    have hΨb : ∀ σ k, |Ψ σ k| ≤ 1 / 2 := fun σ k => hsgnB σ _ _ fun i => hψb _
    have hstep : ∀ σ : Fin n → Bool,
        (⨆ k, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g k (X i)) ≤
          s σ / 2 + ⨆ k, |Ψ σ k| := by
      intro σ
      have hbdd : BddAbove (Set.range fun k => |Ψ σ k|) :=
        ⟨1 / 2, by rintro _ ⟨k, rfl⟩; exact hΨb σ k⟩
      refine ciSup_le fun k => ?_
      obtain ⟨⟨j, c⟩, b⟩ := k
      have hle := le_ciSup hbdd (j, c)
      have hterm : ∀ i, (if σ i then (1 : ℝ) else -1) * g ((j, c), b) (X i) =
          (if σ i then (1 : ℝ) else -1) * (1 / 2) + (if b then (1 : ℝ) else -1) *
            ((if σ i then (1 : ℝ) else -1) * ψ ((F j (X i) - (c.1 : ℝ)) / δ)) := by
        intro i
        cases b
        · simp only [g, Bool.false_eq_true, ↓reduceIte, hphi_eq]; ring
        · simp only [g, ↓reduceIte, hphi_eq]; ring
      have key : (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g ((j, c), b) (X i) =
          s σ / 2 + (if b then (1 : ℝ) else -1) * Ψ σ (j, c) := by
        rw [sum_congr rfl fun i _ => hterm i, sum_add_distrib, ← sum_mul, ← mul_sum]
        simp only [s, Ψ]; ring
      rw [key]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [neg_abs_le (Ψ σ (j, c))]
      · simp only [↓reduceIte]; linarith [le_abs_self (Ψ σ (j, c))]
    -- the contraction step
    let T : Set (Fin n → ℝ) := Set.range fun k : ι × Csub => fun i => F k.1 (X i) - (k.2.1 : ℝ)
    have hTne : T.Nonempty := Set.range_nonempty _
    haveI : Nonempty T := hTne.to_subtype
    let φi : Fin n → ℝ → ℝ := fun _ v => δ * ψ (v / δ)
    have hφlip : ∀ i a b, |φi i a - φi i b| ≤ |a - b| := by
      intro i a b
      simp only [φi, ψ]
      rw [show δ * (kc (1 / 2 - a / δ) - 1 / 2) - δ * (kc (1 / 2 - b / δ) - 1 / 2) =
        δ * (kc (1 / 2 - a / δ) - kc (1 / 2 - b / δ)) by ring, abs_mul, abs_of_pos hδ]
      calc δ * |kc (1 / 2 - a / δ) - kc (1 / 2 - b / δ)| ≤ δ * |(1 / 2 - a / δ) - (1 / 2 - b / δ)| :=
            mul_le_mul_of_nonneg_left (kc_lip _ _) hδ.le
        _ = |a - b| := by
            rw [show (1 / 2 - a / δ) - (1 / 2 - b / δ) = (b - a) / δ by ring, abs_div,
              abs_of_pos hδ, abs_sub_comm]; field_simp
    have hφ0 : ∀ i, φi i 0 = 0 := fun i => by simp only [φi, ψ, zero_div, sub_zero, kc_half, sub_self, mul_zero]
    have hTb : Bornology.IsBounded T := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨k, rfl⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      calc |F k.1 (X i) - (k.2.1 : ℝ)| ≤ |F k.1 (X i)| + |(k.2.1 : ℝ)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hFb _ _) k.2.2
        _ = 2 * M := by ring
    have hLT := FoundationsML.MultiClass.ledoux_talagrand_contraction_abs_bounded_index T hTb hTne
      φi hφlip hφ0
    have hQ : ∀ σ : Fin n → Bool, (⨆ k, |Ψ σ k|) ≤ 1 / (n * δ) *
        ⨆ t : T, |∑ i, (if σ i then (1 : ℝ) else -1) * φi i ((t : Fin n → ℝ) i)| := by
      intro σ
      have hbdd : BddAbove (Set.range fun t : T =>
          |∑ i, (if σ i then (1 : ℝ) else -1) * φi i ((t : Fin n → ℝ) i)|) := by
        refine ⟨n * (δ * (1 / 2)), ?_⟩
        rintro _ ⟨t, rfl⟩
        refine abs_sum_sign_le σ _ _ fun i => ?_
        simp only [φi]; rw [abs_mul, abs_of_pos hδ]
        exact mul_le_mul_of_nonneg_left (hψb _) hδ.le
      refine ciSup_le fun k => ?_
      have hmem := le_ciSup hbdd ⟨fun i => F k.1 (X i) - (k.2.1 : ℝ), k, rfl⟩
      have e : Ψ σ k = 1 / (n * δ) *
          ∑ i, (if σ i then (1 : ℝ) else -1) * φi i (F k.1 (X i) - (k.2.1 : ℝ)) := by
        simp only [Ψ, φi]
        rw [show ∑ i, (if σ i then (1 : ℝ) else -1) * (δ * ψ ((F k.1 (X i) - (k.2.1 : ℝ)) / δ)) =
          δ * ∑ i, (if σ i then (1 : ℝ) else -1) * ψ ((F k.1 (X i) - (k.2.1 : ℝ)) / δ) by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
        field_simp
      rw [e, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hmem (by positivity)
    have hTsup : ∀ σ : Fin n → Bool,
        (⨆ t : T, |∑ i, (if σ i then (1 : ℝ) else -1) * (t : Fin n → ℝ) i|) ≤
          n * ((⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|) +
            M * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|) := by
      intro σ
      have hbdd : BddAbove (Set.range fun j : ι =>
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|) :=
        ⟨M, by rintro _ ⟨j, rfl⟩; exact hsgnB σ _ M fun i => hFb j (X i)⟩
      refine ciSup_le ?_
      rintro ⟨_, ⟨j, c⟩, rfl⟩
      have hj := le_ciSup hbdd j
      have e1 : ∀ w : Fin n → ℝ, |∑ i, (if σ i then (1 : ℝ) else -1) * w i| =
          n * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * w i| := by
        intro w; rw [abs_mul, abs_of_pos (one_div_pos.2 hn')]; field_simp
      have e2 : ∑ i, (if σ i then (1 : ℝ) else -1) * (F j (X i) - (c.1 : ℝ)) =
          ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i) -
            (c.1 : ℝ) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1 := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      show |∑ i, (if σ i then (1 : ℝ) else -1) * (F j (X i) - (c.1 : ℝ))| ≤ _
      rw [e2]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, e1, e1 (fun _ => 1)]
      have hc := c.2
      have h3 := abs_nonneg ((1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1)
      have h4 : |(c.1 : ℝ)| * (n * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|) ≤
          M * (n * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hj hn'.le]
    have hKPK := FoundationsML.MultiClass.rademacher_average_abs_le_root_mean_square n hn
      (fun _ => 1)
    have hKPK' : (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1| ≤ 1 / Real.sqrt n := by
      refine hKPK.trans (le_of_eq ?_)
      simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [show (1 / (n : ℝ)) * n = 1 by field_simp, Real.sqrt_one, mul_one]
    -- assemble
    have hsum0 := sum_sign_zero n
    calc FoundationsML.MultiClass.EmpiricalRademacherComplexity G X
        = (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
            ⨆ k, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g k (X i) := by
          simp only [FoundationsML.MultiClass.EmpiricalRademacherComplexity, G, sSup_image_range]
      _ ≤ (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, (s σ / 2 + ⨆ k, |Ψ σ k|) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hstep σ) (by positivity)
      _ = (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ⨆ k, |Ψ σ k| := by
          rw [sum_add_distrib, ← sum_div]
          simp only [s, ← mul_sum, hsum0]; ring
      _ ≤ (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, 1 / (n * δ) *
            ⨆ t : T, |∑ i, (if σ i then (1 : ℝ) else -1) * φi i ((t : Fin n → ℝ) i)| :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hQ σ) (by positivity)
      _ = 1 / (n * δ) * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
            ⨆ t : T, |∑ i, (if σ i then (1 : ℝ) else -1) * φi i ((t : Fin n → ℝ) i)|) := by
          rw [← mul_sum]; ring
      _ ≤ 1 / (n * δ) * (2 * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
            ⨆ t : T, |∑ i, (if σ i then (1 : ℝ) else -1) * (t : Fin n → ℝ) i|)) :=
          mul_le_mul_of_nonneg_left hLT (by positivity)
      _ ≤ 1 / (n * δ) * (2 * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
            n * ((⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|) +
              M * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|))) := by
          gcongr with σ
          exact hTsup σ
      _ = 2 / δ * (Aabs X + M * ((1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
            |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|)) := by
          simp only [Aabs, ← mul_sum, sum_add_distrib]
          field_simp
      _ ≤ 2 / δ * (Aabs X + M / Real.sqrt n) := by
          gcongr
          calc M * ((1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
                |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|) ≤ M * (1 / Real.sqrt n) :=
                mul_le_mul_of_nonneg_left hKPK' hM.le
            _ = M / Real.sqrt n := by ring
  -- integrate
  have hEm : Measurable fun X : Fin n → S =>
      FoundationsML.MultiClass.EmpiricalRademacherComplexity G X := by
    simp only [FoundationsML.MultiClass.EmpiricalRademacherComplexity, G, sSup_image_range]
    refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)
    refine Measurable.iSup fun k => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    exact measurable_const.mul ((hgm k).comp (measurable_pi_apply i))
  have hEb : ∀ X : Fin n → S,
      |FoundationsML.MultiClass.EmpiricalRademacherComplexity G X| ≤ 1 := by
    intro X
    simp only [FoundationsML.MultiClass.EmpiricalRademacherComplexity, G, sSup_image_range]
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 1 / (2 : ℝ) ^ n * |∑ σ : Fin n → Bool, ⨆ k, 1 / (n : ℝ) * ∑ i : Fin n,
          (if σ i then (1 : ℝ) else -1) * g k (X i)|
        ≤ 1 / (2 : ℝ) ^ n * ∑ _σ : Fin n → Bool, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun σ _ => abs_iSup_le _ 1 fun k => hsgnB σ _ 1 fun i => ?_))
            (by positivity)
          rw [abs_of_nonneg (hg01 k _).1]; exact (hg01 k _).2
      _ = 1 := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; field_simp
  have hEint : Integrable (fun X : Fin n → S =>
      FoundationsML.MultiClass.EmpiricalRademacherComplexity G X) μ :=
    Integrable.of_bound hEm.aestronglyMeasurable 1 (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs]; exact hEb X)
  have hRC : FoundationsML.MultiClass.RademacherComplexity P G n ≤ 2 / δ * a := by
    simp only [FoundationsML.MultiClass.RademacherComplexity]
    calc ∫ X, FoundationsML.MultiClass.EmpiricalRademacherComplexity G X ∂μ
        ≤ ∫ X, 2 / δ * (Aabs X + M / Real.sqrt n) ∂μ :=
          integral_mono hEint ((hAabs_int.add (integrable_const _)).const_mul _) hERC
      _ = 2 / δ * a := by
          rw [integral_const_mul, integral_add hAabs_int (integrable_const _), integral_const,
            ← hRn']
          simp [ha_def]
  -- the deviation on the good event, for rational centres
  set η' : ℝ := 2 * FoundationsML.MultiClass.RademacherComplexity P G n + t / Real.sqrt n
    with hη'
  have hηle : η' ≤ 4 / δ * a + t / Real.sqrt n := by
    have : 2 * FoundationsML.MultiClass.RademacherComplexity P G n ≤ 4 / δ * a := by
      have h := hRC; rw [show 4 / δ * a = 2 * (2 / δ * a) by ring]; linarith
    linarith
  let D : (Fin n → S) → ι → ℝ → ℝ := fun X j c =>
    (∫ x, phi c (F j x) ∂P) - (1 / (n : ℝ)) * ∑ i, phi c (F j (X i))
  have hDrat : ∀ X ∈ Gd, ∀ j, ∀ c : Csub, |D X j (c.1 : ℝ)| ≤ η' := by
    intro X hX j c
    have h1 := hX _ ⟨((j, c), true), rfl⟩
    have h2 := hX _ ⟨((j, c), false), rfl⟩
    simp only [g, Bool.false_eq_true, ↓reduceIte] at h1 h2
    rw [hsq] at h1 h2
    have e1 : ∫ z, (1 - phi (c.1 : ℝ) (F j z)) ∂P = 1 - ∫ z, phi (c.1 : ℝ) (F j z) ∂P := by
      rw [integral_sub (integrable_const _) (hphi_int _ j)]; simp
    have e2 : (1 / (n : ℝ)) * ∑ i, (1 - phi (c.1 : ℝ) (F j (X i))) =
        1 - (1 / (n : ℝ)) * ∑ i, phi (c.1 : ℝ) (F j (X i)) := by
      rw [sum_sub_distrib]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]; field_simp
    rw [e1, e2] at h2
    simp only [D]
    rw [abs_le]; constructor <;> linarith
  -- Lipschitz dependence on the centre
  have hDlip : ∀ X j (c c' : ℝ), |D X j c - D X j c'| ≤ 2 * (|c - c'| / δ) := by
    intro X j c c'
    have hpt : ∀ x, |phi c x - phi c' x| ≤ |c - c'| / δ := by
      intro x
      refine (kc_lip _ _).trans (le_of_eq ?_)
      rw [show 1 / 2 - (x - c) / δ - (1 / 2 - (x - c') / δ) = (c - c') / δ by ring, abs_div,
        abs_of_pos hδ]
    have hI : |(∫ x, phi c (F j x) ∂P) - ∫ x, phi c' (F j x) ∂P| ≤ |c - c'| / δ := by
      rw [← integral_sub (hphi_int c j) (hphi_int c' j)]
      have := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun x => phi c (F j x) - phi c' (F j x)) (C := |c - c'| / δ)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hpt _)
      simpa [Real.norm_eq_abs] using this
    have hE : |(1 / (n : ℝ)) * ∑ i, phi c (F j (X i)) - (1 / (n : ℝ)) * ∑ i, phi c' (F j (X i))|
        ≤ |c - c'| / δ := by
      rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.2 hn')]
      calc 1 / (n : ℝ) * |∑ i, (phi c (F j (X i)) - phi c' (F j (X i)))|
          ≤ 1 / (n : ℝ) * ∑ _i : Fin n, |c - c'| / δ :=
            mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun i _ => hpt _)) (by positivity)
        _ = |c - c'| / δ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    simp only [D]
    calc |(∫ x, phi c (F j x) ∂P) - (1 / (n : ℝ)) * ∑ i, phi c (F j (X i)) -
          ((∫ x, phi c' (F j x) ∂P) - (1 / (n : ℝ)) * ∑ i, phi c' (F j (X i)))|
        = |((∫ x, phi c (F j x) ∂P) - ∫ x, phi c' (F j x) ∂P) -
            ((1 / (n : ℝ)) * ∑ i, phi c (F j (X i)) - (1 / (n : ℝ)) * ∑ i, phi c' (F j (X i)))| := by
          ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  -- real centres
  have hDreal : ∀ X ∈ Gd, ∀ j, ∀ c : ℝ, -M ≤ c → c < M → |D X j c| ≤ η' := by
    intro X hX j c hc1 hc2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c < min (c + ε * δ / 2) M from
      lt_min (by have := mul_pos hε hδ; linarith) hc2)
    have hqM : |(q : ℝ)| ≤ M := abs_le.2 ⟨by linarith, (lt_min_iff.1 hq2).2.le⟩
    have h1 := hDrat X hX j ⟨q, hqM⟩
    have h2 := hDlip X j c q
    have h3 : |c - q| / δ ≤ ε / 2 := by
      rw [div_le_iff₀ hδ, abs_sub_comm, abs_of_pos (by linarith)]
      have := (lt_min_iff.1 hq2).1; linarith
    calc |D X j c| ≤ |D X j c - D X j q| + |D X j q| := by
          have := abs_add_le (D X j c - D X j q) (D X j q); simpa using this
      _ ≤ 2 * (ε / 2) + η' := add_le_add (h2.trans (by linarith)) h1
      _ = η' + ε := by ring
  refine ⟨Gd, hcompl, ?_⟩
  intro X hX j y
  have hη0 : 0 ≤ 4 / δ * a + t / Real.sqrt n := by positivity
  have hlo : ∀ v, v ≤ y → phi (y + δ / 2) v = 1 := by
    intro v hv; simp only [phi]; apply kc_of_one_le
    have : 0 ≤ (y - v) / δ := div_nonneg (by linarith) hδ.le
    have e : 1 / 2 - (v - (y + δ / 2)) / δ = 1 + (y - v) / δ := by field_simp; ring
    rw [e]; linarith
  have hhi : ∀ v, y + δ < v → phi (y + δ / 2) v = 0 := by
    intro v hv; simp only [phi]; apply kc_of_nonpos
    have : 1 < (v - y) / δ := (one_lt_div hδ).2 (by linarith)
    have e : 1 / 2 - (v - (y + δ / 2)) / δ = 1 - (v - y) / δ := by field_simp; ring
    rw [e]; linarith
  by_cases hy1 : y < -M
  · have hset : {x | F j x ≤ y} = (∅ : Set S) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [(abs_le.1 (hFb j x)).1]
    have hfil : (univ.filter fun i => F j (X i) ≤ y) = ∅ := by
      ext i; simp only [mem_filter, mem_univ, true_and]
      simp only [Finset.notMem_empty, iff_false, not_le]
      linarith [(abs_le.1 (hFb j (X i))).1]
    rw [hset, hfil]
    simp only [card_empty, Nat.cast_zero, mul_zero, measure_empty, ENNReal.toReal_zero]
    constructor
    · exact add_nonneg ENNReal.toReal_nonneg hη0
    · exact add_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hη0
  by_cases hy2 : M - δ ≤ y
  · have hset : {x | F j x ≤ y + δ} = (Set.univ : Set S) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [(abs_le.1 (hFb j x)).2]
    have hfil : (univ.filter fun i => F j (X i) ≤ y + δ) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
      linarith [(abs_le.1 (hFb j (X i))).2]
    rw [hset, hfil]
    simp only [measure_univ, ENNReal.toReal_one, card_univ, Fintype.card_fin]
    have hP1 : (P {x | F j x ≤ y}).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hc1 : (1 / (n : ℝ)) * ((univ.filter fun i => F j (X i) ≤ y).card : ℝ) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hn', mul_one]
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    have hn1 : (1 / (n : ℝ)) * n = 1 := by field_simp
    rw [hn1]
    constructor <;> linarith
  push Not at hy1 hy2
  have hD := hDreal X hX j (y + δ / 2) (by linarith) (by linarith)
  simp only [D] at hD
  rw [abs_le] at hD
  have hms : ∀ z : ℝ, MeasurableSet {x | F j x ≤ z} := fun z =>
    measurableSet_le (hFm j) measurable_const
  have hlo_ind : ∀ x, {x | F j x ≤ y}.indicator 1 x ≤ phi (y + δ / 2) (F j x) := by
    intro x; rw [Set.indicator_apply]; split_ifs with h
    · rw [hlo _ h]; simp
    · exact (hphi01 _ _).1
  have hhi_ind : ∀ x, phi (y + δ / 2) (F j x) ≤ {x | F j x ≤ y + δ}.indicator 1 x := by
    intro x; rw [Set.indicator_apply]; split_ifs with h
    · simpa using (hphi01 _ _).2
    · exact (hhi _ (not_le.1 h)).le
  have hA1 := toReal_le_integral P _ (hms y) _ (hphi_int (y + δ / 2) j) hlo_ind
  have hA2 := integral_le_toReal P _ (hms (y + δ)) _ (hphi_int (y + δ / 2) j) hhi_ind
  have hB1 : (1 / (n : ℝ)) * ((univ.filter fun i => F j (X i) ≤ y).card : ℝ) ≤
      (1 / (n : ℝ)) * ∑ i, phi (y + δ / 2) (F j (X i)) := by
    rw [card_filter_real]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
    split_ifs with h
    · exact (hlo _ h).ge
    · exact (hphi01 _ _).1
  have hB2 : (1 / (n : ℝ)) * ∑ i, phi (y + δ / 2) (F j (X i)) ≤
      (1 / (n : ℝ)) * ((univ.filter fun i => F j (X i) ≤ y + δ).card : ℝ) := by
    rw [card_filter_real]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
    split_ifs with h
    · exact (hphi01 _ _).2
    · exact (hhi _ (not_le.1 h)).le
  constructor <;> linarith [hD.1, hD.2]

end KPT10Aux

open KPT10Aux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | 2 * Real.sqrt (Rn + M / Real.sqrt n) + t / Real.sqrt n ≤
        ⨆ j : ι, Lev
          (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
          (fun y => (P {x | F j x ≤ y}).toReal)} ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2)) := by
  classical
  intro Rn Lev
  set μ : Measure (Fin n → S) := Measure.pi fun _ : Fin n => P with hμ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hRn0 : 0 ≤ Rn := integral_nonneg fun X =>
    mul_nonneg (by positivity) (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  set a : ℝ := Rn + M / Real.sqrt n with ha_def
  have ha : 0 < a := add_pos_of_nonneg_of_pos hRn0 (div_pos hM hsn)
  set E : Set (Fin n → S) := {X : Fin n → S | 2 * Real.sqrt a + t / Real.sqrt n ≤
        ⨆ j : ι, Lev
          (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
          (fun y => (P {x | F j x ≤ y}).toReal)} with hE
  have hle : ∀ t' ∈ Set.Ioo 0 t, μ E ≤ ENNReal.ofReal (Real.exp (-2 * t' ^ 2)) := by
    rintro t' ⟨ht'0, ht't⟩
    obtain ⟨Gd, hGd, hcmp⟩ := main_fixed P F hFm M hM hFb n hn t' ht'0 Rn rfl
    refine le_trans (measure_mono ?_) hGd
    intro X hXE hXG
    have hL : ∀ j, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal) ≤ 2 * Real.sqrt a + t' / Real.sqrt n := by
      intro j
      have hF1 : Monotone fun y => (1 / (n : ℝ)) *
          ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ) := by
        intro y1 y2 h
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast card_le_card fun i hi => by
          simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith
      have hF2 : Monotone fun y => (P {x | F j x ≤ y}).toReal := by
        intro y1 y2 h
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => by
          simp only [Set.mem_ofPred_eq] at hx ⊢; linarith)
      have hK := FoundationsML.MultiClass.levy_distance_shifted_comparison_bound _ _ hF1 hF2
      dsimp only at hK
      exact hK.2 a (t' / Real.sqrt n) ha (by positivity) fun y => hcmp X hXG j y
    have hsup : (⨆ j : ι, Lev
          (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
          (fun y => (P {x | F j x ≤ y}).toReal)) ≤ 2 * Real.sqrt a + t' / Real.sqrt n :=
      ciSup_le hL
    have hlt : t' / Real.sqrt n < t / Real.sqrt n := div_lt_div_of_pos_right ht't hsn
    have hXE' : 2 * Real.sqrt a + t / Real.sqrt n ≤ _ := hXE
    linarith
  have hcont : Filter.Tendsto (fun t' : ℝ => ENNReal.ofReal (Real.exp (-2 * t' ^ 2)))
      (nhdsWithin t (Set.Iio t)) (nhds (ENNReal.ofReal (Real.exp (-2 * t ^ 2)))) := by
    have : Continuous fun t' : ℝ => ENNReal.ofReal (Real.exp (-2 * t' ^ 2)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact (this.tendsto t).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t' ht' using hle t' ht'
