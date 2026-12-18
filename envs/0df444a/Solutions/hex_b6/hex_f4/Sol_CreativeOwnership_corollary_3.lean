-- Prove2me | solution 1 for CreativeOwnership.corollary_3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:13:47.28486+00:00
-- url     : https://prove2.me/submissions/a1d3cb0a-2809-45dd-80da-0fa9e8d67c3d

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio
import Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected

open MeasureTheory ProbabilityTheory Filter Topology CreativeOwnership
open scoped ENNReal Pointwise

namespace T1Disp

/-! ### Real integrals of the Laplace density -/

lemma lap_Ioi (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ s in Set.Ioi t, ENNReal.ofReal (Real.exp (-|s|) / 2) = ENNReal.ofReal (Real.exp (-t) / 2) := by
  have h1 : ∫⁻ s in Set.Ioi t, ENNReal.ofReal (Real.exp (-|s|) / 2)
      = ∫⁻ s in Set.Ioi t, ENNReal.ofReal (Real.exp (-s) / 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have : 0 < s := lt_of_le_of_lt ht hs
    rw [abs_of_pos this]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_exp_neg_Ioi]
  · exact (integrableOn_exp_neg_Ioi t).div_const 2
  · exact Filter.Eventually.of_forall (fun s => by positivity)

lemma lap_Iic (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ s in Set.Iic (-t), ENNReal.ofReal (Real.exp (-|s|) / 2) = ENNReal.ofReal (Real.exp (-t) / 2) := by
  have h1 : ∫⁻ s in Set.Iic (-t), ENNReal.ofReal (Real.exp (-|s|) / 2)
      = ∫⁻ s in Set.Iic (-t), ENNReal.ofReal (Real.exp s / 2) := by
    refine setLIntegral_congr_fun measurableSet_Iic (fun s hs => ?_)
    have : s ≤ 0 := le_trans (Set.mem_Iic.1 hs) (by linarith)
    rw [abs_of_nonpos this, neg_neg]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_exp_Iic]
  · exact (integrableOn_exp_Iic (-t)).div_const 2
  · exact Filter.Eventually.of_forall (fun s => by positivity)

lemma lap_Ici (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ s in Set.Ici t, ENNReal.ofReal (Real.exp (-|s|) / 2) = ENNReal.ofReal (Real.exp (-t) / 2) := by
  rw [← lap_Ioi t ht]
  exact setLIntegral_congr Ioi_ae_eq_Ici.symm

lemma lap_Iio (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ s in Set.Iio (-t), ENNReal.ofReal (Real.exp (-|s|) / 2) = ENNReal.ofReal (Real.exp (-t) / 2) := by
  rw [← lap_Iic t ht]
  exact setLIntegral_congr Iio_ae_eq_Iic

/-! ### The embedding `ℝ ≃ Creation 1` -/

noncomputable def E1 : ℝ ≃ᵐ Creation 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

lemma E1_mp : MeasurePreserving E1 volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

lemma E1_apply (s : ℝ) (i : Fin 1) : E1 s i = s := rfl

lemma norm_E1 (s : ℝ) : ‖E1 s‖ = |s| := by
  rw [EuclideanSpace.norm_eq]
  simp [E1_apply, Real.sqrt_sq_eq_abs]

lemma E1_smul (c s : ℝ) : E1 (c * s) = c • E1 s := by
  ext i
  simp [E1_apply]

/-! ### The Laplace law on `Creation 1` -/

noncomputable def lapF (x : Creation 1) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖x‖) / 2)

lemma lapF_meas : Measurable lapF := by
  unfold lapF; fun_prop

noncomputable def lap : Measure (Creation 1) := volume.withDensity lapF

lemma lap_apply {S : Set (Creation 1)} (hS : MeasurableSet S) :
    lap S = ∫⁻ s in E1 ⁻¹' S, ENNReal.ofReal (Real.exp (-|s|) / 2) := by
  rw [lap, withDensity_apply _ hS, ← E1_mp.setLIntegral_comp_preimage_emb E1.measurableEmbedding]
  refine setLIntegral_congr_fun (E1.measurable hS) (fun s _ => ?_)
  simp [lapF, norm_E1]

lemma lap_univ : lap Set.univ = 1 := by
  rw [lap_apply MeasurableSet.univ, Set.preimage_univ]
  have : (Set.univ : Set ℝ) = Set.Iio (-0) ∪ Set.Ici 0 := by
    ext s; simp [lt_or_ge]
  rw [this, lintegral_union measurableSet_Ici, lap_Iio 0 le_rfl, lap_Ici 0 le_rfl]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  · exact Set.disjoint_left.2 (fun s h1 h2 => by simp at h1 h2; linarith)

instance : IsProbabilityMeasure lap := ⟨lap_univ⟩

lemma lap_tail (t : ℝ) (ht : 0 ≤ t) : lap {x | t < ‖x‖} = ENNReal.ofReal (Real.exp (-t)) := by
  rw [lap_apply (measurableSet_lt measurable_const measurable_norm)]
  have : E1 ⁻¹' {x | t < ‖x‖} = Set.Ioi t ∪ Set.Iio (-t) := by
    ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_E1, Set.mem_union, Set.mem_Ioi,
      Set.mem_Iio]
    rw [lt_abs]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · right; linarith
    · exact Or.inl h
    · right; linarith
  rw [this, lintegral_union measurableSet_Iio, lap_Ioi t ht, lap_Iio t ht]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · exact Set.disjoint_left.2 (fun s h1 h2 => by simp at h1 h2; linarith)

lemma lap_tail_le (t : ℝ) (ht : 0 ≤ t) : lap {x | t ≤ ‖x‖} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  rw [lap_apply (measurableSet_le measurable_const measurable_norm)]
  have : E1 ⁻¹' {x | t ≤ ‖x‖} ⊆ Set.Ici t ∪ Set.Iic (-t) := by
    intro s hs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_E1] at hs
    simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic]
    rcases le_abs'.1 hs with h | h
    · right; linarith
    · left; exact h
  calc _ ≤ ∫⁻ s in Set.Ici t ∪ Set.Iic (-t), ENNReal.ofReal (Real.exp (-|s|) / 2) :=
        lintegral_mono_set this
    _ ≤ _ := lintegral_union_le _ _ _
    _ = _ := by
      rw [lap_Ici t ht, lap_Iic t ht, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

lemma lap_dir (r : ℝ) (hr : 0 < r) (A : Set (Creation 1)) (a : Creation 1) (ha : a ∈ A)
    (ha1 : ‖a‖ = 1) (hmeas : MeasurableSet {x : Creation 1 | r ≤ ‖x‖ ∧ ‖x‖⁻¹ • x ∈ A}) :
    ENNReal.ofReal (Real.exp (-r) / 2) ≤ lap {x | r ≤ ‖x‖ ∧ ‖x‖⁻¹ • x ∈ A} := by
  set σ := E1.symm a with hσ
  have haσ : a = E1 σ := by simp [hσ]
  have hσ1 : |σ| = 1 := by rw [← norm_E1, ← haσ, ha1]
  rw [lap_apply hmeas]
  rcases abs_eq (zero_le_one) |>.1 hσ1 with h | h
  · rw [← lap_Ici r hr.le]
    refine lintegral_mono_set (fun s hs => ?_)
    have hs' : r ≤ s := hs
    have hs0 : 0 < s := lt_of_lt_of_le hr hs'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_E1, abs_of_pos hs0]
    refine ⟨hs', ?_⟩
    rw [← E1_smul, inv_mul_cancel₀ hs0.ne', ← h, ← haσ]; exact ha
  · rw [← lap_Iic r hr.le]
    refine lintegral_mono_set (fun s hs => ?_)
    have hs' : s ≤ -r := hs
    have hs0 : s < 0 := by linarith
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_E1, abs_of_neg hs0]
    refine ⟨by linarith, ?_⟩
    have : (-s)⁻¹ * s = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel₀ hs0.ne]
    rw [← E1_smul, this, ← h, ← haσ]; exact ha

/-! ### The dyadic-ball generator -/

def dyf (C : Set (Creation 1)) : Set (Creation 1) :=
  ⋂ (k : ℤ) (_ : C ⊆ Metric.closedBall 0 ((2:ℝ) ^ k)), Metric.closedBall 0 ((2:ℝ) ^ k)

noncomputable def dy : Generator (Creation 1) :=
  ClosureOperator.mk' dyf
    (fun C D hCD => Set.subset_iInter₂ fun k hk => Set.iInter₂_subset k (hCD.trans hk))
    (fun C => Set.subset_iInter₂ fun k hk => hk)
    (fun C => Set.subset_iInter₂ fun k hk => Set.iInter₂_subset k (Set.iInter₂_subset k hk))

lemma dy_apply (C : Set (Creation 1)) : dy C = dyf C := rfl

lemma dy_sub {C : Set (Creation 1)} {k : ℤ} (hk : C ⊆ Metric.closedBall 0 ((2:ℝ) ^ k)) :
    dy C ⊆ Metric.closedBall 0 ((2:ℝ) ^ k) := Set.iInter₂_subset k hk

lemma dy_convex : IsConvexValued dy := fun C =>
  convex_iInter₂ fun k _ => convex_closedBall 0 _

lemma dy_fin : ∀ C : Set (Creation 1), C.Finite → volume (dy C) ≠ ⊤ := by
  intro C hC
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hC.isBounded
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1:ℝ) < 2)
  have h : C ⊆ Metric.closedBall 0 ((2:ℝ) ^ (k:ℤ)) := by
    refine hR.trans (Metric.closedBall_subset_closedBall ?_)
    rw [zpow_natCast]; exact hk.le
  exact ne_of_lt (lt_of_le_of_lt (measure_mono (dy_sub h)) measure_closedBall_lt_top)

lemma dy_uls : IsULS dy := by
  intro ε _
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt |1 - ε| (one_lt_two : (1:ℝ) < 2)
  refine ⟨1 + 2 ^ m, by positivity, fun C _ => ?_⟩
  rintro z ⟨x, hx, rfl⟩
  rw [dy_apply] at hx ⊢
  refine Set.mem_iInter₂.2 fun j hj => ?_
  have h2m : (0:ℝ) < 2 ^ m := by positivity
  have hC : C ⊆ Metric.closedBall 0 ((2:ℝ) ^ (j - (m:ℤ))) := by
    intro c hc
    have := hj ⟨c, hc, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] at this ⊢
    have e1 : |1 - (1 + (2:ℝ) ^ m)| = 2 ^ m := by
      rw [show 1 - (1 + (2:ℝ) ^ m) = -(2 ^ m) by ring, abs_neg, abs_of_pos h2m]
    rw [e1] at this
    rw [zpow_sub₀ (by norm_num), zpow_natCast, le_div_iff₀ h2m]
    linarith
  have hx' := Set.mem_iInter₂.1 hx _ hC
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] at hx' ⊢
  calc |1 - ε| * ‖x‖ ≤ 2 ^ m * 2 ^ (j - (m:ℤ)) :=
        mul_le_mul hm.le hx' (norm_nonneg _) h2m.le
    _ = 2 ^ j := by
        rw [zpow_sub₀ (by norm_num), zpow_natCast]; field_simp

/-! ### Ratio at a record crossing -/

lemma vol_ball (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : Creation 1) r) =
      ENNReal.ofReal r * volume (Metric.ball (0 : Creation 1) 1) := by
  rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, pow_one]

lemma ratio_le (y : ℕ → Creation 1) (k : ℤ) (n : ℕ) (hlt : ∀ i < n, ‖y i‖ ≤ (2:ℝ) ^ k)
    (hn : (2:ℝ) ^ k < ‖y n‖) :
    permissibleRatio dy ((fun i => y i) '' Set.Iio (n + 1)) ≤ 1 / 2 := by
  set C := (fun i => y i) '' Set.Iio (n + 1) with hCdef
  have hyn : y n ∈ C := ⟨n, by simp, rfl⟩
  have hp : permissibleSet dy C ⊆ Metric.closedBall 0 ((2:ℝ) ^ k) := by
    refine (Set.inter_subset_right.trans (Set.iInter₂_subset (y n) hyn)).trans ?_
    unfold cPermissibleSet
    refine dy_sub ?_
    rintro _ ⟨⟨i, hi, rfl⟩, hne⟩
    have hin : i ≠ n := fun h => hne (by simp [h])
    have : i < n := by simp at hi; omega
    simpa using hlt i this
  have hg : Metric.closedBall 0 ((2:ℝ) ^ (k + 1)) ⊆ dy C := by
    rw [dy_apply]
    refine Set.subset_iInter₂ fun j hj => Metric.closedBall_subset_closedBall ?_
    have h1 : ‖y n‖ ≤ 2 ^ j := by simpa using hj hyn
    have h2 : (2:ℝ) ^ k < 2 ^ j := lt_of_lt_of_le hn h1
    have h3 : k < j := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 h2
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hV0 : volume (Metric.ball (0 : Creation 1) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 one_pos).ne'
  have hVt : volume (Metric.ball (0 : Creation 1) 1) ≠ ⊤ := measure_ball_lt_top.ne
  unfold permissibleRatio
  calc volume (permissibleSet dy C) / volume (dy C)
      ≤ volume (Metric.closedBall (0 : Creation 1) ((2:ℝ) ^ k)) /
          volume (Metric.closedBall (0 : Creation 1) ((2:ℝ) ^ (k + 1))) :=
        ENNReal.div_le_div (measure_mono hp) (measure_mono hg)
    _ = 1 / 2 := by
        rw [vol_ball _ (by positivity), vol_ball _ (by positivity),
          ENNReal.mul_div_mul_right _ _ hV0 hVt, ← ENNReal.ofReal_div_of_pos (by positivity),
          zpow_add₀ (by norm_num), zpow_one, div_mul_cancel_left₀ (by positivity)]
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp

lemma not_tendsto (y : ℕ → Creation 1) (hy : ∀ k : ℕ, ∃ n, (2:ℝ) ^ k < ‖y n‖) :
    ¬ Tendsto (fun n => permissibleRatio dy ((fun i => y i) '' Set.Iio n)) atTop (𝓝 1) := by
  intro h
  have hev := h (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range N, ‖y i‖) (one_lt_two : (1:ℝ) < 2)
  have hex : ∃ n, (2:ℝ) ^ k < ‖y n‖ := hy k
  classical
  set n := Nat.find hex with hn
  have hnP : (2:ℝ) ^ k < ‖y n‖ := Nat.find_spec hex
  have hlt : ∀ i < n, ‖y i‖ ≤ (2:ℝ) ^ (k:ℤ) := by
    intro i hi
    rw [zpow_natCast]
    exact le_of_not_gt (Nat.find_min hex hi)
  have hNn : N ≤ n := by
    by_contra hc
    push Not at hc
    have : ‖y n‖ ≤ ∑ i ∈ Finset.range N, ‖y i‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_range.2 hc)
    linarith
  have h1 := ratio_le y k n hlt (by rw [zpow_natCast]; exact hnP)
  have h2 := hN (n + 1) (by omega)
  exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl _)

/-! ### Uniform light tails of the Laplace law -/

lemma lap_ult : HasUniformLightTails lap := by
  refine ⟨?_, ?_⟩
  · have hc : ConcaveOn ℝ (Set.Ici (0:ℝ)) (fun t : ℝ => -t) := (convexOn_id (convex_Ici 0)).neg
    refine hc.congr (fun t ht => ?_)
    simp only
    rw [lap_tail t ht, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  · set L := ((volume : Measure (Creation 1)).toSphere Set.univ).toReal with hL
    have hLt : (volume : Measure (Creation 1)).toSphere Set.univ ≠ ⊤ := by
      rw [Measure.toSphere_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
    have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
    refine ⟨1 / (2 * (L + 1)), by positivity, fun r hr A hA hAm => ?_⟩
    have hmeas : MeasurableSet {x : Creation 1 | r ≤ ‖x‖ ∧ ‖x‖⁻¹ • x ∈ A} :=
      (measurableSet_le measurable_const measurable_norm).inter
        (hAm.preimage (by fun_prop))
    rcases A.eq_empty_or_nonempty with hAe | ⟨a, ha⟩
    · subst hAe; simp
    have ha1 : ‖a‖ = 1 := by simpa using hA ha
    calc ENNReal.ofReal (1 / (2 * (L + 1))) *
          (volume : Measure (Creation 1)).toSphere (Subtype.val ⁻¹' A) * lap {x | r ≤ ‖x‖}
        ≤ ENNReal.ofReal (1 / (2 * (L + 1))) * ENNReal.ofReal L *
            ENNReal.ofReal (Real.exp (-r)) := by
          gcongr
          · rw [hL, ENNReal.ofReal_toReal hLt]; exact measure_mono (Set.subset_univ _)
          · exact lap_tail_le r hr.le
      _ = ENNReal.ofReal (1 / (2 * (L + 1)) * L * Real.exp (-r)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp (-r) / 2) := by
          apply ENNReal.ofReal_le_ofReal
          have he := (Real.exp_pos (-r)).le
          rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
            (by norm_num)]
          nlinarith
      _ ≤ _ := lap_dir r hr A a ha ha1 hmeas

/-! ### The i.i.d. process -/

noncomputable def PP : Measure (ℕ → Creation 1) := Measure.infinitePi (fun _ : ℕ => lap)

instance : IsProbabilityMeasure PP := by unfold PP; infer_instance

def XX : ℕ → (ℕ → Creation 1) → Creation 1 := fun i ω => ω i

lemma map_XX (i : ℕ) : PP.map (XX i) = lap := (measurePreserving_eval_infinitePi _ i).map_eq

lemma XX_proc : IsCreativeProcess PP XX where
  measurable i := measurable_pi_apply i
  indep := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  identDistrib i := ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
    by rw [map_XX, map_XX]⟩
  positiveDensity := by
    rw [map_XX]
    exact ⟨lapF, lapF_meas, fun x => by unfold lapF; positivity, rfl⟩

lemma bounded_null (b : ℝ) (hb : 0 ≤ b) : PP {ω | ∀ n, ‖ω n‖ ≤ b} = 0 := by
  set q := lap {x : Creation 1 | ‖x‖ ≤ b} with hq
  have hq1 : q < 1 := by
    have hcompl : {x : Creation 1 | ‖x‖ ≤ b} = {x | b < ‖x‖}ᶜ := by ext; simp
    rw [hq, hcompl, prob_compl_eq_one_sub (measurableSet_lt measurable_const measurable_norm),
      lap_tail b hb]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hle : ∀ N : ℕ, PP {ω | ∀ n, ‖ω n‖ ≤ b} ≤ q ^ N := by
    intro N
    calc PP {ω | ∀ n, ‖ω n‖ ≤ b}
        ≤ PP (Set.pi (↑(Finset.range N)) (fun _ => {x : Creation 1 | ‖x‖ ≤ b})) := by
          refine measure_mono (fun ω hω => ?_)
          simp only [Set.mem_pi]
          exact fun i _ => hω i
      _ = q ^ N := by
          rw [PP, Measure.infinitePi_pi _ (fun i _ => measurableSet_le measurable_norm
            measurable_const)]
          simp [hq]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1) hle)
    bot_le

lemma unbounded_ae : ∀ᵐ ω ∂PP, ∀ k : ℕ, ∃ n, (2:ℝ) ^ k < ‖ω n‖ := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (bounded_null ((2:ℝ) ^ k) (by positivity))
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hω
  exact hω

end T1Disp

lemma T1Disp.prot_eq {E : Type*} (g : Generator E) (C : Set E) :
    protectedPermissibleSet g {A | ∃ x ∈ C, A = {x}} C = permissibleSet g C := by
  unfold protectedPermissibleSet permissibleSet cPermissibleSet
  congr 1
  ext y
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · intro h c hc; exact h {c} ⟨c, hc, rfl⟩
  · rintro h A ⟨x, hx, rfl⟩; exact h x hx

open T1Disp in
theorem solution : ¬ (∀ {d : ℕ} (hd : 1 ≤ d) (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (huls : IsULS g) (hfin : ∀ C : Set (Creation d), C.Finite → volume (g C) ≠ ⊤)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))),
    ∀ᵐ ω ∂P, ∀ 𝒜 : ℕ → Set (Set (Creation d)), (∀ n, ∀ A ∈ 𝒜 n, ∃ x, A = {x}) →
      Tendsto (fun n : ℕ => volume (protectedPermissibleSet g (𝒜 n) (corpus X n ω)) /
        volume (g (corpus X n ω))) atTop (𝓝 1)) := by
  intro h
  have hult : HasUniformLightTails (PP.map (XX 0)) := by rw [map_XX]; exact lap_ult
  have h1 := h (d := 1) le_rfl dy dy_convex dy_uls dy_fin PP XX XX_proc hult
  have h2 : ∀ᵐ ω ∂PP, False := by
    refine (h1.and unbounded_ae).mono fun ω hω => ?_
    have ht := hω.1 (fun n => {A | ∃ x ∈ corpus XX n ω, A = {x}})
      (fun n A hA => by obtain ⟨x, _, rfl⟩ := hA; exact ⟨x, rfl⟩)
    simp only [prot_eq] at ht
    exact not_tendsto ω hω.2 ht
  have h3 := ae_iff.1 h2
  simp at h3
