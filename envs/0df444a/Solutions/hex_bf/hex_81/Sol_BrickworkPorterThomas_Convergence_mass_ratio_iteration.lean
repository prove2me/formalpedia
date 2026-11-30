-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.mass_ratio_iteration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:20:09.551603+00:00
-- url     : https://prove2.me/submissions/4403766f-232b-46e6-9f35-f0b9ed1eee9d

import Theorems.hex_4b.hex_51.Thm_BrickworkPorterThomas_Convergence_two_gate_bound
open MeasureTheory BrickworkPorterThomas.Convergence
open scoped ComplexConjugate ComplexOrder ENNReal
namespace BPT_F7
instance haar_prob (ι : Type) [Fintype ι] [DecidableEq ι] : IsProbabilityMeasure (haarSU ι) :=
  ⟨Measure.haarMeasure_self⟩
instance sc_qmat2 : SecondCountableTopology (Matrix (Bits 2) (Bits 2) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Bits 2 → Bits 2 → ℂ))
instance sc_su4 : SecondCountableTopology SU4 :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance beta22_prob : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 2) :=
  ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) (by norm_num)
lemma liftGate_cont {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Continuous fun G : QMat 2 => liftGate e G := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  unfold liftGate
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
lemma tgp_cont (x₁ x₂ : Fin 2) (ρ : QMat 3) :
    Continuous fun GH : SU4 × SU4 => twoGateProb x₁ x₂ ρ GH.1 GH.2 := by
  unfold twoGateProb
  have hA : Continuous fun GH : SU4 × SU4 =>
      liftGate pair12 GH.2.val * liftGate pair23 GH.1.val :=
    ((liftGate_cont pair12).comp (continuous_subtype_val.comp continuous_snd)).matrix_mul
      ((liftGate_cont pair23).comp (continuous_subtype_val.comp continuous_fst))
  exact Complex.continuous_re.comp
    ((continuous_const.matrix_mul ((hA.matrix_mul continuous_const).matrix_mul
      hA.matrix_conjTranspose)).matrix_trace)
noncomputable def phiE (ε : ℝ) (p : ℝ) : ℝ := ((max p 0 + ε)⁻¹) ^ (3 / 2 : ℝ)
lemma phiE_cont (ε : ℝ) (hε : 0 < ε) : Continuous (phiE ε) := by
  unfold phiE
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num))
  refine Continuous.inv₀ ((continuous_id.max continuous_const).add continuous_const) ?_
  intro x; have := le_max_right x 0; linarith
lemma phiE_nonneg (ε p : ℝ) (hε : 0 < ε) : 0 ≤ phiE ε p := by
  unfold phiE
  have : 0 < max p 0 + ε := by have := le_max_right p 0; linarith
  positivity
lemma phiE_le (ε p : ℝ) (hε : 0 < ε) : phiE ε p ≤ (ε⁻¹) ^ (3 / 2 : ℝ) := by
  unfold phiE
  have h0 := le_max_right p 0
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  exact inv_anti₀ hε (by linarith)
lemma phiE_convex (ε : ℝ) (hε : 0 < ε) : ConvexOn ℝ (Set.Icc 0 1) (phiE ε) := by
  have hinv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun x : ℝ => x⁻¹ := by
    have := convexOn_zpow (𝕜 := ℝ) (-1)
    simpa only [zpow_neg_one] using this
  have himg : (fun x : ℝ => x⁻¹) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; positivity
    · intro hy; exact ⟨y⁻¹, by positivity, inv_inv y⟩
  have hg : ConvexOn ℝ ((fun x : ℝ => x⁻¹) '' Set.Ioi 0) fun y : ℝ => y ^ (3 / 2 : ℝ) := by
    rw [himg]
    exact (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).subset Set.Ioi_subset_Ici_self
      (convex_Ioi 0)
  have hmono : MonotoneOn (fun y : ℝ => y ^ (3 / 2 : ℝ)) ((fun x : ℝ => x⁻¹) '' Set.Ioi 0) := by
    rw [himg]
    intro a ha b _ hab
    exact Real.rpow_le_rpow (le_of_lt ha) hab (by norm_num)
  have hc := (hg.comp hinv hmono).translate_right ε
  have hc2 := ConvexOn.subset hc (fun x hx => show (0 : ℝ) < ε + x by linarith [hx.1])
    (convex_Icc 0 1)
  refine hc2.congr fun x hx => ?_
  simp only [Function.comp_apply, phiE, max_eq_left hx.1]
  rw [add_comm]
lemma beta_inv_moment :
    ∫⁻ b, ((ENNReal.ofReal b)⁻¹) ^ (3 / 2 : ℝ) ∂ProbabilityTheory.betaMeasure 2 2 = 8 := by
  have hbeta : ProbabilityTheory.beta 2 2 = 1 / 6 := by
    unfold ProbabilityTheory.beta
    rw [show (2 : ℝ) + 2 = (3 : ℕ) + 1 by norm_num, show (2 : ℝ) = (1 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  unfold ProbabilityTheory.betaMeasure
  have hpdf : Measurable (ProbabilityTheory.betaPDF 2 2) :=
    ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_betaPDFReal 2 2)
  have hg : Measurable fun b : ℝ => ((ENNReal.ofReal b)⁻¹) ^ (3 / 2 : ℝ) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_inv.comp ENNReal.measurable_ofReal)
  rw [lintegral_withDensity_eq_lintegral_mul _ hpdf hg]
  set f : ℝ → ℝ := fun b => 6 * (b ^ (-(1 / 2) : ℝ) - b ^ (1 / 2 : ℝ)) with hf
  have hpt : ∀ b, (ProbabilityTheory.betaPDF 2 2 * fun b => ((ENNReal.ofReal b)⁻¹) ^ (3 / 2 : ℝ)) b
      = (Set.Ioo (0 : ℝ) 1).indicator (fun b => ENNReal.ofReal (f b)) b := by
    intro b
    simp only [Pi.mul_apply]
    by_cases hb : b ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hb, ProbabilityTheory.betaPDF_of_pos_lt_one hb.1 hb.2, hbeta,
        ← ENNReal.ofReal_inv_of_pos hb.1, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hb.1.le)
        (by norm_num), ← ENNReal.ofReal_mul (by
          have : 0 < 1 - b := by linarith [hb.2]
          have := hb.1
          positivity)]
      congr 1
      have h0 := hb.1
      rw [hf]
      simp only []
      rw [Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]
      have e1 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [e1, Real.rpow_one, Real.rpow_one]
      have k1 : b * b ^ (-(3 / 2) : ℝ) = b ^ (-(1 / 2) : ℝ) := by
        have := Real.rpow_add h0 1 (-(3 / 2))
        rw [Real.rpow_one] at this; rw [← this]; norm_num
      have k2 : b * b ^ (-(1 / 2) : ℝ) = b ^ (1 / 2 : ℝ) := by
        have := Real.rpow_add h0 1 (-(1 / 2))
        rw [Real.rpow_one] at this; rw [← this]; norm_num
      calc 1 / (1 / 6) * b * (1 - b) * b ^ (-(3 / 2) : ℝ)
          = 6 * (b * b ^ (-(3 / 2) : ℝ) - b * (b * b ^ (-(3 / 2) : ℝ))) := by ring
        _ = _ := by rw [k1, k2]
    · rw [Set.indicator_of_notMem hb]
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hb
      rcases hb with hb | hb
      · rw [ProbabilityTheory.betaPDF_eq_zero_of_nonpos hb, zero_mul]
      · rw [ProbabilityTheory.betaPDF_eq_zero_of_one_le hb, zero_mul]
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_Ioo]
  have hint1 : IntervalIntegrable (fun b : ℝ => b ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint2 : IntervalIntegrable (fun b : ℝ => b ^ (1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hfi : IntervalIntegrable f volume 0 1 := (hint1.sub hint2).const_mul 6
  have hfion : IntegrableOn f (Set.Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hfi).mono_set
      Set.Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hfion]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hf,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
      integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
    norm_num
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun b hb => ?_)
    show 0 ≤ f b
    rw [hf]
    simp only []
    have h0 := hb.1
    have : b ^ (1 / 2 : ℝ) ≤ b ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h0 hb.2.le (by norm_num)
    linarith
lemma beta_ae : ∀ᵐ x ∂ProbabilityTheory.betaMeasure 2 2, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  unfold ProbabilityTheory.betaMeasure
  have hs : MeasurableSet {a : ℝ | ¬ a ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc.compl
  rw [withDensity_apply _ hs]
  apply setLIntegral_eq_zero hs
  intro x hx
  simp only [Set.mem_setOf_eq, Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with h | h
  · exact ProbabilityTheory.betaPDF_eq_zero_of_nonpos h.le
  · exact ProbabilityTheory.betaPDF_eq_zero_of_one_le h.le
lemma beta_prod_bound (ε : ℝ) (hε : 0 < ε) :
    ∫⁻ B : ℝ × ℝ, ENNReal.ofReal (phiE ε (B.1 * B.2))
      ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2)) ≤ 64 := by
  have hm : Measurable fun b : ℝ => ((ENNReal.ofReal b)⁻¹) ^ (3 / 2 : ℝ) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (measurable_inv.comp ENNReal.measurable_ofReal)
  calc ∫⁻ B : ℝ × ℝ, ENNReal.ofReal (phiE ε (B.1 * B.2))
        ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2))
      ≤ ∫⁻ B : ℝ × ℝ, ((ENNReal.ofReal B.1)⁻¹) ^ (3 / 2 : ℝ) * ((ENNReal.ofReal B.2)⁻¹) ^ (3 / 2 : ℝ)
        ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2)) := by
        refine lintegral_mono fun B => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
        by_cases h1 : 0 < B.1
        · by_cases h2 : 0 < B.2
          · rw [← ENNReal.ofReal_mul h1.le, ← ENNReal.ofReal_inv_of_pos (mul_pos h1 h2),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            unfold phiE
            rw [max_eq_left (mul_pos h1 h2).le]
            exact Real.rpow_le_rpow (by positivity)
              (inv_anti₀ (mul_pos h1 h2) (by linarith)) (by norm_num)
          · rw [ENNReal.ofReal_of_nonpos (not_lt.mp h2), mul_zero, ENNReal.inv_zero,
              ENNReal.top_rpow_of_pos (by norm_num)]
            exact le_top
        · rw [ENNReal.ofReal_of_nonpos (not_lt.mp h1), zero_mul, ENNReal.inv_zero,
            ENNReal.top_rpow_of_pos (by norm_num)]
          exact le_top
    _ = (∫⁻ b, ((ENNReal.ofReal b)⁻¹) ^ (3 / 2 : ℝ) ∂ProbabilityTheory.betaMeasure 2 2) *
          ∫⁻ b, ((ENNReal.ofReal b)⁻¹) ^ (3 / 2 : ℝ) ∂ProbabilityTheory.betaMeasure 2 2 :=
        lintegral_prod_mul hm.aemeasurable hm.aemeasurable
    _ = 64 := by rw [beta_inv_moment]; norm_num
lemma tgp_inv_moment (x₁ x₂ : Fin 2) (ρ : QMat 3) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∫⁻ GH : SU4 × SU4, ((ENNReal.ofReal (twoGateProb x₁ x₂ ρ GH.1 GH.2))⁻¹) ^ (3 / 2 : ℝ)
      ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) ≤ 64 := by
  set P : SU4 × SU4 → ℝ := fun GH => twoGateProb x₁ x₂ ρ GH.1 GH.2 with hP
  have hPc : Continuous P := tgp_cont x₁ x₂ ρ
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  set f : ℕ → SU4 × SU4 → ℝ≥0∞ := fun n GH => ENNReal.ofReal (phiE (ε n) (P GH)) with hfdef
  have hfm : ∀ n, Measurable (f n) := fun n =>
    ENNReal.measurable_ofReal.comp ((phiE_cont _ (hεpos n)).measurable.comp hPc.measurable)
  have hmono : Monotone f := by
    intro n k hnk GH
    refine ENNReal.ofReal_le_ofReal ?_
    unfold phiE
    have h0 := le_max_right (P GH) 0
    have hk : ε k ≤ ε n := by
      simp only [hε]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
    exact Real.rpow_le_rpow (by have := hεpos n; positivity)
      (inv_anti₀ (by have := hεpos k; linarith) (by linarith)) (by norm_num)
  have hpt : ∀ GH, ((ENNReal.ofReal (P GH))⁻¹) ^ (3 / 2 : ℝ) ≤ ⨆ n, f n GH := by
    intro GH
    by_cases hp : 0 < P GH
    · rw [← ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by norm_num)]
      refine le_of_tendsto' (x := Filter.atTop) (f := fun n => f n GH) ?_ (fun n => le_iSup (fun n => f n GH) n)
      refine ENNReal.tendsto_ofReal ?_
      have hc : ContinuousAt (fun e : ℝ => ((P GH + e)⁻¹) ^ (3 / 2 : ℝ)) 0 := by
        refine ContinuousAt.rpow_const ?_ (Or.inr (by norm_num))
        refine (continuousAt_const.add continuousAt_id).inv₀ ?_
        show P GH + 0 ≠ 0
        rw [add_zero]; exact hp.ne'
      have ht : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have := hc.tendsto.comp ht
      simp only [add_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, phiE, max_eq_left hp.le]
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hp), ENNReal.inv_zero,
        ENNReal.top_rpow_of_pos (by norm_num), top_le_iff]
      refine eq_top_iff.mpr ?_
      rw [← ENNReal.iSup_natCast]
      refine iSup_mono fun n => ?_
      show (n : ℝ≥0∞) ≤ ENNReal.ofReal (phiE (ε n) (P GH))
      unfold phiE
      rw [max_eq_right (not_lt.mp hp), zero_add]
      show (n : ℝ≥0∞) ≤ ENNReal.ofReal (((1 / ((n : ℝ) + 1))⁻¹) ^ (3 / 2 : ℝ))
      rw [one_div, inv_inv]
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
      calc (n : ℝ) ≤ ((n : ℝ) + 1) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  calc ∫⁻ GH, ((ENNReal.ofReal (P GH))⁻¹) ^ (3 / 2 : ℝ) ∂((haarSU (Bits 2)).prod (haarSU (Bits 2)))
      ≤ ∫⁻ GH, ⨆ n, f n GH ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) := lintegral_mono hpt
    _ = ⨆ n, ∫⁻ GH, f n GH ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) :=
        lintegral_iSup hfm hmono
    _ ≤ 64 := by
        refine iSup_le fun n => ?_
        have hen := hεpos n
        have hbd : ∀ p, ‖phiE (ε n) p‖ ≤ (ε n)⁻¹ ^ (3 / 2 : ℝ) := fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (phiE_nonneg _ _ hen)]; exact phiE_le _ _ hen
        have hi1 : Integrable (fun GH => phiE (ε n) (P GH)) ((haarSU (Bits 2)).prod (haarSU (Bits 2))) :=
          Integrable.of_bound ((phiE_cont _ hen).comp hPc).measurable.aestronglyMeasurable _
            (ae_of_all _ fun GH => hbd _)
        have hi2 : Integrable (fun B : ℝ × ℝ => phiE (ε n) (B.1 * B.2))
            ((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2)) :=
          Integrable.of_bound ((phiE_cont _ hen).comp (continuous_fst.mul continuous_snd)).measurable.aestronglyMeasurable _
            (ae_of_all _ fun GH => hbd _)
        have htg := two_gate_bound x₁ x₂ ρ hρ htr (phiE (ε n)) (phiE_convex _ hen)
          ⟨_, fun p _ => by rw [abs_of_nonneg (phiE_nonneg _ _ hen)]; exact phiE_le _ _ hen⟩
        calc ∫⁻ GH, f n GH ∂((haarSU (Bits 2)).prod (haarSU (Bits 2)))
            = ENNReal.ofReal (∫ GH, phiE (ε n) (P GH) ∂((haarSU (Bits 2)).prod (haarSU (Bits 2)))) :=
              (ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun _ => phiE_nonneg _ _ hen)).symm
          _ ≤ ENNReal.ofReal (∫ B : ℝ × ℝ, phiE (ε n) (B.1 * B.2)
              ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2))) :=
              ENNReal.ofReal_le_ofReal htg
          _ = ∫⁻ B : ℝ × ℝ, ENNReal.ofReal (phiE (ε n) (B.1 * B.2))
              ∂((ProbabilityTheory.betaMeasure 2 2).prod (ProbabilityTheory.betaMeasure 2 2)) :=
              ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ => phiE_nonneg _ _ hen)
          _ ≤ 64 := beta_prod_bound _ hen
end BPT_F7
namespace BPT_F7
open BrickworkPorterThomas.Convergence
def Agree {N : ℕ} (e : Fin 2 ↪ Fin N) (x y : Bits N) : Prop := ∀ q, q ∉ Set.range e → x q = y q
lemma mem_range_two {N : ℕ} (e : Fin 2 ↪ Fin N) (q : Fin N) :
    q ∈ Set.range e ↔ q = e 0 ∨ q = e 1 := by
  constructor
  · rintro ⟨a, rfl⟩; fin_cases a <;> simp
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
lemma liftGate_eq {N : ℕ} (e : Fin 2 ↪ Fin N) (G : QMat 2) (x y : Bits N) :
    liftGate e G x y = @ite _ (Agree e x y) (Classical.propDecidable _) (G (x ∘ e) (y ∘ e)) 0 := by
  unfold liftGate Agree; split_ifs <;> rfl
lemma lift_mul_lift_apply {N : ℕ} (e f : Fin 2 ↪ Fin N) (hef : ∀ a b, e a ≠ f b)
    (G H : QMat 2) (x y : Bits N) :
    (liftGate e G * liftGate f H) x y =
      @ite _ (∀ q, q ∉ Set.range e → q ∉ Set.range f → x q = y q) (Classical.propDecidable _)
        (G (x ∘ e) (y ∘ e) * H (x ∘ f) (y ∘ f)) 0 := by
  classical
  have hfe : ∀ b, f b ∉ Set.range e := by
    rintro b ⟨a, ha⟩; exact hef a b ha
  have hef' : ∀ a, e a ∉ Set.range f := by
    rintro a ⟨b, hb⟩; exact hef a b hb.symm
  let z1 : Bits N := fun q => if q ∈ Set.range e then y q else x q
  have hz1e : z1 ∘ e = y ∘ e := by funext a; simp only [z1, Function.comp_apply, Set.mem_range_self, if_true]
  have hz1f : z1 ∘ f = x ∘ f := by funext b; simp only [z1, Function.comp_apply, if_neg (hfe b)]
  rw [Matrix.mul_apply, Finset.sum_eq_single z1]
  · simp only [liftGate_eq, hz1e, hz1f]
    have hA : Agree e x z1 := fun q hq => by simp only [z1, if_neg hq]
    rw [if_pos hA]
    by_cases hC : ∀ q, q ∉ Set.range e → q ∉ Set.range f → x q = y q
    · have hB : Agree f z1 y := by
        intro q hq
        by_cases hqe : q ∈ Set.range e
        · simp only [z1, if_pos hqe]
        · simp only [z1, if_neg hqe]; exact hC q hqe hq
      rw [if_pos hB, if_pos hC]
    · have hB : ¬ Agree f z1 y := by
        intro hB; apply hC; intro q hqe hqf
        have := hB q hqf; simp only [z1, if_neg hqe] at this; exact this
      rw [if_neg hB, if_neg hC]; simp
  · intro z _ hz
    simp only [liftGate_eq]
    by_cases h1 : Agree e x z
    · by_cases h2 : Agree f z y
      · exfalso; apply hz; funext q
        by_cases hqe : q ∈ Set.range e
        · have hqf : q ∉ Set.range f := by
            obtain ⟨a, rfl⟩ := hqe; exact hef' a
          simp only [z1, if_pos hqe]; exact h2 q hqf
        · simp only [z1, if_neg hqe]; exact (h1 q hqe).symm
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp
  · intro h; exact absurd (Finset.mem_univ _) h
lemma liftGate_comm {N : ℕ} (e f : Fin 2 ↪ Fin N) (hef : ∀ a b, e a ≠ f b) (G H : QMat 2) :
    liftGate e G * liftGate f H = liftGate f H * liftGate e G := by
  classical
  ext x y
  rw [lift_mul_lift_apply e f hef, lift_mul_lift_apply f e (fun a b h => hef b a h.symm)]
  by_cases hC : ∀ q, q ∉ Set.range e → q ∉ Set.range f → x q = y q
  · have hC' : ∀ q, q ∉ Set.range f → q ∉ Set.range e → x q = y q := fun q h1 h2 => hC q h2 h1
    rw [if_pos hC, if_pos hC', mul_comm]
  · have hC' : ¬ ∀ q, q ∉ Set.range f → q ∉ Set.range e → x q = y q :=
      fun h => hC fun q h1 h2 => h q h2 h1
    rw [if_neg hC, if_neg hC']
def ins {N : ℕ} (e : Fin 2 ↪ Fin N) (w : Bits 2) (x : Bits N) : Bits N :=
  fun q => if q = e 0 then w 0 else if q = e 1 then w 1 else x q
lemma ins_comp {N : ℕ} (e : Fin 2 ↪ Fin N) (w : Bits 2) (x : Bits N) : ins e w x ∘ e = w := by
  funext a; fin_cases a
  · simp [ins]
  · have : e 1 ≠ e 0 := fun h => by simpa using e.injective h
    simp [ins, this]
lemma agree_ins {N : ℕ} (e : Fin 2 ↪ Fin N) (w : Bits 2) (x : Bits N) : Agree e x (ins e w x) := by
  intro q hq
  rw [mem_range_two] at hq; push Not at hq
  simp [ins, hq.1, hq.2]
lemma ins_of_agree {N : ℕ} (e : Fin 2 ↪ Fin N) (x z : Bits N) (h : Agree e x z) :
    ins e (z ∘ e) x = z := by
  funext q
  by_cases h0 : q = e 0
  · subst h0; simp [ins]
  by_cases h1 : q = e 1
  · subst h1; simp [ins, h0]
  · have hq : q ∉ Set.range e := by rw [mem_range_two]; tauto
    simp [ins, h0, h1, h q hq]
lemma agree_trans {N : ℕ} (e : Fin 2 ↪ Fin N) {x y z : Bits N} (h1 : Agree e x y) (h2 : Agree e y z) :
    Agree e x z := fun q hq => (h1 q hq).trans (h2 q hq)
lemma agree_symm {N : ℕ} (e : Fin 2 ↪ Fin N) {x y : Bits N} (h1 : Agree e x y) : Agree e y x :=
  fun q hq => (h1 q hq).symm
open Classical in
lemma sum_agree {N : ℕ} (e : Fin 2 ↪ Fin N) (x : Bits N) (φ : Bits 2 → ℂ) :
    ∑ z ∈ Finset.univ.filter (fun z => Agree e x z), φ (z ∘ e) = ∑ w, φ w := by
  apply Finset.sum_nbij' (fun z => z ∘ e) (fun w => ins e w x)
  · intro z _; exact Finset.mem_univ _
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq]
    exact agree_ins e w x
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq] at hz
    exact ins_of_agree e x z hz
  · intro w _; exact ins_comp e w x
  · intro z _; rfl
lemma liftGate_mul {N : ℕ} (e : Fin 2 ↪ Fin N) (G H : QMat 2) :
    liftGate e G * liftGate e H = liftGate e (G * H) := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : Agree e x y
  · rw [liftGate_eq e (G * H), if_pos hxy, Matrix.mul_apply]
    rw [← sum_agree e x (fun w => G (x ∘ e) w * H w (y ∘ e))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [liftGate_eq]
    by_cases hz : Agree e x z
    · rw [if_pos hz, if_pos (agree_trans e (agree_symm e hz) hxy), if_pos hz]
    · rw [if_neg hz, if_neg hz]; simp
  · rw [liftGate_eq e (G * H), if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [liftGate_eq]
    by_cases hz : Agree e x z
    · have : ¬ Agree e z y := fun h => hxy (agree_trans e hz h)
      rw [if_neg this]; simp
    · rw [if_neg hz]; simp
lemma liftGate_one {N : ℕ} (e : Fin 2 ↪ Fin N) : liftGate e (1 : QMat 2) = 1 := by
  classical
  ext x y
  rw [liftGate_eq]
  by_cases hxy : x = y
  · subst hxy; simp [Agree]
  · rw [Matrix.one_apply_ne hxy]
    by_cases h : Agree e x y
    · rw [if_pos h]
      have : x ∘ e ≠ y ∘ e := by
        intro h2; apply hxy; funext q
        by_cases hq : q ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hq; exact congrFun h2 a
        · exact h q hq
      exact Matrix.one_apply_ne this
    · rw [if_neg h]
lemma liftGate_conjTranspose {N : ℕ} (e : Fin 2 ↪ Fin N) (G : QMat 2) :
    (liftGate e G).conjTranspose = liftGate e G.conjTranspose := by
  classical
  ext x y
  rw [Matrix.conjTranspose_apply, liftGate_eq, liftGate_eq]
  by_cases h : Agree e x y
  · rw [if_pos (agree_symm e h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (agree_symm e h')), if_neg h]; simp
lemma liftGate_unitary {N : ℕ} (e : Fin 2 ↪ Fin N) (G : SU4) :
    (liftGate e G.val).conjTranspose * liftGate e G.val = 1 := by
  rw [liftGate_conjTranspose, liftGate_mul]
  have : (G.val).conjTranspose * G.val = 1 := by
    have := (Matrix.mem_specialUnitaryGroup_iff.mp G.2).1
    exact Matrix.mem_unitaryGroup_iff'.mp this
  rw [this, liftGate_one]
lemma continuous_liftGate {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Continuous fun G : QMat 2 => liftGate e G := by
  classical
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [liftGate_eq]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
lemma sum_normSq_eq {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ((∑ y, ‖c y‖ ^ 2 : ℝ) : ℂ) = dotProduct (star c) c := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
lemma isometry_sum {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.conjTranspose * A = 1) (w : ι → ℂ) :
    ∑ y, ‖(Matrix.mulVec A w) y‖ ^ 2 = ∑ y, ‖w y‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [sum_normSq_eq, sum_normSq_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
lemma mass_invariant {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.conjTranspose * A = 1) (T : Finset ι)
    (hT : ∀ y z, A y z ≠ 0 → (y ∈ T ↔ z ∈ T)) (v : ι → ℂ) :
    ∑ y ∈ T, ‖(Matrix.mulVec A v) y‖ ^ 2 = ∑ y ∈ T, ‖v y‖ ^ 2 := by
  classical
  let w : ι → ℂ := fun z => if z ∈ T then v z else 0
  have h1 : ∀ y ∈ T, (Matrix.mulVec A v) y = (Matrix.mulVec A w) y := by
    intro y hy
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ T
    · simp [w, hz]
    · by_cases hA0 : A y z = 0
      · simp [hA0]
      · exact absurd ((hT y z hA0).mp hy) hz
  have h2 : ∀ y, y ∉ T → (Matrix.mulVec A w) y = 0 := by
    intro y hy
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z ∈ T
    · by_cases hA0 : A y z = 0
      · simp [hA0]
      · exact absurd ((hT y z hA0).mpr hz) hy
    · simp [w, hz]
  have h3 : ∑ y ∈ T, ‖(Matrix.mulVec A v) y‖ ^ 2 = ∑ y, ‖(Matrix.mulVec A w) y‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun y hy => by rw [h1 y hy]
    · intro y _ hy; rw [h2 y hy]; simp
  rw [h3, isometry_sum A hA w, ← Finset.sum_subset (Finset.subset_univ T)]
  · exact Finset.sum_congr rfl fun y hy => by simp [w, hy]
  · intro y _ hy; simp [w, hy]
lemma two_mul_mod (M p : ℕ) (hp : p < M) :
    (2 * p + 2) % (2 * M) = if 2 * p + 2 < 2 * M then 2 * p + 2 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : 2 * p + 2 = 2 * M := by omega
    rw [this, Nat.mod_self]
lemma bp_val (M l : ℕ) (p : Fin M) (a : Fin 2) :
    (ShallowShadows.ShadowNorm.brickPair M l p a).val =
      if l % 2 = 0 then 2 * p.val + a.val
      else if a = 0 then 2 * p.val + 1 else (2 * p.val + 2) % (2 * M) := by
  unfold ShallowShadows.ShadowNorm.brickPair
  split_ifs with h1 h2 <;> fin_cases a <;> first | rfl | simp_all
lemma brickPair_disjoint (M l : ℕ) (p q : Fin M) (hpq : p ≠ q) (a b : Fin 2) :
    ShallowShadows.ShadowNorm.brickPair M l p a ≠ ShallowShadows.ShadowNorm.brickPair M l q b := by
  have hp := p.isLt; have hq := q.isLt
  have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  intro h
  have h2 := congrArg Fin.val h
  rw [bp_val, bp_val, two_mul_mod M _ hp, two_mul_mod M _ hq] at h2
  have ha := a.isLt; have hb := b.isLt
  fin_cases a <;> fin_cases b <;> simp at h2 <;> split_ifs at h2 <;> omega
lemma layer_split_list {K : ℕ} {α : Type} [DecidableEq α] (F F' : α → QMat K) (p : α) :
    ∀ L : List α, L.Nodup → p ∈ L → (∀ q ∈ L, q ≠ p → F' q = F q) → F' p = 1 →
      (∀ q ∈ L, q ≠ p → Commute (F p) (F q)) →
      (L.map F).prod = F p * (L.map F').prod
  | [], _, hp, _, _, _ => by simp at hp
  | a :: L, hnd, hp, hF', hF'p, hc => by
    rw [List.nodup_cons] at hnd
    by_cases ha : a = p
    · subst ha
      have : L.map F' = L.map F := List.map_congr_left fun q hq =>
        hF' q (List.mem_cons_of_mem _ hq) (fun h => hnd.1 (h ▸ hq))
      simp [this, hF'p]
    · have hpL : p ∈ L := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := layer_split_list F F' p L hnd.2 hpL (fun q hq hqp => hF' q (List.mem_cons_of_mem _ hq) hqp)
        hF'p (fun q hq hqp => hc q (List.mem_cons_of_mem _ hq) hqp)
      simp only [List.map_cons, List.prod_cons]
      rw [ih, hF' a List.mem_cons_self ha, ← mul_assoc, ← mul_assoc,
        (hc a List.mem_cons_self ha).eq]
abbrev bp (M l : ℕ) (p : Fin M) : Fin 2 ↪ Fin (2 * M) := ShallowShadows.ShadowNorm.brickPair M l p
lemma layer_split (M l : ℕ) (g g' : Fin M → SU4) (p : Fin M)
    (hg' : ∀ q, q ≠ p → g' q = g q) (hp : g' p = 1) :
    layerMat M l g = liftGate (bp M l p) (g p).val * layerMat M l g' := by
  unfold layerMat
  apply layer_split_list (fun q => liftGate (bp M l q) (g q).val)
    (fun q => liftGate (bp M l q) (g' q).val) p
  · exact List.nodup_finRange M
  · exact List.mem_finRange p
  · intro q _ hq; simp only [hg' q hq]
  · simp only [hp, OneMemClass.coe_one, liftGate_one]
  · intro q _ hq; exact liftGate_comm _ _ (brickPair_disjoint M l p q (Ne.symm hq)) _ _
lemma circuit_succ (M l : ℕ) (g : Gates M (l + 1)) :
    circuitMat M (l + 1) g = layerMat M l (g (Fin.last l)) * circuitMat M l (fun j => g j.castSucc) := by
  unfold circuitMat
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp only [List.foldl_cons, List.foldl_nil, Fin.val_last, Fin.coe_castSucc]
lemma circuit_decomp (M l : ℕ) (g : Gates M (l + 1)) (p : Fin M) :
    circuitMat M (l + 1) g = liftGate (bp M l p) (g (Fin.last l) p).val * restCircuit g p := by
  unfold restCircuit
  have hpre : (fun j : Fin l => removeFinal g p j.castSucc) = (fun j => g j.castSucc) := by
    funext j q
    have := Fin.castSucc_ne_last j
    simp [removeFinal, this]
  rw [circuit_succ, circuit_succ, hpre,
    layer_split M l (g (Fin.last l)) (removeFinal g p (Fin.last l)) p, mul_assoc]
  · intro q hq; simp [removeFinal, hq]
  · simp [removeFinal]
lemma mem_finalPair (M l : ℕ) (p : Fin M) (a : Fin 2) : bp M l p a ∈ finalPair M l p := by
  unfold finalPair; exact Finset.mem_map_of_mem _ (Finset.mem_univ a)
open Classical in
lemma mass_rest (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M))
    (hS : finalPair M l p ⊆ S) (g : Gates M (l + 1)) :
    ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖circuitMat M (l + 1) g y (zeroBits (2 * M))‖ ^ 2 =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖restCircuit g p y (zeroBits (2 * M))‖ ^ 2 := by
  rw [circuit_decomp M l g p]
  have h := mass_invariant (liftGate (bp M l p) (g (Fin.last l) p).val)
    (liftGate_unitary _ _) (Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q))
    ?_ (fun z => restCircuit g p z (zeroBits (2 * M)))
  · simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  · intro y z hyz
    rw [liftGate_eq] at hyz
    by_cases hag : Agree (bp M l p) y z
    · have key : ∀ q, q ∉ S → y q = z q := by
        intro q hq
        apply hag q
        rintro ⟨a, rfl⟩
        exact hq (hS (mem_finalPair M l p a))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h q hq; rw [← key q hq]; exact h q hq
      · intro h q hq; rw [key q hq]; exact h q hq
    · rw [if_neg hag] at hyz; exact absurd rfl hyz
open Classical in
lemma marginal_eq_filter (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M))
    (g : Gates M (l + 1)) :
    marginalMass p S x g =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖restCircuit g p y (zeroBits (2 * M))‖ ^ 2 := by
  unfold marginalMass
  apply Finset.sum_nbij' (fun z => glue S z x) (fun y => fun q => y q.val)
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro q hq; simp [glue, hq]
  · intro y _; exact Finset.mem_univ _
  · intro z _; funext q; simp [glue, q.2]
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.mem_filter] at hy
    funext q
    by_cases hq : q ∈ S
    · simp [glue, hq]
    · simp [glue, hq, hy q hq]
  · intro z _; rfl
open Classical in
theorem marg_eq (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M)))
    (x : Bits (2 * M)) (hS : finalPair M l p ⊆ S) (g : Gates M (l + 1)) :
    marginalMass p S x g =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖circuitMat M (l + 1) g y (zeroBits (2 * M))‖ ^ 2 := by
  rw [marginal_eq_filter, mass_rest M l p S x hS g]
end BPT_F7
namespace BPT_F7
open Classical in
noncomputable def msS {N : ℕ} (S : Finset (Fin N)) (x : Bits N) (v : Bits N → ℂ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Bits N => ∀ q, q ∉ S → y q = x q), ‖v y‖ ^ 2
lemma msS_inv {N : ℕ} (S : Finset (Fin N)) (x : Bits N) (e : Fin 2 ↪ Fin N) (U : SU4)
    (he : ∀ a, e a ∈ S) (v : Bits N → ℂ) :
    msS S x ((liftGate e U.val).mulVec v) = msS S x v := by
  classical
  unfold msS
  refine mass_invariant (liftGate e U.val) (liftGate_unitary e U) _ ?_ v
  intro y z hyz
  rw [liftGate_eq] at hyz
  by_cases hag : Agree e y z
  · have key : ∀ q, q ∉ S → y q = z q := by
      intro q hq; apply hag q; rintro ⟨a, rfl⟩; exact hq (he a)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h q hq; rw [← key q hq]; exact h q hq
    · intro h q hq; rw [key q hq]; exact h q hq
  · rw [if_neg hag] at hyz; exact absurd rfl hyz
lemma msS_layer_drop {M : ℕ} (S : Finset (Fin (2 * M))) (x : Bits (2 * M)) (j : ℕ)
    (h : Fin M → SU4) (A : Finset (Fin M)) (hA : ∀ q ∈ A, ∀ a, bp M j q a ∈ S)
    (v : Bits (2 * M) → ℂ) :
    msS S x ((layerMat M j h).mulVec v) =
      msS S x ((layerMat M j (fun q => if q ∈ A then 1 else h q)).mulVec v) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [ih (fun q hq => hA q (Finset.mem_insert_of_mem hq))]
    rw [layer_split M j (fun q => if q ∈ A then 1 else h q)
      (fun q => if q ∈ insert a A then 1 else h q) a ?_ ?_]
    · rw [← Matrix.mulVec_mulVec, msS_inv S x _ _ (hA a (Finset.mem_insert_self a A))]
    · intro q hq; simp [Finset.mem_insert, hq]
    · simp
lemma layer_comm {M : ℕ} (j j' : ℕ) (h : Fin M → SU4) (q' : Fin M) (U : QMat 2)
    (hd : ∀ q, h q ≠ 1 → ∀ a b, bp M j q a ≠ bp M j' q' b) :
    Commute (layerMat M j h) (liftGate (bp M j' q') U) := by
  unfold layerMat
  apply Commute.list_prod_left
  intro A hA
  rw [List.mem_map] at hA
  obtain ⟨q, -, rfl⟩ := hA
  by_cases hq : h q = 1
  · rw [hq]; simp only [OneMemClass.coe_one, liftGate_one]; exact Commute.one_left _
  · exact liftGate_comm _ _ (hd q hq) _ _
lemma rest_decomp (M l0 : ℕ) (g : Gates M (l0 + 2)) (p : Fin M) :
    restCircuit g p = layerMat M (l0 + 1) (removeFinal g p (Fin.last (l0 + 1))) *
      (layerMat M l0 (g (Fin.last l0).castSucc) *
        circuitMat M l0 (fun j => g j.castSucc.castSucc)) := by
  unfold restCircuit
  rw [circuit_succ, circuit_succ]
  have e1 : removeFinal g p (Fin.last l0).castSucc = g (Fin.last l0).castSucc := by
    funext q
    have : (Fin.last l0).castSucc ≠ Fin.last (l0 + 1) := Fin.castSucc_ne_last _
    simp [removeFinal, this]
  have e2 : (fun j : Fin l0 => removeFinal g p j.castSucc.castSucc) =
      fun j => g j.castSucc.castSucc := by
    funext j q
    have : j.castSucc.castSucc ≠ Fin.last (l0 + 1) := Fin.castSucc_ne_last _
    simp [removeFinal, this]
  simp only [e1, e2]
lemma col_mul {N : ℕ} (A B : QMat N) (z : Bits N) :
    (fun y => (A * B) y z) = A.mulVec (fun y => B y z) := by
  funext y; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
lemma marginal_msS (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M))
    (g : Gates M (l + 1)) :
    marginalMass p S x g = msS S x (fun y => restCircuit g p y (zeroBits (2 * M))) := by
  rw [marginal_eq_filter]; rfl
abbrev inA (M l0 : ℕ) (S : Finset (Fin (2 * M))) (q : Fin M) : Prop :=
  ∀ a, bp M (l0 + 1) q a ∈ S
noncomputable def hLf (M l0 : ℕ) (S : Finset (Fin (2 * M))) (qH : Fin M) (g : Gates M (l0 + 2)) :
    Fin M → SU4 :=
  fun q => if inA M l0 S q ∨ q = qH then 1 else g (Fin.last (l0 + 1)) q
noncomputable def omg (M l0 : ℕ) (S : Finset (Fin (2 * M))) (qH qG : Fin M)
    (g : Gates M (l0 + 2)) : Bits (2 * M) → ℂ :=
  (layerMat M (l0 + 1) (hLf M l0 S qH g)).mulVec
    ((layerMat M l0 (Function.update (g (Fin.last l0).castSucc) qG 1)).mulVec
      (fun y => circuitMat M l0 (fun j => g j.castSucc.castSucc) y (zeroBits (2 * M))))
section struct
variable (M l0 : ℕ) (p : Fin M) (x : Bits (2 * M)) (S S' : Finset (Fin (2 * M))) (qH qG : Fin M)
lemma omg_indep (g g' : Gates M (l0 + 2))
    (hgg : ∀ j q, ¬ (j = Fin.last (l0 + 1) ∧ q = qH) → ¬ (j = (Fin.last l0).castSucc ∧ q = qG) →
      g j q = g' j q) :
    omg M l0 S qH qG g = omg M l0 S qH qG g' := by
  have hne : (Fin.last l0).castSucc ≠ Fin.last (l0 + 1) := Fin.castSucc_ne_last _
  have e1 : hLf M l0 S qH g = hLf M l0 S qH g' := by
    funext q
    unfold hLf
    split_ifs with h
    · rfl
    · push Not at h
      exact hgg _ _ (fun h' => h.2 h'.2) (fun h' => hne h'.1.symm)
  have e2 : Function.update (g (Fin.last l0).castSucc) qG 1 =
      Function.update (g' (Fin.last l0).castSucc) qG 1 := by
    funext q
    by_cases hq : q = qG
    · subst hq; simp
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]
      exact hgg _ _ (fun h' => hne h'.1) (fun h' => hq h'.2)
  have e3 : (fun j : Fin l0 => g j.castSucc.castSucc) = fun j => g' j.castSucc.castSucc := by
    funext j q
    exact hgg _ _ (fun h' => Fin.castSucc_ne_last _ h'.1)
      (fun h' => by
        have := congrArg Fin.val h'.1
        simp at this
        omega)
  unfold omg
  rw [e1, e2, e3]
variable (hpA : inA M l0 S p) (hqH : ¬ inA M l0 S qH)
  (hdisj : ∀ q, ¬ inA M l0 S q → q ≠ qH → ∀ a b, bp M (l0 + 1) q a ≠ bp M l0 qG b)
include hdisj in
lemma hL_comm (g : Gates M (l0 + 2)) (U : QMat 2) :
    Commute (layerMat M (l0 + 1) (hLf M l0 S qH g)) (liftGate (bp M l0 qG) U) := by
  apply layer_comm
  intro q hq
  unfold hLf at hq
  split_ifs at hq with h
  · exact absurd rfl hq
  · push Not at h
    exact hdisj q h.1 h.2
include hpA hqH in
lemma drop_fun (g : Gates M (l0 + 2)) :
    (fun q => if inA M l0 S q ∨ q = qH then 1 else removeFinal g p (Fin.last (l0 + 1)) q) =
      hLf M l0 S qH g := by
  classical
  funext q
  unfold hLf
  split_ifs with h
  · rfl
  · push Not at h
    have : q ≠ p := fun e => h.1 (e ▸ hpA)
    simp [removeFinal, this]
include hpA hqH hdisj in
lemma mass_big (T : Finset (Fin (2 * M))) (hSS : S ⊆ T) (hH : ∀ a, bp M (l0 + 1) qH a ∈ T)
    (hG : ∀ a, bp M l0 qG a ∈ T) (g : Gates M (l0 + 2)) :
    marginalMass p T x g = msS T x (omg M l0 S qH qG g) := by
  classical
  rw [marginal_msS, rest_decomp, col_mul, col_mul]
  set A : Finset (Fin M) := Finset.univ.filter fun q => inA M l0 S q ∨ q = qH with hA
  rw [msS_layer_drop T x (l0 + 1) _ A (by
    intro q hq a
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with hq | rfl
    · exact hSS (hq a)
    · exact hH a)]
  have hfun : (fun q => if q ∈ A then 1 else removeFinal g p (Fin.last (l0 + 1)) q) =
      hLf M l0 S qH g := by
    rw [← drop_fun M l0 p S qH hpA hqH g]
    funext q
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfun, layer_split M l0 (g (Fin.last l0).castSucc)
    (Function.update (g (Fin.last l0).castSucc) qG 1) qG
    (fun q hq => Function.update_of_ne hq _ _) (by simp)]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := layerMat M (l0 + 1) _),
    (hL_comm M l0 S qH qG hdisj g _).eq, ← Matrix.mulVec_mulVec,
    msS_inv T x _ _ hG]
  rfl
include hpA hqH hdisj in
lemma mass_small (g : Gates M (l0 + 2)) :
    marginalMass p S x g = msS S x
      ((liftGate (bp M (l0 + 1) qH) (g (Fin.last (l0 + 1)) qH).val).mulVec
        ((liftGate (bp M l0 qG) (g (Fin.last l0).castSucc qG).val).mulVec
          (omg M l0 S qH qG g))) := by
  classical
  rw [marginal_msS, rest_decomp, col_mul, col_mul]
  set A : Finset (Fin M) := Finset.univ.filter fun q => inA M l0 S q with hA
  rw [msS_layer_drop S x (l0 + 1) _ A (by
    intro q hq a
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hq a)]
  have hqp : qH ≠ p := fun e => hqH (e ▸ hpA)
  rw [layer_split M (l0 + 1) _ (hLf M l0 S qH g) qH ?_ ?_]
  rotate_left
  · intro q hq
    rw [← drop_fun M l0 p S qH hpA hqH g]
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, hq, or_false]
  · simp [hLf]
  rw [layer_split M l0 (g (Fin.last l0).castSucc)
    (Function.update (g (Fin.last l0).castSucc) qG 1) qG
    (fun q hq => Function.update_of_ne hq _ _) (by simp)]
  have hgate : (if qH ∈ A then (1 : SU4) else removeFinal g p (Fin.last (l0 + 1)) qH) =
      g (Fin.last (l0 + 1)) qH := by
    have : qH ∉ A := by
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]; exact hqH
    rw [if_neg this]
    simp [removeFinal, hqp]
  rw [hgate]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := layerMat M (l0 + 1) _),
    (hL_comm M l0 S qH qG hdisj g _).eq, ← Matrix.mulVec_mulVec]
  rfl
end struct
end BPT_F7
namespace BPT_F7
noncomputable def nrm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ a, ‖v a‖ ^ 2
lemma nrm_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ nrm v :=
  Finset.sum_nonneg fun _ _ => by positivity
lemma nrm_smul {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : nrm (c • v) = ‖c‖ ^ 2 * nrm v := by
  simp only [nrm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
noncomputable def Pun (x₁ x₂ : Fin 2) (ψ : Bits 3 → ℂ) (G H : QMat 2) : ℝ :=
  ∑ y : Bits 3, if y 0 = x₁ ∧ y 1 = x₂ then
    ‖((liftGate pair12 H * liftGate pair23 G).mulVec ψ) y‖ ^ 2 else 0
lemma Pun_smul (x₁ x₂ : Fin 2) (c : ℂ) (u : Bits 3 → ℂ) (G H : QMat 2) :
    Pun x₁ x₂ (c • u) G H = ‖c‖ ^ 2 * Pun x₁ x₂ u G H := by
  simp only [Pun, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Finset.mul_sum, mul_ite, mul_zero]
lemma Pun_nonneg (x₁ x₂ : Fin 2) (u : Bits 3 → ℂ) (G H : QMat 2) : 0 ≤ Pun x₁ x₂ u G H :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
lemma tgp_one (x₁ x₂ : Fin 2) (u : Bits 3 → ℂ) (G H : SU4) :
    twoGateProb x₁ x₂ (Matrix.vecMulVec u (star u)) G H = Pun x₁ x₂ u G.val H.val := by
  unfold twoGateProb Pun
  simp only []
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  generalize (liftGate pair12 H.val * liftGate pair23 G.val).mulVec u = a
  simp only [Matrix.trace, Matrix.diag, projX12, Matrix.diagonal_mul, Matrix.vecMulVec_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y 0 = x₁ ∧ y 1 = x₂
  · rw [if_pos h, if_pos h, one_mul, Pi.star_apply]
    rw [show star (a y) = (starRingEnd ℂ) (a y) from rfl, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · rw [if_neg h, if_neg h, zero_mul, Complex.zero_re]
lemma tgp_sumF (x₁ x₂ : Fin 2) {ι : Type} (s : Finset ι) (v : ι → Bits 3 → ℂ) (G H : SU4) :
    twoGateProb x₁ x₂ (∑ i ∈ s, Matrix.vecMulVec (v i) (star (v i))) G H =
      ∑ i ∈ s, Pun x₁ x₂ (v i) G.val H.val := by
  rw [← Finset.sum_congr rfl fun i _ => tgp_one x₁ x₂ (v i) G H]
  unfold twoGateProb
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
lemma trace_vmv (u : Bits 3 → ℂ) : Matrix.trace (Matrix.vecMulVec u (star u)) = (nrm u : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, nrm, Pi.star_apply,
    Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show star (u y) = (starRingEnd ℂ) (u y) from rfl, Complex.mul_conj']
section three
variable {N : ℕ} (q1 q2 q3 : Fin N)
def set3 (y : Bits N) (c : Bits 3) : Bits N :=
  fun q => if q = q1 then c 0 else if q = q2 then c 1 else if q = q3 then c 2 else y q
lemma liftGate_apply (e : Fin 2 ↪ Fin N) (U : QMat 2) (v : Bits N → ℂ) (y : Bits N) :
    (liftGate e U).mulVec v y = ∑ w, U (y ∘ e) w * v (ins e w y) := by
  classical
  have h1 : (liftGate e U).mulVec v y = ∑ z ∈ Finset.univ.filter (fun z => Agree e y z),
      U (y ∘ e) (z ∘ e) * v (ins e (z ∘ e) y) := by
    rw [Finset.sum_filter]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [liftGate_eq]
    by_cases h : Agree e y z
    · rw [if_pos h, if_pos h, ins_of_agree e y z h]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [h1]
  exact sum_agree e y (fun w => U (y ∘ e) w * v (ins e w y))
lemma p12_0 : pair12 0 = 0 := rfl
lemma p12_1 : pair12 1 = 1 := rfl
lemma p23_0 : pair23 0 = 1 := rfl
lemma p23_1 : pair23 1 = 2 := rfl
variable (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
  (eH eG : Fin 2 ↪ Fin N) (hH0 : eH 0 = q1) (hH1 : eH 1 = q2) (hG0 : eG 0 = q2) (hG1 : eG 1 = q3)
include h12 hH0 hH1 in
lemma tr1 (y : Bits N) (c : Bits 3) : set3 q1 q2 q3 y c ∘ eH = c ∘ pair12 := by
  funext a; fin_cases a
  · simp [set3, hH0, p12_0]
  · simp [set3, hH1, p12_1, h12.symm]
include h12 h13 h23 hH0 hH1 in
lemma tr2 (y : Bits N) (c : Bits 3) (w : Bits 2) :
    ins eH w (set3 q1 q2 q3 y c) = set3 q1 q2 q3 y (ins pair12 w c) := by
  funext q
  have i0 : ins pair12 w c 0 = w 0 := by simp [ins, p12_0]
  have i1 : ins pair12 w c 1 = w 1 := by simp [ins, p12_0, p12_1]
  have i2 : ins pair12 w c 2 = c 2 := by simp [ins, p12_0, p12_1]
  show (if q = eH 0 then w 0 else if q = eH 1 then w 1 else set3 q1 q2 q3 y c q) =
    set3 q1 q2 q3 y (ins pair12 w c) q
  rw [hH0, hH1]
  unfold set3
  by_cases a1 : q = q1
  · rw [if_pos a1, if_pos a1, i0]
  · by_cases a2 : q = q2
    · rw [if_neg a1, if_pos a2, if_neg a1, if_pos a2, i1]
    · rw [if_neg a1, if_neg a2, if_neg a1, if_neg a2, if_neg a1, if_neg a2]
      by_cases a3 : q = q3
      · rw [if_pos a3, if_pos a3, i2]
      · rw [if_neg a3, if_neg a3]
include h23 hG0 hG1 in
lemma tr3 (y : Bits N) (c : Bits 3) (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) :
    set3 q1 q2 q3 y c ∘ eG = c ∘ pair23 := by
  funext a; fin_cases a
  · simp [set3, hG0, p23_0, h12.symm]
  · simp [set3, hG1, p23_1, h13.symm, h23.symm]
include h12 h13 h23 hG0 hG1 in
lemma tr4 (y : Bits N) (c : Bits 3) (w : Bits 2) :
    ins eG w (set3 q1 q2 q3 y c) = set3 q1 q2 q3 y (ins pair23 w c) := by
  funext q
  have i0 : ins pair23 w c 0 = c 0 := by simp [ins, p23_0, p23_1]
  have i1 : ins pair23 w c 1 = w 0 := by simp [ins, p23_0]
  have i2 : ins pair23 w c 2 = w 1 := by simp [ins, p23_0, p23_1]
  show (if q = eG 0 then w 0 else if q = eG 1 then w 1 else set3 q1 q2 q3 y c q) =
    set3 q1 q2 q3 y (ins pair23 w c) q
  rw [hG0, hG1]
  unfold set3
  by_cases a1 : q = q1
  · subst a1
    rw [if_neg h12, if_neg h13, if_pos rfl, if_pos rfl, i0]
  · by_cases a2 : q = q2
    · subst a2
      rw [if_pos rfl, if_neg a1, if_pos rfl, i1]
    · by_cases a3 : q = q3
      · subst a3
        rw [if_neg a2, if_pos rfl, if_neg a1, if_neg a2, if_pos rfl, i2]
      · rw [if_neg a2, if_neg a3, if_neg a1, if_neg a2, if_neg a3, if_neg a1, if_neg a2, if_neg a3]
include h12 h13 h23 hH0 hH1 hG0 hG1 in
lemma three_apply (H G : QMat 2) (ω : Bits N → ℂ) (y0 : Bits N) (c : Bits 3) :
    (liftGate eH H).mulVec ((liftGate eG G).mulVec ω) (set3 q1 q2 q3 y0 c) =
      ((liftGate pair12 H * liftGate pair23 G).mulVec (fun c' => ω (set3 q1 q2 q3 y0 c'))) c := by
  rw [← Matrix.mulVec_mulVec, liftGate_apply, liftGate_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [tr1 q1 q2 q3 h12 eH hH0 hH1, tr2 q1 q2 q3 h12 h13 h23 eH hH0 hH1, liftGate_apply,
    liftGate_apply]
  congr 1
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [tr3 q1 q2 q3 h23 eG hG0 hG1 _ _ h12 h13, tr4 q1 q2 q3 h12 h13 h23 eG hG0 hG1]
open Classical in
noncomputable def Eset (S' : Finset (Fin N)) (x : Bits N) : Finset (Bits N) :=
  Finset.univ.filter fun y0 => (∀ q, q ∉ S' → y0 q = x q) ∧ y0 q1 = 0 ∧ y0 q2 = 0 ∧ y0 q3 = 0
include h12 h13 h23 in
lemma sum3 (S' : Finset (Fin N)) (x : Bits N) (h1 : q1 ∈ S') (h2 : q2 ∈ S') (h3 : q3 ∈ S')
    (f : Bits N → ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : Bits N => ∀ q, q ∉ S' → y q = x q), f y =
      ∑ y0 ∈ Eset q1 q2 q3 S' x, ∑ c, f (set3 q1 q2 q3 y0 c) := by
  classical
  rw [← Finset.sum_product' (s := Eset q1 q2 q3 S' x) (t := Finset.univ)
    (f := fun y0 c => f (set3 q1 q2 q3 y0 c))]
  symm
  have memE : ∀ y0, y0 ∈ Eset q1 q2 q3 S' x ↔
      (∀ q, q ∉ S' → y0 q = x q) ∧ y0 q1 = 0 ∧ y0 q2 = 0 ∧ y0 q3 = 0 := by
    intro y0; simp [Eset]
  have memF : ∀ y, y ∈ Finset.univ.filter (fun y : Bits N => ∀ q, q ∉ S' → y q = x q) ↔
      ∀ q, q ∉ S' → y q = x q := by
    intro y; simp
  apply Finset.sum_nbij' (fun pc => set3 q1 q2 q3 pc.1 pc.2)
    (fun y => (set3 q1 q2 q3 y (fun _ => 0), ![y q1, y q2, y q3]))
  · intro pc hpc
    have hp := (memE pc.1).mp (Finset.mem_product.mp (Finset.mem_coe.mp hpc)).1
    refine Finset.mem_coe.mpr ((memF _).mpr ?_)
    intro q hq
    have a1 : q ≠ q1 := fun e => hq (e ▸ h1)
    have a2 : q ≠ q2 := fun e => hq (e ▸ h2)
    have a3 : q ≠ q3 := fun e => hq (e ▸ h3)
    simp only [set3, a1, a2, a3, if_false]
    exact hp.1 q hq
  · intro y hy
    have hy' := (memF y).mp (Finset.mem_coe.mp hy)
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨(memE _).mpr ⟨?_, ?_, ?_, ?_⟩,
      Finset.mem_univ _⟩)
    · intro q hq
      have a1 : q ≠ q1 := fun e => hq (e ▸ h1)
      have a2 : q ≠ q2 := fun e => hq (e ▸ h2)
      have a3 : q ≠ q3 := fun e => hq (e ▸ h3)
      simp only [set3, a1, a2, a3, if_false]
      exact hy' q hq
    · simp [set3]
    · simp [set3, h12.symm]
    · simp [set3, h13.symm, h23.symm]
  · intro pc hpc
    obtain ⟨-, z1, z2, z3⟩ := (memE pc.1).mp (Finset.mem_product.mp (Finset.mem_coe.mp hpc)).1
    obtain ⟨y0, c⟩ := pc
    refine Prod.ext ?_ ?_
    · funext q
      by_cases a1 : q = q1
      · subst a1; simp [set3]; exact z1.symm
      · by_cases a2 : q = q2
        · subst a2; simp [set3, a1]; exact z2.symm
        · by_cases a3 : q = q3
          · subst a3; simp [set3, a1, a2]; exact z3.symm
          · simp [set3, a1, a2, a3]
    · funext a
      fin_cases a
      · simp [set3]
      · simp [set3, h12.symm]
      · simp [set3, h13.symm, h23.symm]
  · intro y _
    funext q
    by_cases a1 : q = q1
    · subst a1; simp [set3]
    · by_cases a2 : q = q2
      · subst a2; simp [set3, a1]
      · by_cases a3 : q = q3
        · subst a3; simp [set3, a1, a2]
        · simp [set3, a1, a2, a3]
  · intro _ _; rfl
include h12 h13 h23 in
lemma msS_big3 (S' : Finset (Fin N)) (x : Bits N) (h1 : q1 ∈ S') (h2 : q2 ∈ S') (h3 : q3 ∈ S')
    (ω : Bits N → ℂ) :
    msS S' x ω = ∑ y0 ∈ Eset q1 q2 q3 S' x, nrm (fun c => ω (set3 q1 q2 q3 y0 c)) := by
  unfold msS
  rw [sum3 q1 q2 q3 h12 h13 h23 S' x h1 h2 h3]
  rfl
include h12 h13 h23 hH0 hH1 hG0 hG1 in
lemma msS_small3 (S S' : Finset (Fin N)) (x : Bits N) (h1 : q1 ∈ S') (h2 : q2 ∈ S')
    (h3 : q3 ∈ S) (hSS : S ⊆ S') (n1 : q1 ∉ S) (n2 : q2 ∉ S)
    (hS'S : ∀ q ∈ S', q ∉ S → q = q1 ∨ q = q2) (H G : QMat 2) (ω : Bits N → ℂ) :
    msS S x ((liftGate eH H).mulVec ((liftGate eG G).mulVec ω)) =
      ∑ y0 ∈ Eset q1 q2 q3 S' x, Pun (x q1) (x q2) (fun c => ω (set3 q1 q2 q3 y0 c)) G H := by
  classical
  unfold msS
  have hF : Finset.univ.filter (fun y : Bits N => ∀ q, q ∉ S → y q = x q) =
      (Finset.univ.filter (fun y : Bits N => ∀ q, q ∉ S' → y q = x q)).filter
        (fun y => y q1 = x q1 ∧ y q2 = x q2) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun q hq => h q (fun hm => hq (hSS hm)), h q1 n1, h q2 n2⟩
    · rintro ⟨h, e1, e2⟩ q hq
      by_cases hq' : q ∈ S'
      · rcases hS'S q hq' hq with rfl | rfl
        · exact e1
        · exact e2
      · exact h q hq'
  rw [hF, Finset.sum_filter, sum3 q1 q2 q3 h12 h13 h23 S' x h1 h2 (hSS h3)]
  refine Finset.sum_congr rfl fun y0 _ => ?_
  unfold Pun
  refine Finset.sum_congr rfl fun c _ => ?_
  have s1 : set3 q1 q2 q3 y0 c q1 = c 0 := by simp [set3]
  have s2 : set3 q1 q2 q3 y0 c q2 = c 1 := by simp [set3, h12.symm]
  rw [s1, s2, three_apply q1 q2 q3 h12 h13 h23 eH eG hH0 hH1 hG0 hG1]
end three
end BPT_F7
namespace BPT_F7
lemma mod_split (X n : ℕ) (hX : X < 3 * n) :
    (X % n = X ∧ X < n) ∨ (X % n = X - n ∧ n ≤ X ∧ X < 2 * n) ∨
      (X % n = X - 2 * n ∧ 2 * n ≤ X) := by
  rcases lt_or_ge X n with h | h
  · left; exact ⟨Nat.mod_eq_of_lt h, h⟩
  rcases lt_or_ge X (2 * n) with h2 | h2
  · right; left; refine ⟨?_, h, h2⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · right; right; refine ⟨?_, h2⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_sub_mod (by omega : n ≤ X - n),
      Nat.mod_eq_of_lt (by omega)]
    omega
def dd (M L : ℕ) (p : Fin M) (w : Fin (2 * M)) : ℕ :=
  ((bp M L p 0).val + 1 + 2 * M - w.val) % (2 * M)
lemma dd_lt (M L : ℕ) (p : Fin M) (w : Fin (2 * M)) : dd M L p w < 2 * M := by
  unfold dd; exact Nat.mod_lt _ (by have := p.isLt; omega)
lemma mem_exp (M L : ℕ) (p k : Fin M) (w : Fin (2 * M)) :
    w ∈ expandedInterval M L p k ↔ dd M L p w ≤ 2 * k.val + 1 := by
  have ha := (bp M L p 0).isLt; have hw := w.isLt; have hk := k.isLt
  unfold expandedInterval dd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize (bp M L p 0).val = a at ha ⊢
  constructor
  · rintro ⟨j, hj, hq⟩
    rw [hq]
    have h := mod_split (a + 2 * M - 2 * k.val + j) (2 * M) (by omega)
    generalize (a + 2 * M - 2 * k.val + j) % (2 * M) = r at h ⊢
    have h' := mod_split (a + 1 + 2 * M - r) (2 * M) (by omega)
    generalize (a + 1 + 2 * M - r) % (2 * M) = r' at h' ⊢
    omega
  · intro hd
    have h' := mod_split (a + 1 + 2 * M - w.val) (2 * M) (by omega)
    generalize (a + 1 + 2 * M - w.val) % (2 * M) = D at h' hd
    refine ⟨2 * k.val + 1 - D, by omega, ?_⟩
    have h := mod_split (a + 2 * M - 2 * k.val + (2 * k.val + 1 - D)) (2 * M) (by omega)
    generalize (a + 2 * M - 2 * k.val + (2 * k.val + 1 - D)) % (2 * M) = r at h ⊢
    omega
lemma dd_inj (M L : ℕ) (p : Fin M) (w w' : Fin (2 * M)) (h : dd M L p w = dd M L p w') :
    w = w' := by
  have ha := (bp M L p 0).isLt; have hw := w.isLt; have hw' := w'.isLt
  unfold dd at h
  generalize (bp M L p 0).val = a at ha h
  apply Fin.ext
  have h1 := mod_split (a + 1 + 2 * M - w.val) (2 * M) (by omega)
  have h2 := mod_split (a + 1 + 2 * M - w'.val) (2 * M) (by omega)
  generalize (a + 1 + 2 * M - w.val) % (2 * M) = r1 at h1 h
  generalize (a + 1 + 2 * M - w'.val) % (2 * M) = r2 at h2 h
  omega
lemma dd_same (M L : ℕ) (p q : Fin M) :
    dd M L p (bp M L q 0) = 2 * ((p.val + M - q.val) % M) + 1 ∧
      dd M L p (bp M L q 1) = 2 * ((p.val + M - q.val) % M) := by
  have hp := p.isLt; have hq := q.isLt
  unfold dd
  rw [bp_val, bp_val, bp_val, two_mul_mod M _ hp, two_mul_mod M _ hq]
  have ht := mod_split (p.val + M - q.val) M (by omega)
  generalize (p.val + M - q.val) % M = t at ht ⊢
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, add_zero, one_ne_zero, if_false, if_true]
  split_ifs with h1 h2 h3 h4
  all_goals first
    | (constructor <;>
        (first
          | (have k := mod_split (2 * p.val + 1 + 2 * M - 2 * q.val) (2 * M) (by omega)
             generalize (2 * p.val + 1 + 2 * M - 2 * q.val) % (2 * M) = r at k ⊢; omega)
          | (have k := mod_split (2 * p.val + 1 + 1 + 2 * M - (2 * q.val + 1)) (2 * M) (by omega)
             generalize (2 * p.val + 1 + 1 + 2 * M - (2 * q.val + 1)) % (2 * M) = r at k ⊢; omega)
          | (have k := mod_split (2 * p.val + 1 + 2 * M - (2 * q.val + 1)) (2 * M) (by omega)
             generalize (2 * p.val + 1 + 2 * M - (2 * q.val + 1)) % (2 * M) = r at k ⊢; omega)
          | (have k := mod_split (2 * p.val + 1 + 1 + 2 * M - (2 * q.val + 2)) (2 * M) (by omega)
             generalize (2 * p.val + 1 + 1 + 2 * M - (2 * q.val + 2)) % (2 * M) = r at k ⊢; omega)
          | (have k := mod_split (2 * p.val + 1 + 1 + 2 * M - 0) (2 * M) (by omega)
             generalize (2 * p.val + 1 + 1 + 2 * M - 0) % (2 * M) = r at k ⊢; omega)
          | omega))
    | omega
end BPT_F7
namespace BPT_F7
lemma geo_main (M l0 : ℕ) (p : Fin M) (m : ℕ) (hm : m + 1 < M) :
    ∃ qH qG : Fin M,
      dd M (l0 + 1) p (bp M (l0 + 1) qH 0) = 2 * m + 3 ∧
      dd M (l0 + 1) p (bp M (l0 + 1) qH 1) = 2 * m + 2 ∧
      bp M l0 qG 0 = bp M (l0 + 1) qH 1 ∧
      dd M (l0 + 1) p (bp M l0 qG 1) = 2 * m + 1 := by
  have hp := p.isLt
  have hr := mod_split (p.val + M - (m + 1)) M (by omega)
  set r := (p.val + M - (m + 1)) % M with hrdef
  have hrM : r < M := Nat.mod_lt _ (by omega)
  set qH : Fin M := ⟨r, hrM⟩ with hqH
  have htH : (p.val + M - qH.val) % M = m + 1 := by
    show (p.val + M - r) % M = m + 1
    have k2 := mod_split (p.val + M - r) M (by omega)
    generalize (p.val + M - r) % M = r2 at k2 ⊢
    omega
  obtain ⟨h0, h1⟩ := dd_same M (l0 + 1) p qH
  rw [htH] at h0 h1
  by_cases hpar : (l0 + 1) % 2 = 0
  · have hpar' : ¬ l0 % 2 = 0 := by omega
    refine ⟨qH, qH, by omega, by omega, ?_, ?_⟩
    · apply Fin.ext; rw [bp_val, bp_val]; simp [hpar, hpar']
    · unfold dd
      rw [bp_val, bp_val, two_mul_mod M _ hrM]
      simp only [hpar, hpar', if_true, if_false, Fin.isValue, Fin.val_zero, add_zero,
        one_ne_zero]
      show (2 * p.val + 1 + 2 * M - (if 2 * r + 2 < 2 * M then 2 * r + 2 else 0)) % (2 * M) = _
      split_ifs with hc
      · have k := mod_split (2 * p.val + 1 + 2 * M - (2 * r + 2)) (2 * M) (by omega)
        generalize (2 * p.val + 1 + 2 * M - (2 * r + 2)) % (2 * M) = z at k ⊢
        omega
      · have k := mod_split (2 * p.val + 1 + 2 * M - 0) (2 * M) (by omega)
        generalize (2 * p.val + 1 + 2 * M - 0) % (2 * M) = z at k ⊢
        omega
  · have hpar' : l0 % 2 = 0 := by omega
    have hs := mod_split (r + 1) M (by omega)
    set s := (r + 1) % M with hsdef
    have hsM : s < M := Nat.mod_lt _ (by omega)
    refine ⟨qH, ⟨s, hsM⟩, by omega, by omega, ?_, ?_⟩
    · apply Fin.ext; rw [bp_val, bp_val, two_mul_mod M _ hrM]
      simp only [hpar, hpar', if_true, if_false, Fin.isValue, Fin.val_zero, add_zero,
        one_ne_zero]
      show 2 * s = if 2 * r + 2 < 2 * M then 2 * r + 2 else 0
      split_ifs <;> omega
    · unfold dd
      rw [bp_val, bp_val]
      simp only [hpar, hpar', if_true, if_false, Fin.isValue, Fin.val_zero, Fin.val_one,
        add_zero]
      show (2 * p.val + 1 + 1 + 2 * M - (2 * s + 1)) % (2 * M) = _
      have k := mod_split (2 * p.val + 1 + 1 + 2 * M - (2 * s + 1)) (2 * M) (by omega)
      generalize (2 * p.val + 1 + 1 + 2 * M - (2 * s + 1)) % (2 * M) = z at k ⊢
      omega
lemma t_inj (M : ℕ) (p q q' : Fin M) (h : (p.val + M - q.val) % M = (p.val + M - q'.val) % M) :
    q = q' := by
  have hp := p.isLt; have hq := q.isLt; have hq' := q'.isLt
  apply Fin.ext
  have k1 := mod_split (p.val + M - q.val) M (by omega)
  have k2 := mod_split (p.val + M - q'.val) M (by omega)
  generalize (p.val + M - q.val) % M = r1 at k1 h
  generalize (p.val + M - q'.val) % M = r2 at k2 h
  omega
lemma exp_mono (M L : ℕ) (p k k' : Fin M) (hk : k.val ≤ k'.val) :
    expandedInterval M L p k ⊆ expandedInterval M L p k' := by
  intro w hw
  rw [mem_exp] at hw ⊢
  omega
lemma exp_zero (M L : ℕ) (p : Fin M) (h0 : 0 < M) :
    expandedInterval M L p ⟨0, h0⟩ = finalPair M L p := by
  ext w
  rw [mem_exp]
  unfold finalPair
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  obtain ⟨e0, e1⟩ := dd_same M L p p
  have hpp : (p.val + M - p.val) % M = 0 := by
    rw [show p.val + M - p.val = M by omega, Nat.mod_self]
  rw [hpp] at e0 e1
  constructor
  · intro hd
    have : dd M L p w = 1 ∨ dd M L p w = 0 := by omega
    rcases this with h | h
    · exact ⟨0, dd_inj M L p _ _ (by rw [e0, h])⟩
    · exact ⟨1, dd_inj M L p _ _ (by rw [e1, h])⟩
  · rintro ⟨a, rfl⟩
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue]; rw [e0]
    · simp only [Fin.mk_one, Fin.isValue]; rw [e1]; omega
end BPT_F7
namespace BPT_F7
instance sc_mat (ι : Type) [Fintype ι] : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
instance gateLaw_prob (M l : ℕ) : IsProbabilityMeasure (gateLaw M l) := by
  unfold gateLaw; infer_instance
instance sc_su (ι : Type) [Fintype ι] [DecidableEq ι] : SecondCountableTopology (SU ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance haar_isHaar (ι : Type) [Fintype ι] [DecidableEq ι] : (haarSU ι).IsHaarMeasure := by
  unfold haarSU; infer_instance
instance haar_rinv (ι : Type) [Fintype ι] [DecidableEq ι] : Measure.IsMulRightInvariant (haarSU ι) := by
  constructor
  intro g
  set μ := haarSU ι
  have hmeas : Measurable (fun x : SU ι => x * g) := measurable_mul_const g
  haveI : IsProbabilityMeasure (μ.map (fun x => x * g)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  haveI : Measure.IsMulLeftInvariant (μ.map (fun x => x * g)) := ⟨fun h => by
    rw [Measure.map_map (measurable_const_mul h) hmeas]
    have : (fun x : SU ι => h * x) ∘ (fun x => x * g) = (fun x => x * g) ∘ (fun x => h * x) := by
      funext x; simp [mul_assoc]
    rw [this, ← Measure.map_map hmeas (measurable_const_mul h), map_mul_left_eq_self]⟩
  have hc := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (fun x => x * g)) μ
  have h1 := congrArg (fun ν : Measure (SU ι) => ν Set.univ) hc
  simp only [measure_univ, Measure.smul_apply] at h1
  have h2 : Measure.haarScalarFactor (μ.map (fun x => x * g)) μ = 1 := by
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  rw [hc, h2, one_smul]
instance scQ (n : ℕ) : SecondCountableTopology (QMat n) :=
  inferInstanceAs (SecondCountableTopology (Bits n → Bits n → ℂ))
instance omG (M l : ℕ) : OpensMeasurableSpace (Gates M l) := inferInstance
lemma foldl_eq {α : Type} {R : Type} [Monoid R] (f : α → R) (L : List α) (A : R) :
    L.foldl (fun U j => f j * U) A = (L.reverse.map f).prod * A := by
  induction L generalizing A with
  | nil => simp
  | cons a L ih => simp [ih, mul_assoc]
lemma circuitMat_eq (M l : ℕ) (g : Gates M l) :
    circuitMat M l g = ((List.finRange l).reverse.map fun j => layerMat M j.val (g j)).prod := by
  unfold circuitMat
  rw [foldl_eq (fun j : Fin l => layerMat M j.val (g j)), mul_one]
lemma layerMat_cont (M j : ℕ) : Continuous fun h : Fin M → SU4 => layerMat M j h := by
  unfold layerMat
  have := continuous_list_prod (X := Fin M → SU4) (M := QMat (2 * M)) (List.finRange M)
    (f := fun p (h : Fin M → SU4) => liftGate (ShallowShadows.ShadowNorm.brickPair M j p) (h p).val)
    (fun p _ => (liftGate_cont _).comp (continuous_subtype_val.comp (continuous_apply p)))
  exact this
lemma circuitMat_cont (M l : ℕ) : Continuous fun g : Gates M l => circuitMat M l g := by
  have : (fun g : Gates M l => circuitMat M l g) =
      fun g => (((List.finRange l).reverse).map fun j => layerMat M j.val (g j)).prod := by
    funext g; exact circuitMat_eq M l g
  rw [this]
  exact continuous_list_prod _ fun j _ => (layerMat_cont M j.val).comp (continuous_apply j)
lemma removeFinal_cont (M l : ℕ) (p : Fin M) :
    Continuous fun g : Gates M (l + 1) => removeFinal g p := by
  refine continuous_pi fun j => continuous_pi fun q => ?_
  unfold removeFinal
  split_ifs
  · exact continuous_const
  · exact (continuous_apply q).comp (continuous_apply j)
lemma marginalMass_cont {M l : ℕ} (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M)) :
    Continuous fun g : Gates M (l + 1) => marginalMass p S x g := by
  unfold marginalMass restCircuit
  refine continuous_finsetSum _ fun z _ => ?_
  exact (continuous_norm.comp ((continuous_apply _).comp ((continuous_apply _).comp
    ((circuitMat_cont M (l + 1)).comp (removeFinal_cont M l p))))).pow 2
noncomputable def upd2 {M L : ℕ} (j1 : Fin L) (a1 : Fin M) (j2 : Fin L) (a2 : Fin M)
    (g : Gates M L) (G H : SU4) : Gates M L :=
  fun j q => if j = j1 ∧ q = a1 then G else if j = j2 ∧ q = a2 then H else g j q
noncomputable def Tm {M L : ℕ} (j1 : Fin L) (a1 : Fin M) (j2 : Fin L) (a2 : Fin M)
    (GH : SU4 × SU4) (g : Gates M L) : Gates M L :=
  fun j q => if j = j1 ∧ q = a1 then g j q * GH.1 else if j = j2 ∧ q = a2 then g j q * GH.2
    else g j q
lemma Tm_mp {M L : ℕ} (j1 : Fin L) (a1 : Fin M) (j2 : Fin L) (a2 : Fin M) (GH : SU4 × SU4) :
    MeasurePreserving (Tm j1 a1 j2 a2 GH) (gateLaw M L) (gateLaw M L) := by
  unfold gateLaw
  have hT : Tm j1 a1 j2 a2 GH = fun g j => (fun h q => (fun x : SU4 =>
      if j = j1 ∧ q = a1 then x * GH.1 else if j = j2 ∧ q = a2 then x * GH.2 else x) (h q)) (g j) := by
    funext g j q; simp only [Tm]
  rw [hT]
  refine measurePreserving_pi (fun _ : Fin L => Measure.pi fun _ : Fin M => haarSU (Bits 2))
    (fun _ : Fin L => Measure.pi fun _ : Fin M => haarSU (Bits 2))
    (f := fun (j : Fin L) (h : Fin M → SU4) (q : Fin M) => (fun x : SU4 =>
      if j = j1 ∧ q = a1 then x * GH.1 else if j = j2 ∧ q = a2 then x * GH.2 else x) (h q))
    fun j => ?_
  refine measurePreserving_pi (fun _ : Fin M => haarSU (Bits 2))
    (fun _ : Fin M => haarSU (Bits 2)) (f := fun (q : Fin M) (x : SU4) =>
      if j = j1 ∧ q = a1 then x * GH.1 else if j = j2 ∧ q = a2 then x * GH.2 else x) fun q => ?_
  by_cases h1 : j = j1 ∧ q = a1
  · have : (fun x : SU4 => if j = j1 ∧ q = a1 then x * GH.1 else if j = j2 ∧ q = a2 then x * GH.2
        else x) = fun x => x * GH.1 := by funext x; rw [if_pos h1]
    rw [this]; exact measurePreserving_mul_right _ _
  · by_cases h2 : j = j2 ∧ q = a2
    · have : (fun x : SU4 => if j = j1 ∧ q = a1 then x * GH.1 else if j = j2 ∧ q = a2 then x * GH.2
          else x) = fun x => x * GH.2 := by funext x; rw [if_neg h1, if_pos h2]
      rw [this]; exact measurePreserving_mul_right _ _
    · have : (fun x : SU4 => if j = j1 ∧ q = a1 then x * GH.1 else if j = j2 ∧ q = a2 then x * GH.2
          else x) = id := by funext x; rw [if_neg h1, if_neg h2]; rfl
      rw [this]; exact MeasurePreserving.id _
lemma gateLaw_split {M L : ℕ} (j1 : Fin L) (a1 : Fin M) (j2 : Fin L) (a2 : Fin M) (hne : j1 ≠ j2)
    (F : Gates M L → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ g, F g ∂gateLaw M L = ∫⁻ g, ∫⁻ GH : SU4 × SU4, F (upd2 j1 a1 j2 a2 g GH.1 GH.2)
      ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) ∂gateLaw M L := by
  have hTc : Continuous fun p : (SU4 × SU4) × Gates M L => Tm j1 a1 j2 a2 p.1 p.2 := by
    refine continuous_pi fun j => continuous_pi fun q => ?_
    unfold Tm
    split_ifs
    · exact ((continuous_apply_apply j q).comp continuous_snd).mul
        (continuous_fst.comp continuous_fst)
    · exact ((continuous_apply_apply j q).comp continuous_snd).mul
        (continuous_snd.comp continuous_fst)
    · exact (continuous_apply_apply j q).comp continuous_snd
  have hupd : ∀ g : Gates M L, Measurable fun GH : SU4 × SU4 => upd2 j1 a1 j2 a2 g GH.1 GH.2 := by
    intro g
    refine Continuous.measurable (continuous_pi fun j => continuous_pi fun q => ?_)
    unfold upd2
    split_ifs
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  calc ∫⁻ g, F g ∂gateLaw M L
      = ∫⁻ GH : SU4 × SU4, ∫⁻ g, F g ∂gateLaw M L ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ GH : SU4 × SU4, ∫⁻ g, F (Tm j1 a1 j2 a2 GH g) ∂gateLaw M L
          ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) := by
        congr 1; funext GH; exact ((Tm_mp j1 a1 j2 a2 GH).lintegral_comp hF).symm
    _ = ∫⁻ g, ∫⁻ GH : SU4 × SU4, F (Tm j1 a1 j2 a2 GH g)
          ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) ∂gateLaw M L :=
        lintegral_lintegral_swap ((hF.comp hTc.measurable).aemeasurable)
    _ = _ := by
        congr 1; funext g
        have heq : ∀ GH : SU4 × SU4, Tm j1 a1 j2 a2 GH g =
            upd2 j1 a1 j2 a2 g (g j1 a1 * GH.1) (g j2 a2 * GH.2) := by
          intro GH
          funext j q
          unfold Tm upd2
          split_ifs with h1 h2
          · rw [h1.1, h1.2]
          · rw [h2.1, h2.2]
          · rfl
        simp_rw [heq]
        have hmp : MeasurePreserving (Prod.map (fun G : SU4 => g j1 a1 * G) (fun H : SU4 => g j2 a2 * H))
            ((haarSU (Bits 2)).prod (haarSU (Bits 2))) ((haarSU (Bits 2)).prod (haarSU (Bits 2))) :=
          (measurePreserving_mul_left _ _).prod (measurePreserving_mul_left _ _)
        exact hmp.lintegral_comp (f := fun GH : SU4 × SU4 => F (upd2 j1 a1 j2 a2 g GH.1 GH.2))
          (hF.comp (hupd g))
end BPT_F7
namespace BPT_F7
lemma pointwise_bound {ι : Type} (a : ℝ) (ha : 0 ≤ a) (E : Finset ι) (u : ι → Bits 3 → ℂ)
    (x₁ x₂ : Fin 2) :
    ∫⁻ GH : SU4 × SU4, (ENNReal.ofReal a /
        ENNReal.ofReal (∑ y ∈ E, Pun x₁ x₂ (u y) GH.1.val GH.2.val)) ^ (3 / 2 : ℝ)
        ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) ≤
      64 * (ENNReal.ofReal a / ENNReal.ofReal (∑ y ∈ E, nrm (u y))) ^ (3 / 2 : ℝ) := by
  set b := ∑ y ∈ E, nrm (u y) with hb
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun y _ => nrm_nonneg _
  rcases hb0.eq_or_lt with hbz | hbpos
  · rw [← hbz]
    rcases ha.eq_or_lt with haz | hapos
    · rw [← haz]
      simp only [ENNReal.ofReal_zero, ENNReal.zero_div]
      rw [ENNReal.zero_rpow_of_pos (by norm_num)]
      simp
    · rw [ENNReal.ofReal_zero, ENNReal.div_zero (by simpa using hapos),
        ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by norm_num)]
      exact le_top
  · set k : ℂ := (((Real.sqrt b)⁻¹ : ℝ) : ℂ) with hk
    have hk2 : ‖k‖ ^ 2 = b⁻¹ := by
      rw [hk, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hbpos.le]
    set ρ : QMat 3 := ∑ y ∈ E, Matrix.vecMulVec (k • u y) (star (k • u y)) with hρ
    have hρpsd : ρ.PosSemidef :=
      Matrix.posSemidef_sum E fun y _ => Matrix.posSemidef_vecMulVec_self_star _
    have hρtr : ρ.trace = 1 := by
      rw [hρ, Matrix.trace_sum]
      simp_rw [trace_vmv, nrm_smul, hk2]
      rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← hb, inv_mul_cancel₀ hbpos.ne',
        Complex.ofReal_one]
    have hP : ∀ GH : SU4 × SU4, ∑ y ∈ E, Pun x₁ x₂ (u y) GH.1.val GH.2.val =
        b * twoGateProb x₁ x₂ ρ GH.1 GH.2 := by
      intro GH
      rw [hρ, tgp_sumF]
      simp_rw [Pun_smul, hk2]
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hbpos.ne', one_mul]
    have hc : (ENNReal.ofReal a / ENNReal.ofReal b) ^ (3 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.div_ne_top ENNReal.ofReal_ne_top (by simpa using hbpos))
    have hpt : ∀ GH : SU4 × SU4, (ENNReal.ofReal a /
        ENNReal.ofReal (∑ y ∈ E, Pun x₁ x₂ (u y) GH.1.val GH.2.val)) ^ (3 / 2 : ℝ) =
        (ENNReal.ofReal a / ENNReal.ofReal b) ^ (3 / 2 : ℝ) *
          ((ENNReal.ofReal (twoGateProb x₁ x₂ ρ GH.1 GH.2))⁻¹) ^ (3 / 2 : ℝ) := by
      intro GH
      have key : ∀ A B C : ℝ≥0∞, B ≠ 0 → B ≠ ⊤ → A / (B * C) = A / B * C⁻¹ := by
        intro A B C h0 ht
        rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_assoc]
      rw [hP, ENNReal.ofReal_mul hbpos.le, key _ _ _ (by simpa using hbpos) ENNReal.ofReal_ne_top,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ hc, mul_comm]
    gcongr
    exact tgp_inv_moment x₁ x₂ ρ hρpsd hρtr
lemma ratio_bound (M l0 : ℕ) (p : Fin M) (x : Bits (2 * M)) (i : Fin M) :
    ∀ d : ℕ, ∀ m : Fin M, m.val + d = i.val →
      ∫⁻ g, (ENNReal.ofReal (marginalMass p (expandedInterval M (l0 + 1) p i) x g) /
        ENNReal.ofReal (marginalMass p (expandedInterval M (l0 + 1) p m) x g)) ^ (3 / 2 : ℝ)
          ∂gateLaw M (l0 + 2) ≤ 64 ^ d := by
  intro d
  induction d with
  | zero =>
    intro m hm
    have hmi : m = i := Fin.ext (by simpa using hm)
    subst hmi
    calc _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂gateLaw M (l0 + 2) := by
          refine lintegral_mono fun g => ?_
          exact ENNReal.rpow_le_one ENNReal.div_self_le_one (by norm_num)
      _ = _ := by simp
  | succ d ih =>
    intro m hm
    have hmM : m.val + 1 < M := by have := i.isLt; omega
    set m' : Fin M := ⟨m.val + 1, hmM⟩ with hm'
    have ih' := ih m' (by simp only [hm']; omega)
    obtain ⟨qH, qG, e1, e2, e3, e4⟩ := geo_main M l0 p m.val hmM
    set S := expandedInterval M (l0 + 1) p m with hS
    set S' := expandedInterval M (l0 + 1) p m' with hS'
    set T := expandedInterval M (l0 + 1) p i with hT
    have memS : ∀ w, w ∈ S ↔ dd M (l0 + 1) p w ≤ 2 * m.val + 1 := fun w => mem_exp _ _ _ _ w
    have memS' : ∀ w, w ∈ S' ↔ dd M (l0 + 1) p w ≤ 2 * m.val + 3 := by
      intro w; rw [hS', mem_exp]; simp only [hm']; omega
    have hS'T : S' ⊆ T := exp_mono _ _ _ _ _ (by simp only [hm']; omega)
    have hSS' : S ⊆ S' := fun w hw => (memS' w).mpr (by have := (memS w).mp hw; omega)
    obtain ⟨pp0, pp1⟩ := dd_same M (l0 + 1) p p
    have hpp : (p.val + M - p.val) % M = 0 := by
      rw [show p.val + M - p.val = M by omega, Nat.mod_self]
    rw [hpp] at pp0 pp1
    have hpA : inA M l0 S p := by
      intro a; rw [memS]; fin_cases a
      · simp only [Fin.zero_eta]; omega
      · simp only [Fin.mk_one]; omega
    have hqH : ¬ inA M l0 S qH := fun h => by have := (memS _).mp (h 0); omega
    obtain ⟨qh0, qh1⟩ := dd_same M (l0 + 1) p qH
    have htH : (p.val + M - qH.val) % M = m.val + 1 := by omega
    have hdisj : ∀ q, ¬ inA M l0 S q → q ≠ qH → ∀ a b, bp M (l0 + 1) q a ≠ bp M l0 qG b := by
      intro q hq hne a b heq
      obtain ⟨d0, d1⟩ := dd_same M (l0 + 1) p q
      have ht : m.val + 1 ≤ (p.val + M - q.val) % M := by
        simp only [inA, not_forall] at hq
        obtain ⟨a', ha'⟩ := hq
        rw [memS] at ha'
        fin_cases a'
        · simp only [Fin.zero_eta] at ha'; omega
        · simp only [Fin.mk_one] at ha'; omega
      have ht2 : (p.val + M - q.val) % M ≠ m.val + 1 := fun h =>
        hne (t_inj M p q qH (by rw [h, htH]))
      have hdq := congrArg (dd M (l0 + 1) p) heq
      fin_cases a <;> fin_cases b
      · simp only [Fin.zero_eta] at hdq; rw [e3] at hdq; omega
      · simp only [Fin.zero_eta, Fin.mk_one] at hdq; omega
      · simp only [Fin.zero_eta, Fin.mk_one] at hdq; rw [e3] at hdq; omega
      · simp only [Fin.mk_one] at hdq; omega
    have hH' : ∀ a, bp M (l0 + 1) qH a ∈ S' := by
      intro a; rw [memS']; fin_cases a
      · simp only [Fin.zero_eta]; omega
      · simp only [Fin.mk_one]; omega
    have hG' : ∀ a, bp M l0 qG a ∈ S' := by
      intro a; rw [memS']; fin_cases a
      · simp only [Fin.zero_eta]; rw [e3]; omega
      · simp only [Fin.mk_one]; omega
    set q1 := bp M (l0 + 1) qH 0 with hq1
    set q2 := bp M (l0 + 1) qH 1 with hq2
    set q3 := bp M l0 qG 1 with hq3
    have h12 : q1 ≠ q2 := fun h => by have := congrArg (dd M (l0 + 1) p) h; omega
    have h13 : q1 ≠ q3 := fun h => by have := congrArg (dd M (l0 + 1) p) h; omega
    have h23 : q2 ≠ q3 := fun h => by have := congrArg (dd M (l0 + 1) p) h; omega
    have h1 : q1 ∈ S' := hH' 0
    have h2 : q2 ∈ S' := hH' 1
    have h3 : q3 ∈ S := (memS _).mpr (by omega)
    have n1 : q1 ∉ S := fun h => by have := (memS _).mp h; omega
    have n2 : q2 ∉ S := fun h => by have := (memS _).mp h; omega
    have hS'S : ∀ q ∈ S', q ∉ S → q = q1 ∨ q = q2 := by
      intro q hq hq'
      have a1 := (memS' q).mp hq
      have a2 : ¬ dd M (l0 + 1) p q ≤ 2 * m.val + 1 := fun h => hq' ((memS q).mpr h)
      by_cases hc : dd M (l0 + 1) p q = 2 * m.val + 3
      · left; exact dd_inj M (l0 + 1) p _ _ (by omega)
      · right; exact dd_inj M (l0 + 1) p _ _ (by omega)
    set jl : Fin (l0 + 2) := Fin.last (l0 + 1) with hjl
    set jp : Fin (l0 + 2) := (Fin.last l0).castSucc with hjp
    have hjne : jp ≠ jl := Fin.castSucc_ne_last _
    have hF : Measurable fun g : Gates M (l0 + 2) =>
        (ENNReal.ofReal (marginalMass p T x g) / ENNReal.ofReal (marginalMass p S x g)) ^
          (3 / 2 : ℝ) := by
      have hR : ∀ U : Finset (Fin (2 * M)), Measurable fun g : Gates M (l0 + 2) =>
          ENNReal.ofReal (marginalMass p U x g) := fun U =>
        ENNReal.measurable_ofReal.comp (marginalMass_cont (l := l0 + 1) p U x).measurable
      exact ENNReal.continuous_rpow_const.measurable.comp ((hR T).mul (hR S).inv)
    rw [gateLaw_split jp qG jl qH hjne _ hF]
    have hupd_l : ∀ (g : Gates M (l0 + 2)) (G H : SU4), upd2 jp qG jl qH g G H jl qH = H := by
      intro g G H; simp [upd2, Ne.symm hjne]
    have hupd_p : ∀ (g : Gates M (l0 + 2)) (G H : SU4), upd2 jp qG jl qH g G H jp qG = G := by
      intro g G H; simp [upd2]
    have hupd_o : ∀ (g : Gates M (l0 + 2)) (G H : SU4),
        omg M l0 S qH qG (upd2 jp qG jl qH g G H) = omg M l0 S qH qG g := by
      intro g G H
      apply omg_indep
      intro j q n1 n2
      simp only [upd2]
      rw [if_neg n2, if_neg n1]
    have hstep : ∀ g : Gates M (l0 + 2),
        ∫⁻ GH : SU4 × SU4, (ENNReal.ofReal (marginalMass p T x (upd2 jp qG jl qH g GH.1 GH.2)) /
          ENNReal.ofReal (marginalMass p S x (upd2 jp qG jl qH g GH.1 GH.2))) ^ (3 / 2 : ℝ)
          ∂((haarSU (Bits 2)).prod (haarSU (Bits 2))) ≤
        64 * (ENNReal.ofReal (marginalMass p T x g) /
          ENNReal.ofReal (marginalMass p S' x g)) ^ (3 / 2 : ℝ) := by
      intro g
      have eT : ∀ GH : SU4 × SU4, marginalMass p T x (upd2 jp qG jl qH g GH.1 GH.2) =
          marginalMass p T x g := by
        intro GH
        rw [mass_big M l0 p x S qH qG hpA hqH hdisj T (hSS'.trans hS'T)
            (fun a => hS'T (hH' a)) (fun a => hS'T (hG' a)),
          mass_big M l0 p x S qH qG hpA hqH hdisj T (hSS'.trans hS'T)
            (fun a => hS'T (hH' a)) (fun a => hS'T (hG' a)), hupd_o]
      have eS : ∀ GH : SU4 × SU4, marginalMass p S x (upd2 jp qG jl qH g GH.1 GH.2) =
          ∑ y0 ∈ Eset q1 q2 q3 S' x, Pun (x q1) (x q2)
            (fun c => omg M l0 S qH qG g (set3 q1 q2 q3 y0 c)) GH.1.val GH.2.val := by
        intro GH
        rw [mass_small M l0 p x S qH qG hpA hqH hdisj, hupd_l, hupd_p, hupd_o]
        exact msS_small3 q1 q2 q3 h12 h13 h23 _ _ rfl rfl e3 rfl S S' x h1 h2 h3 hSS' n1 n2
          hS'S _ _ _
      have eS' : marginalMass p S' x g = ∑ y0 ∈ Eset q1 q2 q3 S' x,
          nrm (fun c => omg M l0 S qH qG g (set3 q1 q2 q3 y0 c)) := by
        rw [mass_big M l0 p x S qH qG hpA hqH hdisj S' hSS' hH' hG']
        exact msS_big3 q1 q2 q3 h12 h13 h23 S' x h1 h2 (hSS' h3) _
      simp_rw [eT, eS]
      rw [eS']
      exact pointwise_bound _ (Finset.sum_nonneg fun _ _ => by positivity) _ _ _ _
    calc _ ≤ ∫⁻ g, 64 * (ENNReal.ofReal (marginalMass p T x g) /
            ENNReal.ofReal (marginalMass p S' x g)) ^ (3 / 2 : ℝ) ∂gateLaw M (l0 + 2) :=
          lintegral_mono hstep
      _ = 64 * ∫⁻ g, (ENNReal.ofReal (marginalMass p T x g) /
            ENNReal.ofReal (marginalMass p S' x g)) ^ (3 / 2 : ℝ) ∂gateLaw M (l0 + 2) :=
          lintegral_const_mul' _ _ (by norm_num)
      _ ≤ 64 * 64 ^ d := by gcongr
      _ = 64 ^ (d + 1) := by rw [pow_succ, mul_comm]
end BPT_F7
theorem solution (M l : ℕ) (p i : Fin M) (x : Bits (2 * M)) (hM : 1 ≤ M)
    (hl : 1 ≤ l) :
    ∫⁻ g, (ENNReal.ofReal (marginalMass p (expandedInterval M l p i) x g) /
        ENNReal.ofReal (finalGateMass p x g)) ^ (3 / 2 : ℝ) ∂gateLaw M (l + 1) ≤
      64 ^ (i : ℕ) := by
  obtain ⟨l0, rfl⟩ : ∃ l0, l = l0 + 1 := ⟨l - 1, by omega⟩
  have key := BPT_F7.ratio_bound M l0 p x i i.val ⟨0, by omega⟩ (by simp)
  unfold finalGateMass
  rw [← BPT_F7.exp_zero M (l0 + 1) p (by omega)]
  exact key
