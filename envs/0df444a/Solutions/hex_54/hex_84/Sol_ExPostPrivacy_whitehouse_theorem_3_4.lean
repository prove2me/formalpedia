-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_theorem_3_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:31:03.129253+00:00
-- url     : https://prove2.me/submissions/96eb1f7a-8b0f-481e-a9cd-c820a4ea3833
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ff.hex_ba.Thm_ExPostPrivacy_whitehouse_lemma_3_3
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem projBM {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {B : ℝ≥0 → Ω → Vec d} {μ : Measure Ω} (hB : VectorBM B μ)
    (h : Vec d) (hn : h ≠ 0) : IsBrownianReal (fun t w => along h (B t w)) μ := by
  have : IsProbabilityMeasure μ := hB.1
  have hsq : 0 < square h := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun j _ => sq_nonneg (h j)) ⟨i,Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  let c := fun i => h i / Real.sqrt (square h)
  have hc : ∑ i, c i ^ 2 = 1 := by
    simp only [c, div_pow, ← Finset.sum_div, Real.sq_sqrt hsq.le]
    exact div_self hsq.ne'
  let X := fun (t : ℝ≥0) (i : Fin d) (w : Ω) => c i * B t w i
  have he : (fun t w => along h (B t w)) = (fun t w => ∑ i, X t i w) := by
    funext t w
    simp only [along, X, c, Finset.sum_div, div_mul_eq_mul_div]
  rw [he]
  have hb (i : Fin d) := (hB.2.2.1 i).toIsPreBrownianReal
  have hg : IsGaussianProcess (fun t w => ∑ i, X t i w) μ := by
    constructor
    intro I
    let Y := fun (i : Fin d) (w : Ω) (t : I) => X t.val i w
    have hy (i : Fin d) : HasGaussianLaw (Y i) μ :=
      HasGaussianLaw.smul (c i) ((hb i).isGaussianProcess.hasGaussianLaw I)
    have hi : iIndepFun Y μ :=
      hB.2.2.2.comp (γ := fun _ => I → ℝ)
        (fun i z t => c i * z t.val) (by intro i; fun_prop)
    have he' : (fun w => I.restrict (fun t => ∑ i, X t i w)) = fun w => ∑ i, Y i w := by
      funext w t
      simp only [Finset.sum_apply, Y, Finset.restrict]
    rw [he']
    exact hi.hasGaussianLaw_fun_sum hy
  have hm (t : ℝ≥0) (i : Fin d) : MemLp (X t i) 2 μ :=
    (HasGaussianLaw.smul (c i) ((hb i).isGaussianProcess.hasGaussianLaw_eval t)).memLp_two
  refine ⟨hg.isPreBrownianReal_of_covariance ?_ ?_, ?_⟩
  · intro t
    rw [integral_finsetSum _ (fun i _ => (hm t i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    unfold X
    rw [integral_const_mul, (hb i).integral_eval t, mul_zero]
  · intro s t hst
    rw [covariance_fun_sum_fun_sum (hm s) (hm t)]
    calc
      _ = ∑ i, c i ^ 2 * (s : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · unfold X
          rw [covariance_const_mul_left, covariance_const_mul_right, (hb i).covariance_fun_eval,
            min_eq_left hst]
          ring
        · intro j _ hji
          have hij : IndepFun (X s i) (X t j) μ :=
            (hB.2.2.2.indepFun (Ne.symm hji)).comp
              (φ := fun z : ℝ≥0 → ℝ => c i * z s) (ψ := fun z : ℝ≥0 → ℝ => c j * z t) (by fun_prop) (by fun_prop)
          exact hij.covariance_eq_zero (hm s i) (hm t j)
        · simp
      _ = _ := by rw [← Finset.sum_mul, hc, one_mul]
  · have ha : ∀ᵐ w ∂μ, ∀ i, Continuous (fun t => B t w i) :=
      ae_all_iff.mpr (fun i => (hB.2.2.1 i).cont)
    filter_upwards [ha] with w hw
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (hw i))

private theorem sample_meas {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {B : ℝ≥0 → Ω → Vec d} {μ : Measure Ω} (hB : VectorBM B μ) (T : Clock d)
    (a : Vec d) : Measurable (sample T B a) := by
  have aux : ∀ n, Measurable (fun w => collected T (fun t => a + B t w) n) := by
    intro n
    induction n with
    | zero => simp [collected, measurable_const]
    | succ n ih =>
      let C := fun w => collected T (fun t => a + B t w) n
      have hZ : Measurable (fun w => a + B (T.time n (C w)) w) :=
        measurable_const.add (hB.2.1.comp (((T.meas n).comp ih).prodMk measurable_id))
      apply measurable_pi_lambda
      intro i
      by_cases h : i = n
      · subst i
        simpa only [collected, Function.update_self] using hZ
      · simp only [collected, Function.update_of_ne h]
        exact (measurable_pi_apply i).comp ih
  exact measurable_pi_lambda _ (fun n => (measurable_pi_apply n).comp (aux (n+1)))

private theorem sample_at {Ω : Type} {d : ℕ} (B : ℝ≥0 → Ω → Vec d)
    (T : Clock d) (a : Vec d) (w : Ω) (n : ℕ) :
    clip n (sample T B a w) n = a + B (T.time n (clip n (sample T B a w))) w := by
  let Z := fun t => a + B t w
  have old : ∀ m i, i < m → collected T Z m i = sample T B a w i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      by_cases he : i = m
      · subst i; rfl
      · rw [collected, Function.update_of_ne he]
        exact ih i (by omega)
  have ht : T.time n (collected T Z n) = T.time n (clip n (sample T B a w)) := by
    apply T.past n
    intro i hi
    rw [old n i hi]
    simp [clip, min_eq_left hi.le]
  rw [← ht]
  simp only [clip, min_self]
  change collected T Z (n+1) n = _
  rw [collected, Function.update_self]

private theorem ratio {d : ℕ} (t : ℝ) (ht : 0 < t) (a b y : Vec d) :
    normalAt a t y / normalAt b t y = Real.exp (driftLoss t (a-b) (y-a)) := by
  have hsq : square (y-b) =
      square (y-a) + square (a-b) + 2 * (∑ i, (a-b) i * (y-a) i) := by
    simp only [square, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold normalAt driftLoss
  rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub, hsq]
  congr 1
  field_simp
  ring

private theorem driftEq {d : ℕ} (h z : Vec d) (t : ℝ) :
    driftLoss t h z = square h / (2*t) + Real.sqrt (square h) / t * along h z := by
  have hn : 0 ≤ square h := by unfold square; positivity
  have hp : (∑ i, h i * z i) = Real.sqrt (square h) * along h z := by
    by_cases h0 : square h = 0
    · have hz : ∀ i, h i = 0 := by
        intro i
        have hi : h i ^ 2 ≤ square h :=
          Finset.single_le_sum (f := fun j => h j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [h0] at hi
        nlinarith
      simp [hz, h0]
    · exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (lt_of_le_of_ne hn (Ne.symm h0))).ne').symm
  unfold driftLoss
  rw [hp, mul_div_right_comm]

private theorem projection {d : ℕ} (h z : Vec d) (t D : ℝ) (ht : 0 < t)
    (hD : Real.sqrt (square h) ≤ D) :
    driftLoss t h z ≤ D^2 / (2*t) + D/t * max (along h z) 0 := by
  have hn : 0 ≤ square h := by unfold square; positivity
  have hs : square h ≤ D^2 := by
    calc
      _ = Real.sqrt (square h) ^ 2 := (Real.sq_sqrt hn).symm
      _ ≤ _ := by gcongr
  have hp : (∑ i, h i * z i) = Real.sqrt (square h) * along h z := by
    by_cases h0 : square h = 0
    · have hz : ∀ i, h i = 0 := by
        intro i
        have hi : h i ^ 2 ≤ square h :=
          Finset.single_le_sum (f := fun j => h j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [h0] at hi
        nlinarith
      simp [hz, h0]
    · exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (lt_of_le_of_ne hn (Ne.symm h0))).ne').symm
  unfold driftLoss
  rw [hp, mul_div_right_comm]
  apply add_le_add
  · exact div_le_div_of_nonneg_right hs (by positivity)
  · calc
      _ ≤ Real.sqrt (square h) / t * max (along h z) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD ht.le) (le_max_right _ _)


theorem solution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (s : Stop d) (a b : Vec d) (D : ℝ) (hD : Real.sqrt (square (a-b)) ≤ D) :
    let W := fun t w => along (a-b) (B t w)
    let P := stopped T B μ s a
    let Q := stopped T B μ s b
    P ≪ Q ∧ Q ≪ P ∧ (a ≠ b → IsBrownianReal W μ) ∧
    (∀ᵐ w ∂μ, let y := s.observe (sample T B a w)
              let t := T.time y.1 y.2
              logRatio P Q y = square (a-b) / (2*(t : ℝ)) +
                Real.sqrt (square (a-b)) / (t : ℝ) * W t w ∧
              logRatio P Q y ≤ D^2 / (2*(t : ℝ)) + D/(t : ℝ) * max (W t w) 0) := by
  have h := (whitehouse_lemma_3_3 B μ hB T s a b).1
  refine ⟨h.1, h.2.1, fun hab => projBM hB _ (sub_ne_zero.mpr hab), ?_⟩
  have hobs : Measurable s.observe := by
    have hm : Measurable (fun p : Report d => clip p.1 p.2) :=
      measurable_from_prod_countable_right (fun n =>
        measurable_pi_lambda _ (fun i => measurable_pi_apply (min i n)))
    exact s.meas.prodMk (hm.comp (s.meas.prodMk measurable_id))
  have h1 := ae_of_ae_map hobs.aemeasurable h.2.2
  have h2 := ae_of_ae_map (sample_meas hB T a).aemeasurable h1
  filter_upwards [h2] with w hw
  let y := s.observe (sample T B a w)
  let t := T.time y.1 y.2
  have ht : 0 < (t : ℝ) := T.pos _ _
  have hy : y.2 y.1 - a = B t w := by
    have ha : y.2 y.1 = a + B t w := sample_at B T a w y.1
    rw [ha, add_sub_cancel_left]
  have he : logRatio (stopped T B μ s a) (stopped T B μ s b) y =
      driftLoss t (a-b) (B t w) := by
    unfold logRatio
    change (stopped T B μ s a).rnDeriv (stopped T B μ s b) y =
      ENNReal.ofReal (normalAt a t (y.2 y.1) / normalAt b t (y.2 y.1)) at hw
    rw [hw, ratio _ ht, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, hy]
  dsimp only
  rw [he]
  constructor
  · exact driftEq (a-b) (B t w) t
  · exact projection _ _ _ _ ht hD
