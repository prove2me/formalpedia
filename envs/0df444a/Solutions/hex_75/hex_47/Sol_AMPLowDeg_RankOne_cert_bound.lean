-- Prove2me | solution 1 for AMPLowDeg.RankOne.cert_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:37.309301+00:00
-- url     : https://prove2.me/submissions/52066dd4-13bd-483b-87a0-f0041cd70fd5

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_5d.hex_b6.Thm_AMPLowDeg_RankOne_lemma_a_2
import Theorems.hex_bf.hex_d2.Thm_AMPLowDeg_RankOne_herm_orthonormal
import Theorems.hex_d9.hex_4c.Thm_AMPLowDeg_RankOne_fcum_recursion
import Theorems.hex_aa.hex_7e.Thm_AMPLowDeg_RankOne_fcum_map
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular
import Theorems.hex_03.hex_cd.Thm_AMPLowDeg_RankOne_bayes_chan
import Theorems.hex_df.hex_2a.Thm_AMPLowDeg_RankOne_aaux_chan
import Theorems.hex_f1.hex_57.Thm_AMPLowDeg_RankOne_ccum_rep
open MeasureTheory ProbabilityTheory
open Classical
namespace AMPLD_F1
open AMPLowDeg.RankOne
def PG {E : Type*} [Norm E] (F : E → ℝ) : Prop :=
  ∃ C : ℝ, ∃ L : ℕ, ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ L
lemma one_le_onep {E : Type*} [Norm E] (x : E) (hx : 0 ≤ ‖x‖) : (1:ℝ) ≤ 1 + ‖x‖ := by linarith
lemma PG.nonneg {E : Type*} [SeminormedAddCommGroup E] {F : E → ℝ} (h : PG F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ L := by
  obtain ⟨C, L, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, L, fun x => (hC x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
lemma PG.mono_pow {E : Type*} [SeminormedAddCommGroup E] {F : E → ℝ} (h : PG F) (L0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, L0 ≤ L ∧ ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ L := by
  obtain ⟨C, hC0, L, hC⟩ := h.nonneg
  refine ⟨C, hC0, L + L0, by omega, fun x => (hC x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by omega)) hC0
lemma PG.const {E : Type*} [SeminormedAddCommGroup E] (c : ℝ) : PG (fun _ : E => c) :=
  ⟨|c|, 0, fun x => by simp⟩
lemma PG.add {E : Type*} [SeminormedAddCommGroup E] {F G : E → ℝ} (hF : PG F) (hG : PG G) :
    PG (fun x => F x + G x) := by
  obtain ⟨C1, h1, L1, hC1⟩ := hF.nonneg
  obtain ⟨C2, h2, L2, hC2⟩ := hG.nonneg
  refine ⟨C1 + C2, L1 + L2, fun x => ?_⟩
  have hx : (1:ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have e1 : (1 + ‖x‖) ^ L1 ≤ (1 + ‖x‖) ^ (L1 + L2) := pow_le_pow_right₀ hx (by omega)
  have e2 : (1 + ‖x‖) ^ L2 ≤ (1 + ‖x‖) ^ (L1 + L2) := pow_le_pow_right₀ hx (by omega)
  calc |F x + G x| ≤ |F x| + |G x| := abs_add_le _ _
    _ ≤ C1 * (1 + ‖x‖) ^ L1 + C2 * (1 + ‖x‖) ^ L2 := add_le_add (hC1 x) (hC2 x)
    _ ≤ C1 * (1 + ‖x‖) ^ (L1 + L2) + C2 * (1 + ‖x‖) ^ (L1 + L2) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 h1) (mul_le_mul_of_nonneg_left e2 h2)
    _ = (C1 + C2) * (1 + ‖x‖) ^ (L1 + L2) := by ring
lemma PG.mul {E : Type*} [SeminormedAddCommGroup E] {F G : E → ℝ} (hF : PG F) (hG : PG G) :
    PG (fun x => F x * G x) := by
  obtain ⟨C1, h1, L1, hC1⟩ := hF.nonneg
  obtain ⟨C2, h2, L2, hC2⟩ := hG.nonneg
  refine ⟨C1 * C2, L1 + L2, fun x => ?_⟩
  rw [abs_mul, pow_add]
  calc |F x| * |G x| ≤ (C1 * (1 + ‖x‖) ^ L1) * (C2 * (1 + ‖x‖) ^ L2) :=
        mul_le_mul (hC1 x) (hC2 x) (abs_nonneg _) (by positivity)
    _ = C1 * C2 * ((1 + ‖x‖) ^ L1 * (1 + ‖x‖) ^ L2) := by ring
lemma PG.neg {E : Type*} [SeminormedAddCommGroup E] {F : E → ℝ} (hF : PG F) :
    PG (fun x => - F x) := by
  obtain ⟨C, L, h⟩ := hF; exact ⟨C, L, fun x => by rw [abs_neg]; exact h x⟩
lemma PG.sub {E : Type*} [SeminormedAddCommGroup E] {F G : E → ℝ} (hF : PG F) (hG : PG G) :
    PG (fun x => F x - G x) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg
lemma PG.pow {E : Type*} [SeminormedAddCommGroup E] {F : E → ℝ} (hF : PG F) (k : ℕ) :
    PG (fun x => F x ^ k) := by
  induction k with
  | zero => simpa using PG.const (E := E) 1
  | succ k ih => simpa [pow_succ] using ih.mul hF
lemma PG.sum {E : Type*} [SeminormedAddCommGroup E] {ι : Type*} (s : Finset ι) {F : ι → E → ℝ}
    (hF : ∀ i ∈ s, PG (F i)) : PG (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using PG.const (E := E) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
lemma PG.prod {E : Type*} [SeminormedAddCommGroup E] {ι : Type*} (s : Finset ι) {F : ι → E → ℝ}
    (hF : ∀ i ∈ s, PG (F i)) : PG (fun x => ∏ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using PG.const (E := E) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
lemma PG.comp {E E' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] {F : E' → ℝ}
    (hF : PG F) (T : E → E') (K : ℝ) (_hK : 0 ≤ K) (hT : ∀ x, ‖T x‖ ≤ K * (1 + ‖x‖)) :
    PG (fun x => F (T x)) := by
  obtain ⟨C, h0, L, hC⟩ := hF.nonneg
  refine ⟨C * (1 + K) ^ L, L, fun x => (hC (T x)).trans ?_⟩
  have h1 : 1 + ‖T x‖ ≤ (1 + K) * (1 + ‖x‖) := by nlinarith [hT x, norm_nonneg x]
  calc C * (1 + ‖T x‖) ^ L ≤ C * ((1 + K) * (1 + ‖x‖)) ^ L :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 L) h0
    _ = C * (1 + K) ^ L * (1 + ‖x‖) ^ L := by rw [mul_pow]; ring
lemma PG.comp_le {E E' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] {F : E' → ℝ}
    (hF : PG F) (T : E → E') (hT : ∀ x, ‖T x‖ ≤ ‖x‖) : PG (fun x => F (T x)) :=
  hF.comp T 1 zero_le_one (fun x => (hT x).trans (by linarith [norm_nonneg x]))
lemma PG.id_real : PG (fun x : ℝ => x) := ⟨1, 1, fun x => by simp [Real.norm_eq_abs]⟩
lemma PG.eval {ι : Type*} [Fintype ι] (i : ι) : PG (fun x : ι → ℝ => x i) :=
  ⟨1, 1, fun x => by
    have := norm_le_pi_norm x i
    simp only [Real.norm_eq_abs] at this
    simp; linarith⟩
lemma PG.fst {E E' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] {F : E → ℝ}
    (hF : PG F) : PG (fun w : E × E' => F w.1) := hF.comp_le Prod.fst (fun x => norm_fst_le x)
lemma PG.snd {E E' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] {F : E' → ℝ}
    (hF : PG F) : PG (fun w : E × E' => F w.2) := hF.comp_le Prod.snd (fun x => norm_snd_le x)
def MomAll {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ L : ℕ, Integrable (fun x => (1 + ‖x‖) ^ L) μ
lemma PG.integrable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
    {F : E → ℝ} (hF : PG F) (hm : AEStronglyMeasurable F μ) (hμ : MomAll μ) : Integrable F μ := by
  obtain ⟨C, h0, L, hC⟩ := hF.nonneg
  refine Integrable.mono' ((hμ L).const_mul C) hm (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hC x
lemma momAll_real {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ p : ℕ, Integrable (fun x : ℝ => |x| ^ p) μ) : MomAll μ := by
  intro L
  have : (fun x : ℝ => (1 + ‖x‖) ^ L) = fun x => ∑ k ∈ Finset.range (L + 1),
      (L.choose k : ℝ) * |x| ^ k := by
    funext x; rw [add_comm, add_pow]; simp [Real.norm_eq_abs, mul_comm]
  rw [this]
  exact integrable_finsetSum _ fun k _ => (h k).const_mul _
lemma one_add_norm_le_prod {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    1 + ‖x‖ ≤ ∏ i, (1 + |x i|) := by
  have hge : ∀ i, (1:ℝ) ≤ 1 + |x i| := fun i => by linarith [abs_nonneg (x i)]
  have hP1 : (1:ℝ) ≤ ∏ i, (1 + |x i|) := by
    calc (1:ℝ) = ∏ _i : ι, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => hge i)
  have : ‖x‖ ≤ ∏ i, (1 + |x i|) - 1 := by
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Real.norm_eq_abs]
    have : (1:ℝ) ≤ ∏ j ∈ Finset.univ.erase i, (1 + |x j|) := by
      calc (1:ℝ) = ∏ _j ∈ Finset.univ.erase i, (1:ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun j _ => hge j)
    nlinarith [abs_nonneg (x i)]
  linarith
lemma momAll_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, MomAll (μ i)) : MomAll (Measure.pi μ) := by
  intro L
  have hint : Integrable (fun x : ι → ℝ => ∏ i, (1 + |x i|) ^ L) (Measure.pi μ) := by
    refine Integrable.fintype_prod (f := fun i (t : ℝ) => (1 + |t|) ^ L) (fun i => ?_)
    simpa [Real.norm_eq_abs] using h i L
  refine Integrable.mono' hint (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Finset.prod_pow]
  exact pow_le_pow_left₀ (by positivity) (one_add_norm_le_prod x) L
lemma momAll_prod {E E' : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [SeminormedAddCommGroup E'] [MeasurableSpace E'] [OpensMeasurableSpace E]
    [OpensMeasurableSpace E'] [SecondCountableTopology E]
    {μ : Measure E} {ν : Measure E'} [SFinite μ] [SFinite ν]
    (hμ : MomAll μ) (hν : MomAll ν) : MomAll (μ.prod ν) := by
  intro L
  have hint := (hμ L).mul_prod (hν L)
  refine Integrable.mono' hint ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ L
    rw [Prod.norm_def]
    have := norm_nonneg w.1; have := norm_nonneg w.2
    rcases le_total ‖w.1‖ ‖w.2‖ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
lemma momAll_gauss : MomAll (gaussianReal 0 1) := by
  apply momAll_real
  intro p
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) (p : NNReal)).integrable_norm_pow'
  simpa [Real.norm_eq_abs] using this
lemma momAll_prior {π : Measure ℝ} [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) :
    MomAll π := momAll_real hmom
lemma PG.integral_right {E E' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E']
    [MeasurableSpace E'] {ν : Measure E'} (hν : MomAll ν) {F : E × E' → ℝ} (hF : PG F) :
    PG (fun x => ∫ y, F (x, y) ∂ν) := by
  obtain ⟨C, h0, L, hC⟩ := hF.nonneg
  refine ⟨C * ∫ y, (1 + ‖y‖) ^ L ∂ν, L, fun x => ?_⟩
  have hb : ∀ y, ‖F (x, y)‖ ≤ C * (1 + ‖x‖) ^ L * (1 + ‖y‖) ^ L := by
    intro y
    rw [Real.norm_eq_abs]
    refine (hC (x, y)).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ L) h0
    rw [Prod.norm_def]
    have := norm_nonneg x; have := norm_nonneg y
    rcases le_total ‖x‖ ‖y‖ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have := norm_integral_le_of_norm_le ((hν L).const_mul (C * (1 + ‖x‖) ^ L))
    (Filter.Eventually.of_forall hb)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [integral_const_mul]; ring
lemma PG.poly (p : Polynomial ℝ) : PG (fun y : ℝ => p.eval y) := by
  have : (fun y : ℝ => p.eval y) =
      fun y => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * y ^ i := by
    funext y; exact Polynomial.eval_eq_sum_range y
  rw [this]
  exact PG.sum _ fun i _ => (PG.const _).mul (PG.id_real.pow i)
lemma PG.herm (k : ℕ) : PG (hermNorm k) := by
  have := (PG.poly ((Polynomial.hermite k).map (Int.castRingHom ℝ))).mul
    (PG.const (E := ℝ) (Real.sqrt k.factorial)⁻¹)
  have e : hermNorm k = fun x => Polynomial.eval x ((Polynomial.hermite k).map (Int.castRingHom ℝ)) *
      (Real.sqrt k.factorial)⁻¹ := by funext x; simp [hermNorm, div_eq_mul_inv]
  rw [e]; exact this
lemma cont_herm (k : ℕ) : Continuous (hermNorm k) := by
  unfold hermNorm; exact (Polynomial.continuous _).div_const _
lemma intG {F : ℝ → ℝ} (hF : PG F) (hc : Continuous F) : Integrable F (gaussianReal 0 1) :=
  hF.integrable hc.aestronglyMeasurable momAll_gauss
lemma iter_shift (c : ℝ) (m k : ℕ) : iteratedDeriv k (fun y : ℝ => (c + y) ^ m) =
    fun y => (m.descFactorial k : ℝ) * (c + y) ^ (m - k) := by
  induction k with
  | zero => funext y; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; funext y
    have hd : HasDerivAt (fun y => (m.descFactorial k : ℝ) * (c + y) ^ (m - k))
        ((m.descFactorial k : ℝ) * (((m - k : ℕ) : ℝ) * (c + y) ^ (m - k - 1) * 1)) y :=
      ((((hasDerivAt_id y).const_add c).pow (m - k))).const_mul _
    rw [hd.deriv, Nat.descFactorial_succ, show m - k - 1 = m - (k + 1) by omega]
    push_cast; ring
lemma phiH_eq (k m : ℕ) (c : ℝ) : ∫ w, (c + w) ^ m * hermNorm k w ∂(gaussianReal 0 1) =
    (1 / Real.sqrt k.factorial) * (m.descFactorial k : ℝ) *
      ∫ w, (c + w) ^ (m - k) ∂(gaussianReal 0 1) := by
  have key : ∀ j : ℕ, ∀ y : ℝ, |(m.descFactorial j : ℝ) * (c + y) ^ (m - j)| ≤
      (m.factorial : ℝ) * Real.exp |c| * Real.exp |y| := by
    intro j y
    by_cases hj : j ≤ m
    · rw [abs_mul, abs_pow, Nat.abs_cast]
      have h1 : |c + y| ^ (m - j) ≤ ((m - j).factorial : ℝ) * Real.exp |c + y| := by
        have := Real.pow_div_factorial_le_exp (|c + y|) (abs_nonneg _) (m - j)
        rwa [div_le_iff₀ (by positivity), mul_comm] at this
      have h2 : Real.exp |c + y| ≤ Real.exp |c| * Real.exp |y| := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (abs_add_le _ _)
      have h3 : ((m - j).factorial : ℝ) * (m.descFactorial j : ℝ) = m.factorial := by
        exact_mod_cast Nat.factorial_mul_descFactorial hj
      calc (m.descFactorial j : ℝ) * |c + y| ^ (m - j)
          ≤ (m.descFactorial j : ℝ) * (((m - j).factorial : ℝ) * (Real.exp |c| * Real.exp |y|)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
              (by positivity)
        _ = (((m - j).factorial : ℝ) * (m.descFactorial j : ℝ)) * Real.exp |c| * Real.exp |y| := by
            ring
        _ = _ := by rw [h3]
    · rw [(Nat.descFactorial_eq_zero_iff_lt).2 (by omega)]; simp; positivity
  have hgrowth : ∃ a : ℝ, 0 < a ∧ a < 2 ∧ ∃ C : ℝ, ∀ j ≤ k, ∀ y : ℝ,
      |iteratedDeriv j (fun y : ℝ => (c + y) ^ m) y| ≤ C * Real.exp (C * |y| ^ a) := by
    refine ⟨1, one_pos, by norm_num, (m.factorial : ℝ) * Real.exp |c| + 1, fun j _ y => ?_⟩
    rw [iter_shift, Real.rpow_one]
    refine (key j y).trans ?_
    have hC1 : (1:ℝ) ≤ (m.factorial : ℝ) * Real.exp |c| + 1 := by
      have : 0 ≤ (m.factorial : ℝ) * Real.exp |c| := by positivity
      linarith
    have he : Real.exp |y| ≤ Real.exp (((m.factorial : ℝ) * Real.exp |c| + 1) * |y|) :=
      Real.exp_le_exp.2 (le_mul_of_one_le_left (abs_nonneg _) hC1)
    exact mul_le_mul (by linarith) he (by positivity) (by positivity)
  have hcd : ContDiff ℝ k (fun y : ℝ => (c + y) ^ m) := (contDiff_const.add contDiff_id).pow m
  have h := lemma_a_2 k (fun y => (c + y) ^ m) hcd hgrowth
  rw [iter_shift, integral_const_mul] at h
  simp_rw [mul_comm ((c + _) ^ m)]
  rw [h]; ring
lemma intG_pow (j : ℕ) : Integrable (fun w : ℝ => w ^ j) (gaussianReal 0 1) :=
  intG (PG.id_real.pow j) (by fun_prop)
lemma psi_expand (m : ℕ) (c : ℝ) : ∫ w, (c + w) ^ m ∂(gaussianReal 0 1) =
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * c ^ i * ∫ w, w ^ (m - i) ∂(gaussianReal 0 1) := by
  simp_rw [add_pow]
  rw [integral_finsetSum _ (fun i _ => by
    simpa [mul_comm, mul_assoc, mul_left_comm] using (intG_pow (m - i)).const_mul (c ^ i * (m.choose i : ℝ)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun w : ℝ => c ^ i * w ^ (m - i) * (m.choose i : ℝ)) =
    fun w => (c ^ i * (m.choose i : ℝ)) * w ^ (m - i) by funext w; ring, integral_const_mul]
  ring
noncomputable def hα {n : ℕ} (α : Edge n → ℕ) (W : Edge n → ℝ) : ℝ := ∏ e, hermNorm (α e) (W e)
noncomputable def bco {n : ℕ} (f : MvPolynomial (Edge n) ℝ) (α : Edge n → ℕ) (θ : Fin n → ℝ) : ℝ :=
  ∫ W, MvPolynomial.eval (obs θ W) f * hα α W ∂(Measure.pi fun _ : Edge n => gaussianReal 0 1)
lemma PG.hα {n : ℕ} (α : Edge n → ℕ) : PG (hα α) :=
  PG.prod _ fun e _ => (PG.herm _).comp_le (fun W : Edge n → ℝ => W e) (fun W => norm_le_pi_norm W e)
lemma cont_hα {n : ℕ} (α : Edge n → ℕ) : Continuous (hα α) :=
  continuous_finsetProd _ fun e _ => (cont_herm _).comp (continuous_apply e)
lemma intE {n : ℕ} {F : (Edge n → ℝ) → ℝ} (hF : PG F) (hc : Continuous F) :
    Integrable F (Measure.pi fun _ : Edge n => gaussianReal 0 1) :=
  hF.integrable hc.aestronglyMeasurable (momAll_pi _ fun _ => momAll_gauss)
lemma PG.evalObs {n : ℕ} (f : MvPolynomial (Edge n) ℝ) (θ : Fin n → ℝ) :
    PG (fun W => MvPolynomial.eval (obs θ W) f) := by
  simp_rw [MvPolynomial.eval_eq']
  refine PG.sum _ fun d _ => (PG.const _).mul (PG.prod _ fun e _ => PG.pow ?_ _)
  exact (PG.const _).add (PG.eval e)
lemma cont_evalObs {n : ℕ} (f : MvPolynomial (Edge n) ℝ) (θ : Fin n → ℝ) :
    Continuous (fun W => MvPolynomial.eval (obs θ W) f) :=
  (MvPolynomial.continuous_eval f).comp (by unfold obs; fun_prop)
lemma bco_formula {n : ℕ} (f : MvPolynomial (Edge n) ℝ) (α : Edge n → ℕ) (θ : Fin n → ℝ) :
    bco f α θ = ∑ d ∈ f.support, MvPolynomial.coeff d f *
      ∏ e, ∫ w, (edgeVar θ e / Real.sqrt n + w) ^ (d e) * hermNorm (α e) w ∂(gaussianReal 0 1) := by
  unfold bco hα
  have hrw : ∀ d : Edge n →₀ ℕ, (fun W : Edge n → ℝ => MvPolynomial.coeff d f *
      (∏ e, obs θ W e ^ d e) * ∏ e, hermNorm (α e) (W e)) = fun W => MvPolynomial.coeff d f *
      ∏ e, ((edgeVar θ e / Real.sqrt n + W e) ^ (d e) * hermNorm (α e) (W e)) := by
    intro d; funext W; rw [mul_assoc, ← Finset.prod_mul_distrib]; rfl
  simp_rw [MvPolynomial.eval_eq', Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [hrw d, integral_const_mul,
      integral_fintype_prod_eq_prod (f := fun e w => (edgeVar θ e / Real.sqrt n + w) ^ (d e) *
        hermNorm (α e) w)]
  · intro d _
    rw [hrw d]
    refine Integrable.const_mul ?_ _
    refine Integrable.fintype_prod (f := fun e w => (edgeVar θ e / Real.sqrt n + w) ^ (d e) *
        hermNorm (α e) w) (fun e => intG ?_ ?_)
    · exact (((PG.const _).add PG.id_real).pow _).mul (PG.herm _)
    · exact ((continuous_const.add continuous_id).pow _).mul (cont_herm _)
lemma orth {n : ℕ} (α β : Edge n → ℕ) :
    ∫ W, hα α W * hα β W ∂(Measure.pi fun _ : Edge n => gaussianReal 0 1) =
      if α = β then 1 else 0 := by
  unfold hα
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (f := fun e w => hermNorm (α e) w * hermNorm (β e) w)]
  simp_rw [herm_orthonormal]
  split_ifs with h
  · subst h; simp
  · obtain ⟨e, he⟩ : ∃ e, α e ≠ β e := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])
lemma bessel {n : ℕ} (f : MvPolynomial (Edge n) ℝ) (θ : Fin n → ℝ) (S : Finset (Edge n → ℕ)) :
    ∑ α ∈ S, (bco f α θ) ^ 2 ≤
      ∫ W, (MvPolynomial.eval (obs θ W) f) ^ 2 ∂(Measure.pi fun _ : Edge n => gaussianReal 0 1) := by
  set γE := Measure.pi fun _ : Edge n => gaussianReal 0 1
  set g := fun W => MvPolynomial.eval (obs θ W) f with hg
  set b := fun α => bco f α θ with hb
  set T := fun W => ∑ α ∈ S, b α * hα α W with hT
  have hgP : PG g := PG.evalObs f θ
  have hgC : Continuous g := cont_evalObs f θ
  have hTP : PG T := PG.sum _ fun α _ => (PG.const _).mul (PG.hα α)
  have hTC : Continuous T := continuous_finsetSum _ fun α _ => continuous_const.mul (cont_hα α)
  have hgT : ∫ W, g W * T W ∂γE = ∑ α ∈ S, b α ^ 2 := by
    simp only [hT, Finset.mul_sum]
    rw [integral_finsetSum _ (fun α _ => intE (hgP.mul ((PG.const _).mul (PG.hα α)))
      (hgC.mul (continuous_const.mul (cont_hα α))))]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show (fun W => g W * (b α * hα α W)) = fun W => b α * (g W * hα α W) by funext W; ring,
      integral_const_mul]
    simp only [hb, bco, hg]; ring
  have hTT : ∫ W, T W * T W ∂γE = ∑ α ∈ S, b α ^ 2 := by
    have : (fun W => T W * T W) = fun W => ∑ α ∈ S, ∑ β ∈ S, (b α * b β) * (hα α W * hα β W) := by
      funext W; simp only [hT, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => by ring
    rw [this, integral_finsetSum _ (fun α _ => integrable_finsetSum _ (fun β _ =>
      (intE ((PG.hα α).mul (PG.hα β)) ((cont_hα α).mul (cont_hα β))).const_mul _))]
    refine Finset.sum_congr rfl fun α hα' => ?_
    rw [integral_finsetSum _ (fun β _ =>
      (intE ((PG.hα α).mul (PG.hα β)) ((cont_hα α).mul (cont_hα β))).const_mul _)]
    simp_rw [integral_const_mul, orth]
    simp [Finset.sum_ite_eq, hα', sq]
  have hexp : (fun W => (g W - T W) ^ 2) = fun W => g W ^ 2 - 2 * (g W * T W) + T W * T W := by
    funext W; ring
  have h0 : 0 ≤ ∫ W, (g W - T W) ^ 2 ∂γE := integral_nonneg fun _ => sq_nonneg _
  rw [hexp, integral_add, integral_sub, integral_const_mul, hgT, hTT] at h0
  · linarith
  · exact intE (hgP.pow 2) (hgC.pow 2)
  · exact (intE (hgP.mul hTP) (hgC.mul hTC)).const_mul _
  · exact (intE (hgP.pow 2) (hgC.pow 2)).sub ((intE (hgP.mul hTP) (hgC.mul hTC)).const_mul _)
  · exact intE (hTP.mul hTP) (hTC.mul hTC)
def fib {n : ℕ} {δ : Edge n → ℕ} (T : Finset (Σ e : Edge n, Fin (δ e))) (e : Edge n) :
    Finset (Fin (δ e)) := Finset.univ.filter (fun k => (⟨e, k⟩ : Σ e : Edge n, Fin (δ e)) ∈ T)
lemma sig_decomp {n : ℕ} {δ : Edge n → ℕ} (T : Finset (Σ e : Edge n, Fin (δ e))) :
    T = Finset.univ.sigma (fib T) := by
  ext ⟨e, k⟩; simp [fib]
lemma fib_sigma {n : ℕ} {δ : Edge n → ℕ} (t : ∀ e : Edge n, Finset (Fin (δ e))) :
    fib (Finset.univ.sigma t) = t := by
  funext e; ext k; simp [fib]
lemma fib_compl {n : ℕ} {δ : Edge n → ℕ} (T : Finset (Σ e : Edge n, Fin (δ e))) (e : Edge n) :
    fib Tᶜ e = (fib T e)ᶜ := by
  ext k; simp [fib]
lemma prod_sig_edge {n : ℕ} {δ : Edge n → ℕ} (T : Finset (Σ e : Edge n, Fin (δ e)))
    (g : Edge n → ℝ) : ∏ j ∈ T, g j.1 = ∏ e, g e ^ (fib T e).card := by
  conv_lhs => rw [sig_decomp T]
  rw [Finset.prod_sigma]
  simp
def cnt {n : ℕ} {δ : Edge n → ℕ} (T : Finset (Σ e : Edge n, Fin (δ e))) : Edge n → ℕ :=
  fun e => (fib T e).card
noncomputable def epsEmb {n : ℕ} {δ : Edge n → ℕ} (J : Finset (Σ e : Edge n, Fin (δ e))) :
    CumIdx (cnt J) ↪ CumIdx δ :=
  (Function.Embedding.sigmaMap (Function.Embedding.refl _)
    (fun e => ((fib J e).orderEmbOfFin rfl).toEmbedding)).optionMap
lemma cumVars_eps {n : ℕ} (r : Fin n) {δ : Edge n → ℕ} (J : Finset (Σ e : Edge n, Fin (δ e)))
    (j : CumIdx (cnt J)) : cumVars r δ (epsEmb J j) = cumVars r (cnt J) j := by
  rcases j with _ | ⟨e, k⟩ <;> rfl
lemma eps_none {n : ℕ} {δ : Edge n → ℕ} (J : Finset (Σ e : Edge n, Fin (δ e))) :
    epsEmb J none = none := rfl
lemma eps_some {n : ℕ} {δ : Edge n → ℕ} (J : Finset (Σ e : Edge n, Fin (δ e))) (e : Edge n)
    (k : Fin (cnt J e)) :
    epsEmb J (some ⟨e, k⟩) = some ⟨e, (fib J e).orderEmbOfFin rfl k⟩ := rfl
lemma map_eps {n : ℕ} {δ : Edge n → ℕ} (J : Finset (Σ e : Edge n, Fin (δ e))) :
    Finset.univ.map (epsEmb J) = insert none (J.map Function.Embedding.some) := by
  ext j
  rcases j with _ | ⟨e, k⟩
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, true_or, iff_true]
    exact ⟨none, rfl⟩
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, reduceCtorEq,
      false_or, Function.Embedding.some_apply, Option.some.injEq]
    constructor
    · rintro ⟨x, hx⟩
      rcases x with _ | ⟨e', k'⟩
      · rw [eps_none] at hx; exact absurd hx (by simp)
      · rw [eps_some, Option.some.injEq] at hx
        obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hx
        refine ⟨⟨e', k⟩, ?_, rfl⟩
        have := Finset.orderEmbOfFin_mem (fib J e') rfl k'
        rw [eq_of_heq hk] at this
        simpa [fib] using this
    · rintro ⟨⟨e', k'⟩, hJ, he⟩
      obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 he
      have hk' := eq_of_heq hk; subst hk'
      have hmem : k' ∈ fib J e' := by simp [fib, hJ]
      have hmem' : k' ∈ Set.range ((fib J e').orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      obtain ⟨i, hi⟩ := hmem'
      refine ⟨some ⟨e', (i : Fin (cnt J e'))⟩, ?_⟩
      exact (eps_some J e' i).trans (by rw [hi])
noncomputable def momF {n : ℕ} (P : Measure (Fin n → ℝ)) (r : Fin n) (δ : Edge n → ℕ)
    (A : Finset (CumIdx δ)) : ℝ := ∫ θ, ∏ j ∈ A, cumVars r δ j θ ∂P
lemma fcum_eps {n : ℕ} (P : Measure (Fin n → ℝ)) (r : Fin n) (δ : Edge n → ℕ)
    (J : Finset (Σ e : Edge n, Fin (δ e))) :
    fcum (momF P r δ) (insert none (J.map Function.Embedding.some)) = cum P (cumVars r (cnt J)) := by
  rw [← map_eps J, fcum_map]
  have : (fun A => momF P r δ (A.map (epsEmb J))) =
      fun A => ∫ θ, ∏ j ∈ A, cumVars r (cnt J) j θ ∂P := by
    funext A; simp only [momF, Finset.prod_map, cumVars_eps]
  rw [this]
  rfl
lemma mom_compl {n : ℕ} (P : Measure (Fin n → ℝ)) (r : Fin n) (δ : Edge n → ℕ)
    (J : Finset (Σ e : Edge n, Fin (δ e))) :
    momF P r δ (Finset.univ.map Function.Embedding.some \ J.map Function.Embedding.some) =
      ∫ θ, ∏ e, edgeVar θ e ^ (δ e - cnt J e) ∂P := by
  rw [← Finset.map_sdiff]
  unfold momF
  simp only [Finset.prod_map]
  congr 1; funext θ
  have := prod_sig_edge (Finset.univ \ J) (fun e => edgeVar θ e)
  simp only [cumVars, Function.Embedding.some_apply] at this ⊢
  rw [this]
  refine Finset.prod_congr rfl fun e _ => ?_
  congr 1
  rw [← Finset.compl_eq_univ_sdiff, fib_compl, Finset.card_compl, Fintype.card_fin]
  rfl
lemma mom_univ {n : ℕ} (P : Measure (Fin n → ℝ)) (r : Fin n) (δ : Edge n → ℕ) :
    momF P r δ Finset.univ = ∫ θ, θ r * ∏ e, edgeVar θ e ^ δ e ∂P := by
  unfold momF
  congr 1; funext θ
  rw [Fintype.prod_option]
  congr 1
  have := prod_sig_edge (Finset.univ : Finset (Σ e : Edge n, Fin (δ e))) (fun e => edgeVar θ e)
  simp only [cumVars] at this ⊢
  rw [this]
  refine Finset.prod_congr rfl fun e _ => ?_
  congr 1; simp [fib]
lemma card_cnt {n : ℕ} (δ α : Edge n → ℕ) :
    ((Finset.univ : Finset (Finset (Σ e : Edge n, Fin (δ e)))).filter
      (fun J => cnt J = α)).card = ∏ e, (δ e).choose (α e) := by
  rw [Finset.card_nbij' (fun J e => fib J e) (fun t => Finset.univ.sigma t)
    (t := Fintype.piFinset (fun e => Finset.powersetCard (α e) (Finset.univ : Finset (Fin (δ e)))))]
  · rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro J hJ
    have hJ' := (Finset.mem_filter.1 (Finset.mem_coe.1 hJ)).2
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_powersetCard]
    intro e
    exact ⟨Finset.subset_univ _, congrFun hJ' e⟩
  · intro t ht
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_powersetCard] at ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    funext e
    simp only [cnt, fib_sigma]
    exact (ht e).2
  · intro J _
    exact (sig_decomp J).symm
  · intro t _
    exact fib_sigma t
theorem post_mc {n : ℕ} (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P] (r : Fin n)
    (δ : Edge n → ℕ) :
    ∫ θ, θ r * ∏ e, edgeVar θ e ^ δ e ∂P =
      ∑ α ∈ Fintype.piFinset (fun e : Edge n => Finset.range (δ e + 1)),
        ((∏ e, (δ e).choose (α e) : ℕ) : ℝ) * cum P (cumVars r α) *
          ∫ θ, ∏ e, edgeVar θ e ^ (δ e - α e) ∂P := by
  have hm0 : momF P r δ ∅ = 1 := by simp [momF]
  have hnS : (none : CumIdx δ) ∉ Finset.univ.map Function.Embedding.some := by simp
  have hrec := fcum_recursion (momF P r δ) hm0 none _ hnS
  have hunivS : insert none (Finset.univ.map Function.Embedding.some) =
      (Finset.univ : Finset (CumIdx δ)) := by
    ext j; rcases j with _ | j <;> simp
  have hpow : (Finset.univ.map (Function.Embedding.some (α := Σ e : Edge n, Fin (δ e)))).powerset =
      (Finset.univ : Finset (Finset (Σ e : Edge n, Fin (δ e)))).image
      (fun J => J.map Function.Embedding.some) := by
    ext J
    simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_univ, true_and]
    rw [Finset.subset_map_iff]
    constructor
    · rintro ⟨u, -, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u, Finset.subset_univ _, rfl⟩
  rw [hpow, Finset.sum_image (fun J _ J' _ h => Finset.map_injective _ h), hunivS,
    mom_univ] at hrec
  simp only [fcum_eps, mom_compl] at hrec
  rw [hrec]
  have hmaps : ∀ J ∈ (Finset.univ : Finset (Finset (Σ e : Edge n, Fin (δ e)))),
      cnt J ∈ Fintype.piFinset (fun e : Edge n => Finset.range (δ e + 1)) := by
    intro J _
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    intro e
    have : (fib J e).card ≤ δ e := by
      simpa using Finset.card_le_univ (fib J e)
    exact Nat.lt_succ_of_le this
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hc : ∀ J ∈ (Finset.univ : Finset (Finset (Σ e : Edge n, Fin (δ e)))).filter
      (fun J => cnt J = α), cum P (cumVars r (cnt J)) * ∫ θ, ∏ e, edgeVar θ e ^ (δ e - cnt J e) ∂P =
        cum P (cumVars r α) * ∫ θ, ∏ e, edgeVar θ e ^ (δ e - α e) ∂P := by
    intro J hJ
    rw [(Finset.mem_filter.1 hJ).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_cnt]
  push_cast; ring
lemma muPost_PG (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) :
    PG (muPost π s k) ∧ Continuous (muPost π s k) := by
  obtain ⟨hcd, hb⟩ := (post_regular π s hs).2.2.2.1 k
  refine ⟨?_, hcd.continuous⟩
  obtain ⟨C, L, h⟩ := hb 0
  exact ⟨C, L, fun x => by simpa [Real.norm_eq_abs] using h x⟩
lemma ccum_PG (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s) (r : Fin n)
    (α : Edge n → ℕ) : PG (Ccum π s r α) ∧ Continuous (Ccum π s r α) := by
  have e : Ccum π s r α = fun h => ∑ P : Finpartition (Finset.univ : Finset (CumIdx α)),
      cumCoeff P.parts.card * ∏ i, ∏ A ∈ P.parts, muPost π s (occ r α A i) (h i) := by
    funext h; rw [ccum_rep π n s hs r α h]; unfold CcumD; simp
  rw [e]; constructor
  · exact PG.sum _ fun P _ => (PG.const _).mul (PG.prod _ fun i _ => PG.prod _ fun A _ =>
      (muPost_PG π s hs _).1.comp_le (fun h : Fin n → ℝ => h i) (fun h => norm_le_pi_norm h i))
  · exact continuous_finsetSum _ fun P _ => continuous_const.mul (continuous_finsetProd _
      fun i _ => continuous_finsetProd _ fun A _ => (muPost_PG π s hs _).2.comp (continuous_apply i))
lemma prod_fiber_pow {n : ℕ} (g : Edge n → Fin n) (γ : Edge n → ℕ) (θ : Fin n → ℝ) :
    ∏ e, θ (g e) ^ γ e = ∏ i, θ i ^ (∑ e ∈ Finset.univ.filter (fun e => g e = i), γ e) := by
  rw [← Finset.prod_fiberwise Finset.univ g (fun e => θ (g e) ^ γ e)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2]),
    Finset.prod_pow_eq_pow_sum]
lemma xpow_vertex {n : ℕ} (γ : Edge n → ℕ) : ∃ k : Fin n → ℕ, ∀ θ : Fin n → ℝ,
    ∏ e, edgeVar θ e ^ γ e = ∏ i, θ i ^ k i := by
  refine ⟨fun i => (∑ e ∈ Finset.univ.filter (fun e : Edge n => e.1.1 = i), γ e) +
    ∑ e ∈ Finset.univ.filter (fun e : Edge n => e.1.2 = i), γ e, fun θ => ?_⟩
  simp only [edgeVar, mul_pow, Finset.prod_mul_distrib]
  rw [prod_fiber_pow (fun e : Edge n => e.1.1), prod_fiber_pow (fun e : Edge n => e.1.2),
    ← Finset.prod_mul_distrib]
  simp only [pow_add]
lemma Mpost_PG (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (γ : Edge n → ℕ) :
    PG (fun h : Fin n → ℝ => ∫ θ, ∏ e, edgeVar θ e ^ γ e ∂(Measure.pi fun i => post π s (h i))) ∧
    Continuous (fun h : Fin n → ℝ =>
      ∫ θ, ∏ e, edgeVar θ e ^ γ e ∂(Measure.pi fun i => post π s (h i))) := by
  obtain ⟨k, hk⟩ := xpow_vertex γ
  have e : (fun h : Fin n → ℝ => ∫ θ, ∏ e, edgeVar θ e ^ γ e ∂(Measure.pi fun i => post π s (h i)))
      = fun h => ∏ i, muPost π s (k i) (h i) := by
    funext h; simp_rw [hk]; exact (post_regular π s hs).2.2.2.2.2 n k h
  rw [e]; constructor
  · exact PG.prod _ fun i _ =>
      (muPost_PG π s hs _).1.comp_le (fun h : Fin n → ℝ => h i) (fun h => norm_le_pi_norm h i)
  · exact continuous_finsetProd _ fun i _ => (muPost_PG π s hs _).2.comp (continuous_apply i)
lemma PG.edgeV {n : ℕ} (e : Edge n) : PG (fun θ : Fin n → ℝ => edgeVar θ e) :=
  (PG.eval _).mul (PG.eval _)
lemma PG.xpow {n : ℕ} (γ : Edge n → ℕ) : PG (fun θ : Fin n → ℝ => ∏ e, edgeVar θ e ^ γ e) :=
  PG.prod _ fun e _ => (PG.edgeV e).pow _
lemma cont_xpow {n : ℕ} (γ : Edge n → ℕ) :
    Continuous (fun θ : Fin n → ℝ => ∏ e, edgeVar θ e ^ γ e) := by
  unfold edgeVar; fun_prop
lemma PG.hfield {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} (hΦ : PG Φ) (s : ℝ) (hs : 0 ≤ s) :
    PG (fun w : (Fin n → ℝ) × (Fin n → ℝ) => Φ (Hfield s w)) := by
  refine hΦ.comp (Hfield s) (s + Real.sqrt s) (by positivity) (fun w => ?_)
  have hss := Real.sqrt_nonneg s
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : ‖w.1 i‖ ≤ ‖w‖ := (norm_le_pi_norm w.1 i).trans (norm_fst_le w)
  have h2 : ‖w.2 i‖ ≤ ‖w‖ := (norm_le_pi_norm w.2 i).trans (norm_snd_le w)
  simp only [Hfield, Real.norm_eq_abs] at h1 h2 ⊢
  calc |s * w.1 i + Real.sqrt s * w.2 i| ≤ s * |w.1 i| + Real.sqrt s * |w.2 i| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hss]
    _ ≤ s * ‖w‖ + Real.sqrt s * ‖w‖ := add_le_add (mul_le_mul_of_nonneg_left h1 hs)
        (mul_le_mul_of_nonneg_left h2 hss)
    _ ≤ (s + Real.sqrt s) * (1 + ‖w‖) := by nlinarith [norm_nonneg w]
lemma cont_hfield {n : ℕ} (s : ℝ) : Continuous (Hfield (n := n) s) := by
  unfold Hfield; fun_prop
lemma momAll_chan (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (n : ℕ) :
    MomAll (chanLaw π n) :=
  momAll_prod (momAll_pi _ fun _ => momAll_prior hmom) (momAll_pi _ fun _ => momAll_gauss)
lemma intC (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {n : ℕ}
    {Ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hP : PG Ψ) (hc : Continuous Ψ) :
    Integrable Ψ (chanLaw π n) :=
  hP.integrable hc.aestronglyMeasurable (momAll_chan π hmom n)
theorem cum_C (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {n : ℕ}
    (s : ℝ) (hs : 0 < s) (r : Fin n) (δ : Edge n → ℕ) :
    ∫ w, w.1 r * ∏ e, edgeVar w.1 e ^ δ e ∂(chanLaw π n) =
      ∑ α ∈ Fintype.piFinset (fun e : Edge n => Finset.range (δ e + 1)),
        ((∏ e, (δ e).choose (α e) : ℕ) : ℝ) *
          ∫ w, Ccum π s r α (Hfield s w) * ∏ e, edgeVar w.1 e ^ (δ e - α e) ∂(chanLaw π n) := by
  have hprob : ∀ h : Fin n → ℝ, IsProbabilityMeasure (Measure.pi fun i => post π s (h i)) := by
    intro h; have := fun i => (post_regular π s hs).1 (h i); infer_instance
  have hgP : PG (fun θ : Fin n → ℝ => θ r * ∏ e, edgeVar θ e ^ δ e) := (PG.eval r).mul (PG.xpow δ)
  have h1 := bayes_chan π hmom n s hs (fun θ => θ r * ∏ e, edgeVar θ e ^ δ e) (fun _ => 1)
    (((continuous_apply r).mul (cont_xpow δ)).measurable) measurable_const hgP ⟨1, 0, by simp⟩
  simp only [mul_one] at h1
  rw [h1]
  have hpt : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
      ∫ θ, θ r * ∏ e, edgeVar θ e ^ δ e ∂(Measure.pi fun i => post π s (Hfield s w i)) =
      ∑ α ∈ Fintype.piFinset (fun e : Edge n => Finset.range (δ e + 1)),
        ((∏ e, (δ e).choose (α e) : ℕ) : ℝ) * Ccum π s r α (Hfield s w) *
          ∫ θ, ∏ e, edgeVar θ e ^ (δ e - α e) ∂(Measure.pi fun i => post π s (Hfield s w i)) :=
    fun w => @post_mc n _ (hprob _) r δ
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    have hM := Mpost_PG π s hs (fun e => δ e - α e)
    have hC := ccum_PG π s hs r α
    have h2 := bayes_chan π hmom n s hs (fun θ => ∏ e, edgeVar θ e ^ (δ e - α e)) (Ccum π s r α)
      (cont_xpow _).measurable hC.2.measurable (PG.xpow _) hC.1
    rw [show (fun w : (Fin n → ℝ) × (Fin n → ℝ) => ((∏ e, (δ e).choose (α e) : ℕ) : ℝ) *
        Ccum π s r α (Hfield s w) *
          ∫ θ, ∏ e, edgeVar θ e ^ (δ e - α e) ∂(Measure.pi fun i => post π s (Hfield s w i))) =
        fun w => ((∏ e, (δ e).choose (α e) : ℕ) : ℝ) *
          ((∫ θ, ∏ e, edgeVar θ e ^ (δ e - α e) ∂(Measure.pi fun i => post π s (Hfield s w i))) *
            Ccum π s r α (Hfield s w)) by funext w; ring, integral_const_mul, ← h2]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only; ring
  · intro α _
    have hM := Mpost_PG π s hs (fun e => δ e - α e)
    have hC := ccum_PG π s hs r α
    refine intC π hmom (((PG.const _).mul (hC.1.hfield s hs.le)).mul (hM.1.hfield s hs.le)) ?_
    exact (continuous_const.mul (hC.2.comp (cont_hfield s))).mul (hM.2.comp (cont_hfield s))
noncomputable def Atil (π : Measure ℝ) {n : ℕ} (s : ℝ) (r : Fin n) (α : Edge n → ℕ)
    (θ : Fin n → ℝ) : ℝ :=
  ∫ z, Ccum π s r α (fun i => s * θ i + Real.sqrt s * z i) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
lemma Atil_PG (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s) (r : Fin n)
    (α : Edge n → ℕ) : PG (Atil π s r α) := by
  have h := PG.integral_right (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (momAll_pi _ fun _ => momAll_gauss) ((ccum_PG π s hs r α).1.hfield s hs.le)
  have e : Atil π s r α = fun θ => ∫ z, Ccum π s r α (Hfield s (θ, z))
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := rfl
  rw [e]; exact h
lemma Atil_meas (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s) (r : Fin n)
    (α : Edge n → ℕ) : StronglyMeasurable (Atil π s r α) := by
  have h := StronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (f := fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
    Ccum π s r α (Hfield s w)) ((ccum_PG π s hs r α).2.comp (cont_hfield s)).stronglyMeasurable
  have e : Atil π s r α = fun θ => ∫ z, Ccum π s r α (Hfield s (θ, z))
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := rfl
  rw [e]; exact h
lemma A_to_C (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {n : ℕ}
    (s : ℝ) (hs : 0 < s) (r : Fin n) (α : Edge n → ℕ) {G : (Fin n → ℝ) → ℝ} (hG : PG G)
    (hGc : Continuous G) :
    ∫ θ, Atil π s r α θ * G θ ∂(Measure.pi fun _ : Fin n => π) =
      ∫ w, Ccum π s r α (Hfield s w) * G w.1 ∂(chanLaw π n) := by
  have hint := intC π hmom (((ccum_PG π s hs r α).1.hfield s hs.le).mul hG.fst)
    (((ccum_PG π s hs r α).2.comp (cont_hfield s)).mul (hGc.comp continuous_fst))
  unfold chanLaw at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [Atil]; rw [← integral_mul_const]; rfl
lemma Aaux_sq (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {n : ℕ}
    (s : ℝ) (hs : 0 < s) (r : Fin n) (α : Edge n → ℕ) :
    ∫ w, (Aaux π s r α w) ^ 2 ∂(chanLaw π n) =
      ∫ θ, (Atil π s r α θ) ^ 2 ∂(Measure.pi fun _ : Fin n => π) := by
  rw [integral_congr_ae (g := fun w => (Atil π s r α w.1) ^ 2)
    ((aaux_chan π hmom n s hs r α).mono fun w hw => by simp only [hw]; rfl)]
  have := integral_fun_fst (μ := Measure.pi fun _ : Fin n => π)
    (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1) (fun θ => (Atil π s r α θ) ^ 2)
  simp only [probReal_univ, one_smul] at this
  exact this
noncomputable def gm (j : ℕ) : ℝ := ∫ w, w ^ j ∂(gaussianReal 0 1)
noncomputable def phiH (k m : ℕ) (c : ℝ) : ℝ := ∫ w, (c + w) ^ m * hermNorm k w ∂(gaussianReal 0 1)
noncomputable def uu (n : ℕ) : ℝ := (Real.sqrt n)⁻¹
noncomputable def cα {n : ℕ} (α : Edge n → ℕ) : ℝ :=
  ∏ e, (uu n ^ (α e) * (Real.sqrt (α e).factorial)⁻¹)
noncomputable def aco (n m d : ℕ) : ℝ := (m.choose d : ℝ) * gm (m - d) * uu n ^ d
noncomputable def tau (n k m : ℕ) (t : ℝ) : ℝ :=
  uu n ^ k * (m.choose k : ℝ) * ∫ w, (t * uu n + w) ^ (m - k) ∂(gaussianReal 0 1)
lemma phiH_formula (k m : ℕ) (c : ℝ) : phiH k m c = (1 / Real.sqrt k.factorial) *
    (m.descFactorial k : ℝ) * ∑ i ∈ Finset.range (m - k + 1),
      ((m - k).choose i : ℝ) * c ^ i * gm (m - k - i) := by
  unfold phiH; rw [phiH_eq, psi_expand]; rfl
lemma PG.phiH_comp {E : Type*} [SeminormedAddCommGroup E] {G : E → ℝ} (hG : PG G) (k m : ℕ) :
    PG (fun x => phiH k m (G x)) := by
  simp_rw [phiH_formula]
  exact (PG.const _).mul (PG.sum _ fun i _ => ((PG.const _).mul (hG.pow i)).mul (PG.const _))
lemma cont_phiH (k m : ℕ) : Continuous (phiH k m) := by
  have e : phiH k m = fun c => (1 / Real.sqrt k.factorial) *
    (m.descFactorial k : ℝ) * ∑ i ∈ Finset.range (m - k + 1),
      ((m - k).choose i : ℝ) * c ^ i * gm (m - k - i) := by funext c; exact phiH_formula k m c
  rw [e]; fun_prop
lemma phiH_zero (m : ℕ) (c : ℝ) : phiH 0 m c = ∫ w, (c + w) ^ m ∂(gaussianReal 0 1) := by
  unfold phiH; rw [phiH_eq]; simp
lemma psi_poly (n m : ℕ) (t : ℝ) : ∫ w, (t * uu n + w) ^ m ∂(gaussianReal 0 1) =
    ∑ d ∈ Finset.range (m + 1), aco n m d * t ^ d := by
  rw [psi_expand]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold aco gm; rw [mul_pow]; ring
lemma coef_tau (n k m : ℕ) (t : ℝ) :
    uu n ^ k * (Real.sqrt k.factorial)⁻¹ * phiH k m (t / Real.sqrt n) = tau n k m t := by
  unfold phiH tau
  rw [phiH_eq, Nat.descFactorial_eq_factorial_mul_choose]
  have hk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hs : Real.sqrt k.factorial * Real.sqrt k.factorial = k.factorial :=
    Real.mul_self_sqrt hk.le
  have hs0 : Real.sqrt k.factorial ≠ 0 := by positivity
  rw [show t / Real.sqrt n = t * uu n by unfold uu; ring]
  push_cast
  field_simp
  rw [Real.sq_sqrt hk.le]
lemma calpha_sq {n : ℕ} (α : Edge n → ℕ) :
    (cα α) ^ 2 = 1 / ((n : ℝ) ^ absIdx α * (factIdx α : ℝ)) := by
  unfold cα absIdx factIdx
  rw [← Finset.prod_pow]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have e : ∀ e : Edge n, (uu n ^ (α e) * (Real.sqrt (α e).factorial)⁻¹) ^ 2 =
      ((n:ℝ) ^ (α e))⁻¹ * (((α e).factorial : ℝ))⁻¹ := by
    intro e
    have hf : (0:ℝ) ≤ (α e).factorial := by positivity
    have hu : (uu n ^ (α e)) ^ 2 = ((n:ℝ) ^ (α e))⁻¹ := by
      rw [← pow_mul, mul_comm, pow_mul, uu, inv_pow, Real.sq_sqrt hn, inv_pow]
    rw [mul_pow, hu, inv_pow, Real.sq_sqrt hf]
  simp_rw [e]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_inv_distrib,
    Finset.prod_pow_eq_pow_sum]
  push_cast
  field_simp
lemma uni (n k m : ℕ) (t : ℝ) :
    ∑ d ∈ Finset.range (m + 1), aco n m d * ((d.choose k : ℕ) : ℝ) * t ^ (d - k) = tau n k m t := by
  unfold tau
  rcases lt_or_ge m k with hkm | hkm
  · rw [Nat.choose_eq_zero_of_lt hkm]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp at hd; omega)]; simp
  · rw [psi_poly]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ m + 1)]
    have h0 : ∑ d ∈ Finset.Ico 0 k, aco n m d * ((d.choose k : ℕ) : ℝ) * t ^ (d - k) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Nat.choose_eq_zero_of_lt (by simp at hd; omega)]; simp
    rw [h0, zero_add, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
      show m + 1 - k = m - k + 1 by omega]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m - k := by simp at hi; omega
    unfold aco
    have hc : (m.choose (k + i) : ℝ) * ((k + i).choose k : ℝ) =
        (m.choose k : ℝ) * ((m - k).choose i : ℝ) := by
      have := Nat.choose_mul (n := m) (k := k + i) (s := k) (by omega)
      rw [show k + i - k = i by omega] at this
      exact_mod_cast this
    rw [show k + i - k = i by omega, show m - (k + i) = m - k - i by omega, pow_add]
    linear_combination (gm (m - k - i) * uu n ^ k * uu n ^ i * t ^ i) * hc
lemma PG.edgeDiv {n : ℕ} (e : Edge n) :
    PG (fun θ : Fin n → ℝ => edgeVar θ e / Real.sqrt n) := by
  simp_rw [div_eq_mul_inv]; exact (PG.edgeV e).mul (PG.const _)
lemma cont_edgeDiv {n : ℕ} (e : Edge n) :
    Continuous (fun θ : Fin n → ℝ => edgeVar θ e / Real.sqrt n) := by
  unfold edgeVar; fun_prop
lemma tau_eq {n : ℕ} (k m : ℕ) (t : ℝ) :
    tau n k m t = uu n ^ k * (Real.sqrt k.factorial)⁻¹ * phiH k m (t / Real.sqrt n) :=
  (coef_tau n k m t).symm
lemma tau_PG {n : ℕ} (α β : Edge n → ℕ) :
    PG (fun θ : Fin n → ℝ => ∏ e, tau n (α e) (β e) (edgeVar θ e)) ∧
    Continuous (fun θ : Fin n → ℝ => ∏ e, tau n (α e) (β e) (edgeVar θ e)) := by
  simp_rw [tau_eq]
  exact ⟨PG.prod _ fun e _ => (PG.const _).mul ((PG.edgeDiv e).phiH_comp _ _),
    continuous_finsetProd _ fun e _ => continuous_const.mul ((cont_phiH _ _).comp (cont_edgeDiv e))⟩
lemma phiProd_PG {n : ℕ} (α β : Edge n → ℕ) :
    PG (fun θ : Fin n → ℝ => ∏ e, phiH (α e) (β e) (edgeVar θ e / Real.sqrt n)) ∧
    Continuous (fun θ : Fin n → ℝ => ∏ e, phiH (α e) (β e) (edgeVar θ e / Real.sqrt n)) :=
  ⟨PG.prod _ fun e _ => (PG.edgeDiv e).phiH_comp _ _,
    continuous_finsetProd _ fun e _ => (cont_phiH _ _).comp (cont_edgeDiv e)⟩
lemma momAll_θ (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (n : ℕ) :
    MomAll (Measure.pi fun _ : Fin n => π) := momAll_pi _ fun _ => momAll_prior hmom
lemma intθ (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} (hP : PG F) (hm : AEStronglyMeasurable F (Measure.pi fun _ : Fin n => π)) :
    Integrable F (Measure.pi fun _ : Fin n => π) := hP.integrable hm (momAll_θ π hmom n)
lemma prod_expand {n : ℕ} (β : Edge n → ℕ) (θ : Fin n → ℝ) :
    ∏ e, phiH 0 (β e) (edgeVar θ e / Real.sqrt n) =
      ∑ δ ∈ Fintype.piFinset (fun e : Edge n => Finset.range (β e + 1)),
        (∏ e, aco n (β e) (δ e)) * ∏ e, edgeVar θ e ^ δ e := by
  have : ∀ e, phiH 0 (β e) (edgeVar θ e / Real.sqrt n) =
      ∑ d ∈ Finset.range (β e + 1), aco n (β e) d * edgeVar θ e ^ d := by
    intro e
    rw [phiH_zero, show edgeVar θ e / Real.sqrt n = edgeVar θ e * uu n by unfold uu; ring,
      psi_poly]
  simp_rw [this, Finset.prod_univ_sum, Finset.prod_mul_distrib]
lemma tau_expand {n : ℕ} (α β : Edge n → ℕ) (θ : Fin n → ℝ) :
    ∏ e, tau n (α e) (β e) (edgeVar θ e) =
      ∑ δ ∈ Fintype.piFinset (fun e : Edge n => Finset.range (β e + 1)),
        ((∏ e, aco n (β e) (δ e)) * ((∏ e, (δ e).choose (α e) : ℕ) : ℝ)) *
          ∏ e, edgeVar θ e ^ (δ e - α e) := by
  simp_rw [← uni, Finset.prod_univ_sum, Finset.prod_mul_distrib, Nat.cast_prod]
theorem mon (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {n : ℕ}
    (D : ℕ) (s : ℝ) (hs : 0 < s) (r : Fin n) (β : Edge n → ℕ) (hβ : absIdx β ≤ D) :
    ∫ θ, θ r * ∏ e, phiH 0 (β e) (edgeVar θ e / Real.sqrt n) ∂(Measure.pi fun _ : Fin n => π) =
      ∑ α ∈ multiIdx n D, cα α * ∫ θ, Atil π s r α θ *
        ∏ e, phiH (α e) (β e) (edgeVar θ e / Real.sqrt n) ∂(Measure.pi fun _ : Fin n => π) := by
  set B := Fintype.piFinset (fun e : Edge n => Finset.range (β e + 1)) with hB
  set I : (Edge n → ℕ) → (Edge n → ℕ) → ℝ := fun α δ =>
    ∫ w, Ccum π s r α (Hfield s w) * ∏ e, edgeVar w.1 e ^ (δ e - α e) ∂(chanLaw π n) with hI
  set K : (Edge n → ℕ) → (Edge n → ℕ) → ℝ := fun α δ =>
    (∏ e, aco n (β e) (δ e)) * ((∏ e, (δ e).choose (α e) : ℕ) : ℝ) with hK
  have hL : ∫ θ, θ r * ∏ e, phiH 0 (β e) (edgeVar θ e / Real.sqrt n) ∂(Measure.pi fun _ : Fin n => π)
      = ∑ δ ∈ B, ∑ α ∈ B, K α δ * I α δ := by
    simp_rw [prod_expand, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun δ hδ => ?_
      rw [show (fun θ : Fin n → ℝ => θ r * ((∏ e, aco n (β e) (δ e)) * ∏ e, edgeVar θ e ^ δ e)) =
        fun θ => (∏ e, aco n (β e) (δ e)) * (θ r * ∏ e, edgeVar θ e ^ δ e) by funext θ; ring,
        integral_const_mul]
      have hfst := integral_fun_fst (μ := Measure.pi fun _ : Fin n => π)
        (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (fun θ => θ r * ∏ e, edgeVar θ e ^ δ e)
      simp only [probReal_univ, one_smul] at hfst
      have hcum := cum_C π hmom s hs r δ
      unfold chanLaw at hcum
      rw [← hfst, hcum]
      have hsub : Fintype.piFinset (fun e : Edge n => Finset.range (δ e + 1)) ⊆ B := by
        intro α hα
        simp only [hB, Fintype.mem_piFinset, Finset.mem_range] at hα hδ ⊢
        intro e; have := hα e; have := hδ e; omega
      rw [Finset.sum_subset hsub]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [hK, hI, chanLaw]; ring
      · intro α _ hα
        simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall] at hα
        obtain ⟨e, he⟩ := hα
        have : (∏ e, (δ e).choose (α e) : ℕ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e) (Nat.choose_eq_zero_of_lt (by omega))
        rw [this]; simp
    · intro δ _
      exact intθ π hmom ((PG.eval r).mul ((PG.const _).mul (PG.xpow δ))) (Continuous.aestronglyMeasurable
        ((continuous_apply r).mul (continuous_const.mul (cont_xpow δ))))
  have hR : ∑ α ∈ multiIdx n D, cα α * ∫ θ, Atil π s r α θ *
        ∏ e, phiH (α e) (β e) (edgeVar θ e / Real.sqrt n) ∂(Measure.pi fun _ : Fin n => π) =
      ∑ α ∈ B, ∑ δ ∈ B, K α δ * I α δ := by
    have h1 : ∀ α, cα α * ∫ θ, Atil π s r α θ *
        ∏ e, phiH (α e) (β e) (edgeVar θ e / Real.sqrt n) ∂(Measure.pi fun _ : Fin n => π) =
        ∫ θ, Atil π s r α θ * ∏ e, tau n (α e) (β e) (edgeVar θ e)
          ∂(Measure.pi fun _ : Fin n => π) := by
      intro α
      rw [← integral_const_mul]
      congr 1; funext θ
      simp_rw [← coef_tau]
      rw [Finset.prod_mul_distrib]
      unfold cα; ring
    simp_rw [h1]
    have hsub : B ⊆ multiIdx n D := by
      intro α hα
      simp only [hB, Fintype.mem_piFinset, Finset.mem_range] at hα
      have hle : absIdx α ≤ absIdx β := Finset.sum_le_sum fun e _ => by have := hα e; omega
      simp only [multiIdx, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun e => ?_, hle.trans hβ⟩
      have : α e ≤ absIdx α := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e)
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [A_to_C π hmom s hs r α (tau_PG α β).1 (tau_PG α β).2]
      simp_rw [tau_expand, Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun δ _ => ?_
        rw [show (fun w : (Fin n → ℝ) × (Fin n → ℝ) => Ccum π s r α (Hfield s w) *
            ((∏ e, aco n (β e) (δ e)) * ((∏ e, (δ e).choose (α e) : ℕ) : ℝ) *
              ∏ e, edgeVar w.1 e ^ (δ e - α e))) = fun w => K α δ *
            (Ccum π s r α (Hfield s w) * ∏ e, edgeVar w.1 e ^ (δ e - α e)) by
          funext w; simp only [hK]; ring, integral_const_mul]
      · intro δ _
        have hC := ccum_PG π s hs r α
        exact intC π hmom ((hC.1.hfield s hs.le).mul ((PG.const _).mul (PG.xpow _).fst))
          ((hC.2.comp (cont_hfield s)).mul (continuous_const.mul ((cont_xpow _).comp continuous_fst)))
    · intro α _ hα
      simp only [hB, Fintype.mem_piFinset, Finset.mem_range, not_forall] at hα
      obtain ⟨e, he⟩ := hα
      have : ∀ θ : Fin n → ℝ, ∏ e, tau n (α e) (β e) (edgeVar θ e) = 0 := by
        intro θ
        refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
        unfold tau; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      simp [this]
  rw [hL, hR, Finset.sum_comm]
lemma ofReal_int_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : X → ℝ}
    (hV : Integrable V μ) : ENNReal.ofReal (∫ x, V x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (V x) ∂μ := by
  have h1 : ∫ x, V x ∂μ ≤ ∫ x, max (V x) 0 ∂μ :=
    integral_mono hV hV.pos_part fun x => le_max_left _ _
  have h2 : ∫ x, max (V x) 0 ∂μ = (∫⁻ x, ENNReal.ofReal (max (V x) 0) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => le_max_right _ _)
      hV.pos_part.aestronglyMeasurable
  have h3 : ∀ x, ENNReal.ofReal (max (V x) 0) = ENNReal.ofReal (V x) := by
    intro x; rcases le_total (V x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  simp_rw [h3] at h2
  calc ENNReal.ofReal (∫ x, V x ∂μ) ≤ ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (V x) ∂μ).toReal) :=
        ENNReal.ofReal_le_ofReal (h1.trans h2.le)
    _ ≤ _ := ENNReal.ofReal_toReal_le
lemma hermNorm_zero (y : ℝ) : hermNorm 0 y = 1 := by simp [hermNorm]
lemma hα_zero {n : ℕ} (W : Edge n → ℝ) : hα (0 : Edge n → ℕ) W = 1 := by
  simp [hα, hermNorm_zero]
lemma bco_eq {n : ℕ} (f : MvPolynomial (Edge n) ℝ) (α : Edge n → ℕ) (θ : Fin n → ℝ) :
    bco f α θ = ∑ d ∈ f.support, MvPolynomial.coeff d f *
      ∏ e, phiH (α e) (d e) (edgeVar θ e / Real.sqrt n) := bco_formula f α θ
lemma bco_PG {n : ℕ} (f : MvPolynomial (Edge n) ℝ) (α : Edge n → ℕ) :
    PG (bco f α) ∧ Continuous (bco f α) := by
  have e : bco f α = fun θ => ∑ d ∈ f.support, MvPolynomial.coeff d f *
      ∏ e, phiH (α e) (d e) (edgeVar θ e / Real.sqrt n) := funext (bco_eq f α)
  rw [e]
  exact ⟨PG.sum _ fun d _ => (PG.const _).mul (phiProd_PG α d).1,
    continuous_finsetSum _ fun d _ => continuous_const.mul (phiProd_PG α d).2⟩
theorem numer (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {n : ℕ}
    (D : ℕ) (s : ℝ) (hs : 0 < s) (r : Fin n) (f : MvPolynomial (Edge n) ℝ)
    (hf : f.totalDegree ≤ D) :
    ∫ θ, θ r * bco f 0 θ ∂(Measure.pi fun _ : Fin n => π) =
      ∑ α ∈ multiIdx n D, cα α * ∫ θ, Atil π s r α θ * bco f α θ
        ∂(Measure.pi fun _ : Fin n => π) := by
  simp_rw [bco_eq, Finset.mul_sum]
  rw [integral_finsetSum]
  · have hmon : ∀ d ∈ f.support, ∫ θ, θ r * (MvPolynomial.coeff d f *
        ∏ e, phiH ((0 : Edge n → ℕ) e) (d e) (edgeVar θ e / Real.sqrt n))
          ∂(Measure.pi fun _ : Fin n => π) =
        ∑ α ∈ multiIdx n D, cα α * ∫ θ, Atil π s r α θ * (MvPolynomial.coeff d f *
          ∏ e, phiH (α e) (d e) (edgeVar θ e / Real.sqrt n)) ∂(Measure.pi fun _ : Fin n => π) := by
      intro d hd
      have hβ : absIdx (⇑d) ≤ D := by
        have := MvPolynomial.le_totalDegree hd
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
        exact this.trans hf
      have hm := mon π hmom D s hs r (⇑d) hβ
      simp only [Pi.zero_apply]
      rw [show (fun θ : Fin n → ℝ => θ r * (MvPolynomial.coeff d f *
          ∏ e, phiH 0 (d e) (edgeVar θ e / Real.sqrt n))) = fun θ => MvPolynomial.coeff d f *
          (θ r * ∏ e, phiH 0 (d e) (edgeVar θ e / Real.sqrt n)) by funext θ; ring,
        integral_const_mul, hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [show (fun θ : Fin n → ℝ => Atil π s r α θ * (MvPolynomial.coeff d f *
          ∏ e, phiH (α e) (d e) (edgeVar θ e / Real.sqrt n))) = fun θ => MvPolynomial.coeff d f *
          (Atil π s r α θ * ∏ e, phiH (α e) (d e) (edgeVar θ e / Real.sqrt n)) by funext θ; ring,
        integral_const_mul]
      ring
    rw [Finset.sum_congr rfl hmon, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum, Finset.mul_sum]
    intro d _
    exact intθ π hmom ((Atil_PG π s hs r α).mul ((PG.const _).mul (phiProd_PG α d).1))
      ((Atil_meas π s hs r α).aestronglyMeasurable.mul
        (continuous_const.mul (phiProd_PG α d).2).aestronglyMeasurable)
  · intro d _
    exact intθ π hmom ((PG.eval r).mul ((PG.const _).mul (phiProd_PG 0 d).1))
      ((continuous_apply r).mul (continuous_const.mul (phiProd_PG 0 d).2)).aestronglyMeasurable
theorem cert_main (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s) (f : MvPolynomial (Edge n) ℝ)
    (hf : f.totalDegree ≤ D) :
    ENNReal.ofReal (m2 π - ∑ α ∈ multiIdx n D,
        (∫ w, (Aaux π s r α w) ^ 2 ∂(chanLaw π n)) / ((n : ℝ) ^ absIdx α * (factIdx α : ℝ))) ≤
      ∫⁻ w, ENNReal.ofReal ((MvPolynomial.eval (obs w.1 w.2) f - w.1 r) ^ 2) ∂(modelLaw π n) := by
  set μθ := Measure.pi fun _ : Fin n => π with hμθ
  set γE := Measure.pi fun _ : Edge n => gaussianReal 0 1 with hγE
  have hT : ∑ α ∈ multiIdx n D,
      (∫ w, (Aaux π s r α w) ^ 2 ∂(chanLaw π n)) / ((n : ℝ) ^ absIdx α * (factIdx α : ℝ)) =
      ∑ α ∈ multiIdx n D, cα α ^ 2 * ∫ θ, (Atil π s r α θ) ^ 2 ∂μθ := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Aaux_sq π hmom s hs r α, calpha_sq]; ring
  rw [hT]
  set V : (Fin n → ℝ) → ℝ := fun θ => ∑ α ∈ multiIdx n D, (bco f α θ) ^ 2 -
    2 * (θ r * bco f 0 θ) + (θ r) ^ 2 with hV
  have hAm : ∀ α, AEStronglyMeasurable (Atil π s r α) μθ :=
    fun α => (Atil_meas π s hs r α).aestronglyMeasurable
  have hbint2 : ∀ α, Integrable (fun θ => (bco f α θ) ^ 2) μθ := fun α =>
    intθ π hmom ((bco_PG f α).1.pow 2) ((bco_PG f α).2.pow 2).aestronglyMeasurable
  have hθb : Integrable (fun θ : Fin n → ℝ => θ r * bco f 0 θ) μθ :=
    intθ π hmom ((PG.eval r).mul (bco_PG f 0).1)
      ((continuous_apply r).mul (bco_PG f 0).2).aestronglyMeasurable
  have hθ2 : Integrable (fun θ : Fin n → ℝ => (θ r) ^ 2) μθ :=
    intθ π hmom ((PG.eval r).pow 2) ((continuous_apply r).pow 2).aestronglyMeasurable
  have hVint : Integrable V μθ :=
    ((integrable_finsetSum _ fun α _ => hbint2 α).sub (hθb.const_mul 2)).add hθ2
  have hm2 : ∫ θ, (θ r) ^ 2 ∂μθ = m2 π := by
    have h := integral_comp_eval (X := fun _ : Fin n => ℝ) (μ := fun _ : Fin n => π) (i := r)
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [hμθ]; exact h
  have hVval : ∫ θ, V θ ∂μθ = ∑ α ∈ multiIdx n D, ∫ θ, (bco f α θ) ^ 2 ∂μθ -
      2 * ∫ θ, θ r * bco f 0 θ ∂μθ + m2 π := by
    have hS : Integrable (fun θ => ∑ α ∈ multiIdx n D, (bco f α θ) ^ 2) μθ :=
      integrable_finsetSum _ fun α _ => hbint2 α
    have h2 : Integrable (fun θ : Fin n → ℝ => 2 * (θ r * bco f 0 θ)) μθ := hθb.const_mul 2
    have h12 : Integrable (fun θ => ∑ α ∈ multiIdx n D, (bco f α θ) ^ 2 -
      2 * (θ r * bco f 0 θ)) μθ := hS.sub h2
    rw [hV, integral_add h12 hθ2, integral_sub hS h2,
      integral_finsetSum _ (fun α _ => hbint2 α), integral_const_mul, hm2]
  have hsq : 0 ≤ ∑ α ∈ multiIdx n D, ∫ θ, (bco f α θ - cα α * Atil π s r α θ) ^ 2 ∂μθ :=
    Finset.sum_nonneg fun α _ => integral_nonneg fun θ => sq_nonneg _
  have hexp : ∀ α, ∫ θ, (bco f α θ - cα α * Atil π s r α θ) ^ 2 ∂μθ =
      ∫ θ, (bco f α θ) ^ 2 ∂μθ - 2 * (cα α * ∫ θ, Atil π s r α θ * bco f α θ ∂μθ) +
        cα α ^ 2 * ∫ θ, (Atil π s r α θ) ^ 2 ∂μθ := by
    intro α
    have hA2 : Integrable (fun θ => (Atil π s r α θ) ^ 2) μθ :=
      intθ π hmom ((Atil_PG π s hs r α).pow 2) ((hAm α).pow 2)
    have hAb : Integrable (fun θ => Atil π s r α θ * bco f α θ) μθ :=
      intθ π hmom ((Atil_PG π s hs r α).mul (bco_PG f α).1)
        ((hAm α).mul (bco_PG f α).2.aestronglyMeasurable)
    rw [show (fun θ => (bco f α θ - cα α * Atil π s r α θ) ^ 2) = fun θ => (bco f α θ) ^ 2 -
      (2 * cα α) * (Atil π s r α θ * bco f α θ) + cα α ^ 2 * (Atil π s r α θ) ^ 2 by
        funext θ; ring]
    have i2 : Integrable (fun θ => (2 * cα α) * (Atil π s r α θ * bco f α θ)) μθ := hAb.const_mul _
    have i3 : Integrable (fun θ => cα α ^ 2 * (Atil π s r α θ) ^ 2) μθ := hA2.const_mul _
    have i12 : Integrable (fun θ => (bco f α θ) ^ 2 - (2 * cα α) * (Atil π s r α θ * bco f α θ)) μθ :=
      (hbint2 α).sub i2
    rw [integral_add i12 i3, integral_sub (hbint2 α) i2, integral_const_mul, integral_const_mul]
    ring
  simp_rw [hexp] at hsq
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsq
  have hnum := numer π hmom D s hs r f hf
  have hVge : m2 π - ∑ α ∈ multiIdx n D, cα α ^ 2 * ∫ θ, (Atil π s r α θ) ^ 2 ∂μθ ≤
      ∫ θ, V θ ∂μθ := by
    rw [hVval, hnum]
    have : ∑ α ∈ multiIdx n D, 2 * (cα α * ∫ θ, Atil π s r α θ * bco f α θ ∂μθ) =
        2 * ∑ α ∈ multiIdx n D, cα α * ∫ θ, Atil π s r α θ * bco f α θ ∂μθ := by
      rw [Finset.mul_sum]
    linarith
  have hinner : ∀ θ : Fin n → ℝ, ENNReal.ofReal (V θ) ≤
      ∫⁻ W, ENNReal.ofReal ((MvPolynomial.eval (obs θ W) f - θ r) ^ 2) ∂γE := by
    intro θ
    have hgP := PG.evalObs f θ
    have hgC := cont_evalObs f θ
    have hint : Integrable (fun W => (MvPolynomial.eval (obs θ W) f - θ r) ^ 2) γE :=
      intE ((hgP.sub (PG.const _)).pow 2) ((hgC.sub continuous_const).pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun W => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hg2 : Integrable (fun W => (MvPolynomial.eval (obs θ W) f) ^ 2) γE :=
      intE (hgP.pow 2) (hgC.pow 2)
    have hg1 : Integrable (fun W => MvPolynomial.eval (obs θ W) f) γE := intE hgP hgC
    rw [show (fun W => (MvPolynomial.eval (obs θ W) f - θ r) ^ 2) = fun W =>
      (MvPolynomial.eval (obs θ W) f) ^ 2 - (2 * θ r) * MvPolynomial.eval (obs θ W) f +
        (θ r) ^ 2 by funext W; ring]
    have j2 : Integrable (fun W => (2 * θ r) * MvPolynomial.eval (obs θ W) f) γE := hg1.const_mul _
    have j12 : Integrable (fun W => (MvPolynomial.eval (obs θ W) f) ^ 2 -
      (2 * θ r) * MvPolynomial.eval (obs θ W) f) γE := hg2.sub j2
    rw [integral_add j12 (integrable_const _), integral_sub hg2 j2, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    have hb0 : bco f 0 θ = ∫ W, MvPolynomial.eval (obs θ W) f ∂γE := by
      unfold bco; simp_rw [hα_zero, mul_one]; rfl
    have hbes := bessel f θ (multiIdx n D)
    rw [hV]; simp only
    rw [hb0] at *
    nlinarith [hbes]
  have hmeas : AEMeasurable (fun w : (Fin n → ℝ) × (Edge n → ℝ) =>
      ENNReal.ofReal ((MvPolynomial.eval (obs w.1 w.2) f - w.1 r) ^ 2)) (μθ.prod γE) := by
    refine (ENNReal.continuous_ofReal.comp ?_).measurable.aemeasurable
    refine (((MvPolynomial.continuous_eval f).comp ?_).sub (continuous_apply r |>.comp continuous_fst)).pow 2
    unfold obs edgeVar; fun_prop
  calc ENNReal.ofReal (m2 π - ∑ α ∈ multiIdx n D, cα α ^ 2 * ∫ θ, (Atil π s r α θ) ^ 2 ∂μθ)
      ≤ ENNReal.ofReal (∫ θ, V θ ∂μθ) := ENNReal.ofReal_le_ofReal hVge
    _ ≤ ∫⁻ θ, ENNReal.ofReal (V θ) ∂μθ := ofReal_int_le hVint
    _ ≤ ∫⁻ θ, ∫⁻ W, ENNReal.ofReal ((MvPolynomial.eval (obs θ W) f - θ r) ^ 2) ∂γE ∂μθ :=
        lintegral_mono hinner
    _ = ∫⁻ w, ENNReal.ofReal ((MvPolynomial.eval (obs w.1 w.2) f - w.1 r) ^ 2) ∂(modelLaw π n) := by
        unfold modelLaw
        rw [lintegral_prod _ hmeas]
end AMPLD_F1
open AMPLowDeg.RankOne AMPLD_F1
theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s) (f : MvPolynomial (Edge n) ℝ)
    (hf : f.totalDegree ≤ D) :
    ENNReal.ofReal (m2 π - ∑ α ∈ multiIdx n D,
        (∫ w, (Aaux π s r α w) ^ 2 ∂(chanLaw π n)) / ((n : ℝ) ^ absIdx α * (factIdx α : ℝ))) ≤
      ∫⁻ w, ENNReal.ofReal ((MvPolynomial.eval (obs w.1 w.2) f - w.1 r) ^ 2) ∂(modelLaw π n) :=
  cert_main π hmom n D r s hs f hf
