-- Prove2me | solution 1 for RobustTrust.mva_ge_inv_rank
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:00:51.539778+00:00
-- url     : https://prove2.me/submissions/e2356cb4-26fd-4f66-b0e0-47f18773d90d

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace MvaRankA
open Matrix

variable {B : Type} [MeasurableSpace B]

/-- matrix of pairings -/
noncomputable def Mx (τ : Measure B) {n : ℕ} (v x : Fin n → B → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ m, v i m * x j m ∂τ

lemma int_vx (τ : Measure B) [IsFiniteMeasure τ] (v x : B → ℝ) (hvm : Measurable v)
    (hv : ∀ m, |v m| ≤ 1) (hxm : Measurable x) (hx : ∀ m, |x m| ≤ 1) :
    Integrable (fun m => v m * x m) τ := by
  refine Integrable.of_bound (hvm.mul hxm).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall (fun m => by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [hv m, hx m, abs_nonneg (v m), abs_nonneg (x m)])

lemma Mx_bound (τ : Measure B) [IsProbabilityMeasure τ] {n : ℕ} (v x : Fin n → B → ℝ)
    (hv : ∀ i m, |v i m| ≤ 1) (hx : ∀ j m, |x j m| ≤ 1) (i j : Fin n) :
    |Mx τ v x i j| ≤ 1 := by
  simp only [Mx, Matrix.of_apply]
  have := norm_integral_le_of_norm_le_const (μ := τ) (f := fun m => v i m * x j m) (C := 1)
    (Filter.Eventually.of_forall (fun m => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hv i m, hx j m, abs_nonneg (v i m), abs_nonneg (x j m)]))
  simpa using this

lemma det_bound (τ : Measure B) [IsProbabilityMeasure τ] {n : ℕ} (v x : Fin n → B → ℝ)
    (hv : ∀ i m, |v i m| ≤ 1) (hx : ∀ j m, |x j m| ≤ 1) :
    |(Mx τ v x).det| ≤ n.factorial := by
  have := Matrix.det_le (A := Mx τ v x) (abv := AbsoluteValue.abs) (x := 1)
    (fun i j => Mx_bound τ v x hv hx i j)
  simpa using this

lemma updateCol_Mx (τ : Measure B) {n : ℕ} (v x : Fin n → B → ℝ) (k : Fin n) (x' : B → ℝ) :
    (Mx τ v x).updateCol k (fun i => ∫ m, v i m * x' m ∂τ) = Mx τ v (Function.update x k x') := by
  ext i j
  simp only [Matrix.updateCol_apply, Mx, Matrix.of_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

lemma gram_det_ne (τ : Measure B) [IsProbabilityMeasure τ] {n : ℕ} (v : Fin n → B → ℝ)
    (hvm : ∀ i, Measurable (v i)) (hv : ∀ i m, |v i m| ≤ 1)
    (hind : ∀ a : Fin n → ℝ, (fun m => ∑ i, a i * v i m) =ᵐ[τ] 0 → a = 0) :
    (Mx τ v v).det ≠ 0 := by
  intro h
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hsq : ∫ m, (∑ i, a i * v i m) ^ 2 ∂τ = 0 := by
    have e : ∀ m, (∑ i, a i * v i m) ^ 2 = ∑ i, ∑ j, a i * a j * (v i m * v j m) := by
      intro m; rw [sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
    simp_rw [e]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (int_vx τ _ _ (hvm i) (hv i) (hvm j) (hv j)).const_mul _))]
    have : ∀ i, ∫ m, ∑ j, a i * a j * (v i m * v j m) ∂τ = a i * (Mx τ v v *ᵥ a) i := by
      intro i
      rw [integral_finsetSum _ (fun j _ => (int_vx τ _ _ (hvm i) (hv i) (hvm j) (hv j)).const_mul _)]
      simp only [Matrix.mulVec, dotProduct, Mx, Matrix.of_apply, Finset.mul_sum]
      congr 1; funext j; rw [integral_const_mul]; ring
    simp_rw [this, ha]
    simp
  have hint : Integrable (fun m => (∑ i, a i * v i m) ^ 2) τ := by
    have e : (fun m => (∑ i, a i * v i m) ^ 2) = fun m => ∑ i, ∑ j, a i * a j * (v i m * v j m) := by
      funext m; rw [sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j; ring
    rw [e]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (int_vx τ _ _ (hvm i) (hv i) (hvm j) (hv j)).const_mul _))
  have hae := (integral_eq_zero_iff_of_nonneg (fun m => sq_nonneg _) hint).1 hsq
  apply ha0
  apply hind
  filter_upwards [hae] with m hm
  simpa using hm

/-- Auerbach-type biorthogonal system with slack. -/
lemma auerbach (τ : Measure B) [IsProbabilityMeasure τ] {n : ℕ} (v : Fin n → B → ℝ)
    (hvm : ∀ i, Measurable (v i)) (hv : ∀ i m, |v i m| ≤ 1)
    (hind : ∀ a : Fin n → ℝ, (fun m => ∑ i, a i * v i m) =ᵐ[τ] 0 → a = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → B → ℝ), (∀ j, Measurable (x j)) ∧
      (∀ j m, |x j m| ≤ 1) ∧ IsUnit A.det ∧
      (∀ j k, ∫ m, (∑ i, A⁻¹ k i * v i m) * x j m ∂τ = if k = j then 1 else 0) ∧
      (∀ k, ∫ m, |∑ i, A⁻¹ k i * v i m| ∂τ ≤ 1 + δ) := by
  classical
  set X : Set (Fin n → B → ℝ) := {x | (∀ j, Measurable (x j)) ∧ ∀ j m, |x j m| ≤ 1} with hX
  set Dset := (fun x => |(Mx τ v x).det|) '' X with hD
  have hbdd : BddAbove Dset := ⟨n.factorial, by
    rintro _ ⟨x, hx, rfl⟩; exact det_bound τ v x hv hx.2⟩
  have hvX : v ∈ X := ⟨hvm, hv⟩
  set S := sSup Dset with hS
  have hG0 : 0 < |(Mx τ v v).det| := abs_pos.2 (gram_det_ne τ v hvm hv hind)
  have hSpos : 0 < S := lt_of_lt_of_le hG0 (le_csSup hbdd ⟨v, hvX, rfl⟩)
  have hlt : S / (1 + δ) < S := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  obtain ⟨_, ⟨x, hxX, rfl⟩, hxS⟩ := exists_lt_of_lt_csSup (⟨_, v, hvX, rfl⟩ : Dset.Nonempty) hlt
  set A := Mx τ v x with hA
  have hGpos : 0 < |A.det| := lt_of_le_of_lt (div_nonneg hSpos.le (by linarith)) hxS
  have hdet : A.det ≠ 0 := abs_pos.1 hGpos
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨A, x, hxX.1, hxX.2, hunit, ?_, ?_⟩
  · intro j k
    have e : ∀ m, (∑ i, A⁻¹ k i * v i m) * x j m = ∑ i, A⁻¹ k i * (v i m * x j m) := by
      intro m; rw [Finset.sum_mul]; congr 1; funext i; ring
    simp_rw [e]
    rw [integral_finsetSum _ (fun i _ => (int_vx τ _ _ (hvm i) (hv i) (hxX.1 j) (hxX.2 j)).const_mul _)]
    simp_rw [integral_const_mul]
    have : (A⁻¹ * A) k j = ∑ i, A⁻¹ k i * ∫ m, v i m * x j m ∂τ := by
      rw [Matrix.mul_apply]; rfl
    rw [← this, Matrix.nonsing_inv_mul A hunit, Matrix.one_apply]
  · intro k
    set wk := fun m => ∑ i, A⁻¹ k i * v i m with hwk
    have hwkm : Measurable wk := Finset.measurable_sum _ (fun i _ => (hvm i).const_mul _)
    set x' : B → ℝ := fun m => if 0 ≤ wk m then 1 else -1 with hx'
    have hx'm : Measurable x' :=
      Measurable.ite (measurableSet_le measurable_const hwkm) measurable_const measurable_const
    have hx'b : ∀ m, |x' m| ≤ 1 := by intro m; simp only [hx']; split_ifs <;> simp
    have e1 : ∀ m, |wk m| = ∑ i, A⁻¹ k i * (v i m * x' m) := by
      intro m
      have : |wk m| = wk m * x' m := by
        simp only [hx']; split_ifs with h
        · rw [abs_of_nonneg h, mul_one]
        · rw [abs_of_neg (not_le.1 h), mul_neg_one]
      rw [this, hwk, Finset.sum_mul]; congr 1; funext i; ring
    show ∫ m, |wk m| ∂τ ≤ 1 + δ
    rw [show (fun m => |wk m|) = fun m => ∑ i, A⁻¹ k i * (v i m * x' m) from funext e1]
    rw [integral_finsetSum _ (fun i _ => (int_vx τ _ _ (hvm i) (hv i) hx'm hx'b).const_mul _)]
    simp_rw [integral_const_mul]
    set u : Fin n → ℝ := fun i => ∫ m, v i m * x' m ∂τ with hu
    have e2 : ∑ i, A⁻¹ k i * u i = (A⁻¹ *ᵥ u) k := rfl
    have e3 : A⁻¹ *ᵥ u = A.det⁻¹ • A.cramer u := by
      rw [Matrix.inv_def, Matrix.cramer_eq_adjugate_mulVec, Matrix.smul_mulVec,
        Ring.inverse_eq_inv']
    have e4 : A.cramer u k = (Mx τ v (Function.update x k x')).det := by
      rw [Matrix.cramer_apply, hA, updateCol_Mx]
    have hupd : Function.update x k x' ∈ X := by
      refine ⟨fun j => ?_, fun j m => ?_⟩
      · by_cases h : j = k
        · subst h; simpa using hx'm
        · simpa [h] using hxX.1 j
      · by_cases h : j = k
        · subst h; simpa using hx'b m
        · simpa [h] using hxX.2 j m
    have hle : |(Mx τ v (Function.update x k x')).det| ≤ S := le_csSup hbdd ⟨_, hupd, rfl⟩
    rw [e2, e3, Pi.smul_apply, smul_eq_mul, e4]
    calc A.det⁻¹ * (Mx τ v (Function.update x k x')).det
        ≤ |A.det⁻¹ * (Mx τ v (Function.update x k x')).det| := le_abs_self _
      _ = |(Mx τ v (Function.update x k x')).det| / |A.det| := by
          rw [abs_mul, abs_inv]; ring
      _ ≤ S / |A.det| := div_le_div_of_nonneg_right hle hGpos.le
      _ ≤ 1 + δ := by
          rw [div_le_iff₀ hGpos]
          rw [div_lt_iff₀ (by linarith)] at hxS
          nlinarith

end MvaRankA

namespace MvaRank
open RobustTrust

variable {Ω : Type} [Fintype Ω]

lemma cont_coord (ω : Ω) : Continuous (fun a : Belief Ω => a.1 ω) :=
  (continuous_apply ω).comp continuous_subtype_val

lemma meas_coord (ω : Ω) : Measurable (fun a : Belief Ω => a.1 ω) := (cont_coord ω).measurable

lemma coord_mem (a : Belief Ω) (ω : Ω) : a.1 ω ∈ Icc (0:ℝ) 1 :=
  ⟨a.2.1 ω, by
    have h := a.2.2
    rw [← h]
    exact Finset.single_le_sum (fun i _ => a.2.1 i) (Finset.mem_univ ω)⟩

lemma integrable_coord (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (c : ℝ) :
    Integrable (fun s : Belief Ω => s.1 ω - c) τ := by
  refine Integrable.sub ?_ (integrable_const c)
  refine Integrable.of_bound (meas_coord ω).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(coord_mem s ω).1, (coord_mem s ω).2])

lemma integrable_coord0 (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    Integrable (fun s : Belief Ω => s.1 ω) τ :=
  (integrable_coord τ ω 0).congr (Filter.Eventually.of_forall (fun s => by simp))

/-- Real value of the message law. -/
lemma msgLaw_real (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (β : ReportStrat Ω) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    (msgLaw τ α β A).toReal = α * (τ A).toReal + (1 - α) * ∫ s, (β.1 s A).toReal ∂τ := by
  haveI := β.2
  unfold msgLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.bind_apply hA β.1.aemeasurable, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (by linarith [hα.2])]
    congr 2
    rw [integral_toReal]
    · exact (β.1.measurable_coe hA).aemeasurable
    · exact Filter.Eventually.of_forall (fun s => measure_lt_top _ _)
  · refine ne_top_of_le_ne_top (ENNReal.one_ne_top) ?_
    calc ∫⁻ s, β.1 s A ∂τ ≤ ∫⁻ _s, 1 ∂τ := lintegral_mono (fun s => prob_le_one)
      _ = 1 := by simp

/-- Uninformativeness in terms of the centred coordinates. -/
lemma uninf_iff (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) :
    IsUninformative τ α β μ₀ ↔ ∀ (ω : Ω) (A : Set (Belief Ω)), MeasurableSet A →
      α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α) * ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ = 0 := by
  haveI := β.2
  have key : ∀ (ω : Ω) (A : Set (Belief Ω)), MeasurableSet A →
      (∫ m in A, (μ₀.1 ω) ∂(msgLaw τ α β) -
        (α * ∫ s in A, s.1 ω ∂τ + (1 - α) * ∫ s, s.1 ω * (β.1 s A).toReal ∂τ)) =
      -(α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α) * ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ) := by
    intro ω A hA
    rw [setIntegral_const, smul_eq_mul, measureReal_def, msgLaw_real τ α hα β A hA]
    have hb : ∀ s, (β.1 s A).toReal ∈ Icc (0:ℝ) 1 := fun s =>
      ⟨ENNReal.toReal_nonneg, by
        have := prob_le_one (μ := β.1 s) (s := A)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩
    have i1 : Integrable (fun s : Belief Ω => s.1 ω * (β.1 s A).toReal) τ := by
      refine Integrable.of_bound ((meas_coord ω).mul
        (β.1.measurable_coe hA).ennreal_toReal).aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coord_mem s ω).1,
          abs_of_nonneg (hb s).1]
        nlinarith [(coord_mem s ω).1, (coord_mem s ω).2, (hb s).1, (hb s).2])
    have i2 : Integrable (fun s : Belief Ω => (β.1 s A).toReal) τ := by
      refine Integrable.of_bound (β.1.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb s).1]; exact (hb s).2)
    have e1 : ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ = ∫ s in A, s.1 ω ∂τ - (τ A).toReal * μ₀.1 ω := by
      rw [integral_sub, setIntegral_const, smul_eq_mul, measureReal_def]
      · exact (integrable_coord0 τ ω).integrableOn
      · exact integrable_const _
    have e2 : ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ =
        ∫ s, s.1 ω * (β.1 s A).toReal ∂τ - μ₀.1 ω * ∫ s, (β.1 s A).toReal ∂τ := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
      congr 1; funext s; ring
    rw [e1, e2]; ring
  constructor
  · intro h ω A hA
    have := key ω A hA
    rw [h.2 ω A hA, sub_self] at this
    linarith
  · intro h
    refine ⟨measurable_const, fun ω A hA => ?_⟩
    have := key ω A hA
    rw [h ω A hA, neg_zero] at this
    linarith

lemma y_abs_le (μ₀ : Belief Ω) (s : Belief Ω) (ω : Ω) : |s.1 ω - μ₀.1 ω| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [(coord_mem s ω).1, (coord_mem s ω).2,
    (coord_mem μ₀ ω).1, (coord_mem μ₀ ω).2]

lemma int_yx (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω)
    (x : Belief Ω → ℝ) (hxm : Measurable x) (hx : ∀ s, |x s| ≤ 1) :
    Integrable (fun s => (s.1 ω - μ₀.1 ω) * x s) τ := by
  refine Integrable.of_bound (((meas_coord ω).sub measurable_const).mul hxm).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [y_abs_le μ₀ s ω, hx s, abs_nonneg (x s), abs_nonneg (s.1 ω - μ₀.1 ω)])

/-- An explicit uninformative report kernel from a biorthogonal system. -/
lemma kernel_of_system (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ]
    (hbar : ∀ ω, ∫ s, s.1 ω ∂τ = μ₀.1 ω)
    (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (κ : ℝ) (hκ0 : 0 ≤ κ) (hακ : (1 - α) * κ = α)
    {n : ℕ} (w x : Fin n → Belief Ω → ℝ) (hwm : ∀ k, Measurable (w k))
    (hwi : ∀ k, Integrable (w k) τ) (hw0 : ∀ k, ∫ m, w k m ∂τ = 0)
    (hxm : ∀ k, Measurable (x k)) (hx : ∀ k s, |x k s| ≤ 1)
    (hκ : κ * ∑ k, ∫ m, |w k m| ∂τ ≤ 1)
    (hspan : ∀ ω, (fun s : Belief Ω => s.1 ω - μ₀.1 ω) =ᵐ[τ]
      fun m => ∑ k, (∫ s, (s.1 ω - μ₀.1 ω) * x k s ∂τ) * w k m) :
    ∃ β : ReportStrat Ω, IsUninformative τ α β μ₀ := by
  classical
  set r := 1 - κ * ∑ k, ∫ m, |w k m| ∂τ with hr
  have hr0 : 0 ≤ r := by linarith
  set b : Belief Ω → Belief Ω → ℝ := fun s m => κ * ∑ k, (|w k m| - x k s * w k m) + r with hb
  have hb0 : ∀ s m, 0 ≤ b s m := by
    intro s m
    have : ∀ k, 0 ≤ |w k m| - x k s * w k m := by
      intro k
      have h1 : x k s * w k m ≤ |x k s * w k m| := le_abs_self _
      rw [abs_mul] at h1
      nlinarith [hx k s, abs_nonneg (w k m)]
    simp only [hb]
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => this k)
    positivity
  have hbm : Measurable (Function.uncurry b) := by
    simp only [hb, Function.uncurry_def]
    refine Measurable.add (Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _)
      measurable_const
    exact ((hwm k).comp measurable_snd).abs.sub (((hxm k).comp measurable_fst).mul
      ((hwm k).comp measurable_snd))
  have hbi : ∀ s, Integrable (b s) τ := by
    intro s
    simp only [hb]
    refine Integrable.add (Integrable.const_mul (integrable_finset_sum _ fun k _ => ?_) _)
      (integrable_const _)
    exact (hwi k).abs.sub ((hwi k).const_mul _)
  -- integral of b over a set
  have hbA : ∀ s (A : Set (Belief Ω)), ∫ m in A, b s m ∂τ =
      (κ * ∑ k, ∫ m in A, |w k m| ∂τ + r * (τ A).toReal) -
        κ * ∑ k, x k s * ∫ m in A, w k m ∂τ := by
    intro s A
    have hI : Integrable (fun m => κ * ∑ k, (|w k m| - x k s * w k m)) τ :=
      (integrable_finset_sum (f := fun k m => |w k m| - x k s * w k m) _
        fun k _ => (hwi k).abs.sub ((hwi k).const_mul _)).const_mul _
    simp only [hb]
    rw [integral_add hI.integrableOn (integrable_const _).integrableOn,
      integral_const_mul, integral_finset_sum (f := fun k m => |w k m| - x k s * w k m) _ (fun k _ =>
        ((hwi k).abs.sub ((hwi k).const_mul (x k s))).integrableOn), setIntegral_const, smul_eq_mul,
      measureReal_def]
    have : ∀ k, ∫ m in A, (|w k m| - x k s * w k m) ∂τ =
        ∫ m in A, |w k m| ∂τ - x k s * ∫ m in A, w k m ∂τ := by
      intro k
      rw [integral_sub (hwi k).abs.integrableOn ((hwi k).const_mul _).integrableOn,
        integral_const_mul]
    simp_rw [this, Finset.sum_sub_distrib]
    ring
  let β' : Kernel (Belief Ω) (Belief Ω) :=
    Kernel.withDensity (Kernel.const (Belief Ω) τ) (fun s m => ENNReal.ofReal (b s m))
  have hβapp : ∀ s A, MeasurableSet A → β' s A = ENNReal.ofReal (∫ m in A, b s m ∂τ) := by
    intro s A hA
    simp only [β']
    rw [Kernel.withDensity_apply _ (show Measurable (Function.uncurry fun s m => ENNReal.ofReal (b s m)) from
      ENNReal.measurable_ofReal.comp hbm), Kernel.const_apply,
      withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal (hbi s).integrableOn
        (Filter.Eventually.of_forall (hb0 s))]
  have hmark : IsMarkovKernel β' := by
    refine ⟨fun s => ⟨?_⟩⟩
    rw [hβapp s univ MeasurableSet.univ, Measure.restrict_univ]
    have := hbA s univ
    simp only [Measure.restrict_univ] at this
    rw [this]
    simp only [hw0, mul_zero, Finset.sum_const_zero, sub_zero, measure_univ,
      ENNReal.toReal_one, mul_one, hr]
    simp
  let β : ReportStrat Ω := ⟨β', hmark⟩
  refine ⟨β, (uninf_iff μ₀ τ α hα β).2 fun ω A hA => ?_⟩
  have hreal : ∀ s, (β.1 s A).toReal = (κ * ∑ k, ∫ m in A, |w k m| ∂τ + r * (τ A).toReal) -
        κ * ∑ k, x k s * ∫ m in A, w k m ∂τ := by
    intro s
    show (β' s A).toReal = _
    rw [hβapp s A hA, ENNReal.toReal_ofReal (setIntegral_nonneg hA (fun m _ => hb0 s m)), hbA]
  simp_rw [hreal]
  set P := κ * ∑ k, ∫ m in A, |w k m| ∂τ + r * (τ A).toReal
  have hy0 : ∫ s, (s.1 ω - μ₀.1 ω) ∂τ = 0 := by
    rw [integral_sub (integrable_coord0 τ ω) (integrable_const _), hbar, integral_const]
    simp
  have hyi := integrable_coord τ ω (μ₀.1 ω)
  have e1 : ∫ s, (s.1 ω - μ₀.1 ω) * (P - κ * ∑ k, x k s * ∫ m in A, w k m ∂τ) ∂τ =
      P * ∫ s, (s.1 ω - μ₀.1 ω) ∂τ -
        κ * ∑ k, (∫ m in A, w k m ∂τ) * ∫ s, (s.1 ω - μ₀.1 ω) * x k s ∂τ := by
    have : (fun s : Belief Ω => (s.1 ω - μ₀.1 ω) * (P - κ * ∑ k, x k s * ∫ m in A, w k m ∂τ)) =
        fun s => P * (s.1 ω - μ₀.1 ω) -
          κ * ∑ k, (∫ m in A, w k m ∂τ) * ((s.1 ω - μ₀.1 ω) * x k s) := by
      funext s; rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · congr 1; funext k; ring
    rw [this, integral_sub (hyi.const_mul _) (Integrable.const_mul (integrable_finset_sum _
      fun k _ => (int_yx μ₀ τ ω (x k) (hxm k) (hx k)).const_mul _) _), integral_const_mul,
      integral_const_mul, integral_finset_sum _ (fun k _ =>
        (int_yx μ₀ τ ω (x k) (hxm k) (hx k)).const_mul _)]
    simp_rw [integral_const_mul]
  have e2 : ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ =
      ∑ k, (∫ s, (s.1 ω - μ₀.1 ω) * x k s ∂τ) * ∫ m in A, w k m ∂τ := by
    rw [integral_congr_ae (ae_restrict_of_ae (hspan ω)), integral_finset_sum _ (fun k _ =>
      ((hwi k).const_mul _).integrableOn)]
    simp_rw [integral_const_mul]
  rw [e1, hy0, e2]
  have e3 : ∑ k, (∫ m in A, w k m ∂τ) * ∫ s, (s.1 ω - μ₀.1 ω) * x k s ∂τ =
      ∑ k, (∫ s, (s.1 ω - μ₀.1 ω) * x k s ∂τ) * ∫ m in A, w k m ∂τ := by
    congr 1; funext k; ring
  rw [e3]
  linear_combination (-(∑ k, (∫ s, (s.1 ω - μ₀.1 ω) * x k s ∂τ) * ∫ m in A, w k m ∂τ)) * hακ

lemma zero_on_support (τ : Measure (Belief Ω)) (g : Belief Ω → ℝ) (hg : Continuous g)
    (h0 : g =ᵐ[τ] 0) (s : Belief Ω) (hs : s ∈ τ.support) : g s = 0 := by
  by_contra hne
  have hU : {x | g x ≠ 0} ∈ nhds s := (isOpen_ne_fun hg continuous_const).mem_nhds hne
  have hpos := (Measure.mem_support_iff_forall s).1 hs _ hU
  have hz : τ {x | g x ≠ 0} = 0 := by
    have := ae_iff.1 h0
    simpa using this
  rw [hz] at hpos
  exact lt_irrefl _ hpos

lemma cont_y (μ₀ : Belief Ω) {n : ℕ} (a : Fin n → ℝ) (ωs : Fin n → Ω) :
    Continuous (fun m : Belief Ω => ∑ i, a i * (m.1 (ωs i) - μ₀.1 (ωs i))) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul ((cont_coord _).sub continuous_const))

/-- selection of an L¹-independent spanning family of centred coordinates -/
lemma select (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ]
    (hbar : ∀ ω, ∫ s, s.1 ω ∂τ = μ₀.1 ω) :
    ∃ (n : ℕ) (ωs : Fin n → Ω), n + 1 ≤ adviceRank τ ∧
      (∀ a : Fin n → ℝ, (fun m : Belief Ω => ∑ i, a i * (m.1 (ωs i) - μ₀.1 (ωs i))) =ᵐ[τ] 0 →
        a = 0) ∧
      ∀ ω, ∃ c : Fin n → ℝ, (fun s : Belief Ω => s.1 ω - μ₀.1 ω) =ᵐ[τ]
        fun m => ∑ i, c i * (m.1 (ωs i) - μ₀.1 (ωs i)) := by
  classical
  set M := adviserSupport τ with hM
  let yr : Ω → (M → ℝ) := fun ω s => s.1.1 ω - μ₀.1 ω
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (range yr)
  have hbfin : b.Finite := (finite_range yr).subset hbsub
  haveI : Finite b := hbfin.to_subtype
  set n := Nat.card b
  let e : Fin n ≃ b := (Finite.equivFin b).symm
  have hex : ∀ i, ∃ ω, yr ω = (e i : M → ℝ) := fun i => hbsub (e i).2
  choose ωs hωs using hex
  let f : Fin n → (M → ℝ) := fun i => (e i : M → ℝ)
  have hfli : LinearIndependent ℝ f := hbli.comp e e.injective
  have hrange : range f = b := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hz; exact ⟨e.symm ⟨z, hz⟩, by simp [f]⟩
  have hfy : ∀ i, f i = yr (ωs i) := fun i => (hωs i).symm
  have hy0 : ∀ ω, ∫ s, (s.1 ω - μ₀.1 ω) ∂τ = 0 := by
    intro ω
    rw [integral_sub (integrable_coord0 τ ω) (integrable_const _), hbar, integral_const]
    simp
  -- from equality on M to a.e.
  have hae : ∀ (g h : Belief Ω → ℝ), (∀ s ∈ M, g s = h s) → g =ᵐ[τ] h := by
    intro g h hgh
    filter_upwards [Measure.support_mem_ae (μ := τ)] with s hs
    exact hgh s hs
  have hspanM : ∀ ω, ∃ c : Fin n → ℝ, ∑ i, c i • f i = yr ω := by
    intro ω
    have : yr ω ∈ Submodule.span ℝ (range f) := by
      rw [hrange, hbspan]; exact Submodule.subset_span ⟨ω, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  refine ⟨n, ωs, ?_, ?_, ?_⟩
  · -- dimension count
    set P := Submodule.span ℝ (Subtype.val '' M) with hP
    let Λ : Module.Dual ℝ P →ₗ[ℝ] (M → ℝ) :=
      { toFun := fun ψ s => ψ ⟨s.1.1, Submodule.subset_span ⟨s.1, s.2, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let sumL : Module.Dual ℝ (Ω → ℝ) := ∑ ω, LinearMap.proj ω
    have hsumL : ∀ z : Ω → ℝ, sumL z = ∑ ω, z ω := by
      intro z; simp [sumL]
    have h1mem : (1 : M → ℝ) ∈ LinearMap.range Λ := by
      refine ⟨sumL ∘ₗ P.subtype, ?_⟩
      funext s
      show sumL s.1.1 = 1
      rw [hsumL]; exact s.1.2.2
    have hfmem : ∀ i, f i ∈ LinearMap.range Λ := by
      intro i
      refine ⟨(LinearMap.proj (ωs i) - μ₀.1 (ωs i) • sumL) ∘ₗ P.subtype, ?_⟩
      funext s
      rw [hfy i]
      show s.1.1 (ωs i) - μ₀.1 (ωs i) * sumL s.1.1 = s.1.1 (ωs i) - μ₀.1 (ωs i)
      rw [hsumL, s.1.2.2, mul_one]
    let F : Fin (n + 1) → (M → ℝ) := Fin.cons 1 f
    have hFli : LinearIndependent ℝ F := by
      refine linearIndependent_fin_cons.2 ⟨hfli, fun h1 => ?_⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
      have hcae : (fun s : Belief Ω => ∑ i, c i * (s.1 (ωs i) - μ₀.1 (ωs i))) =ᵐ[τ] fun _ => 1 := by
        refine hae _ _ (fun s hs => ?_)
        have := congrFun hc ⟨s, hs⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, hfy] at this
        exact this
      have hint := integral_congr_ae hcae
      rw [integral_finsetSum _ (fun i _ => (integrable_coord τ _ _).const_mul _)] at hint
      simp_rw [integral_const_mul, hy0] at hint
      simp at hint
    haveI : FiniteDimensional ℝ (LinearMap.range Λ) := LinearMap.finiteDimensional_range Λ
    have hFmem : ∀ i, F i ∈ LinearMap.range Λ := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [F] using h1mem
      · simpa [F] using hfmem j
    let F' : Fin (n + 1) → LinearMap.range Λ := fun i => ⟨F i, hFmem i⟩
    have hF'li : LinearIndependent ℝ F' :=
      LinearIndependent.of_comp (LinearMap.range Λ).subtype hFli
    have h1 := hF'li.fintype_card_le_finrank
    have h2 := LinearMap.finrank_range_le Λ
    rw [Subspace.dual_finrank_eq] at h2
    simp only [Fintype.card_fin] at h1
    unfold adviceRank
    rw [← hM, ← hP]
    omega
  · intro a ha
    have hz : ∀ s ∈ M, (∑ i, a i * (s.1 (ωs i) - μ₀.1 (ωs i))) = 0 := fun s hs =>
      zero_on_support τ _ (cont_y μ₀ a ωs) ha s hs
    have hsum : ∑ i, a i • f i = 0 := by
      funext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hfy]
      exact hz s.1 s.2
    funext i
    exact Fintype.linearIndependent_iff.1 hfli a hsum i
  · intro ω
    obtain ⟨c, hc⟩ := hspanM ω
    refine ⟨c, hae _ _ (fun s hs => ?_)⟩
    have := congrFun hc ⟨s, hs⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfy] at this
    exact this.symm

open Matrix in
theorem main (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hR : 2 ≤ adviceRank τ) :
    1 / (adviceRank τ : ℝ) ≤ mva τ μ₀ := by
  classical
  obtain ⟨hprob, hpos, hbar⟩ := hτ
  obtain ⟨n, ωs, hnR, hind, hspan⟩ := select μ₀ τ hbar
  set v : Fin n → Belief Ω → ℝ := fun i m => m.1 (ωs i) - μ₀.1 (ωs i) with hv
  have hvm : ∀ i, Measurable (v i) := fun i => (meas_coord _).sub measurable_const
  have hvb : ∀ i m, |v i m| ≤ 1 := fun i m => y_abs_le μ₀ m (ωs i)
  have hvi : ∀ i, Integrable (v i) τ := fun i => integrable_coord τ _ _
  have hv0 : ∀ i, ∫ m, v i m ∂τ = 0 := by
    intro i
    simp only [hv]
    rw [integral_sub (integrable_coord0 τ _) (integrable_const _), hbar, integral_const]
    simp
  set R : ℕ := adviceRank τ with hRdef
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRn : ((n : ℝ) + 1) ≤ R := by exact_mod_cast hnR
  set S := {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ β : ReportStrat Ω, IsUninformative τ α β μ₀}
    with hS
  have hkey : ∀ α : ℝ, 0 < α → α < 1 / R → α ∈ S := by
    intro α hα0 hαR
    have hαR' : α * R < 1 := by rwa [lt_div_iff₀ hRpos] at hαR
    have hα1 : α < 1 := by nlinarith
    have hα : α ∈ Icc (0:ℝ) 1 := ⟨hα0.le, hα1.le⟩
    set κ := α / (1 - α) with hκ
    have h1α : 0 < 1 - α := by linarith
    have hακ : (1 - α) * κ = α := by rw [hκ]; field_simp
    have hκ0 : 0 ≤ κ := div_nonneg hα0.le h1α.le
    have hκn : κ * n < 1 := by
      rw [hκ, div_mul_eq_mul_div, div_lt_one h1α]
      nlinarith
    set δ := (1 - κ * n) / (κ * n + 1) with hδ
    have hκn0 : 0 ≤ κ * n := mul_nonneg hκ0 (Nat.cast_nonneg n)
    have hδpos : 0 < δ := div_pos (by linarith) (by linarith)
    obtain ⟨A, x, hxm, hx, hunit, hbio, hnorm⟩ := MvaRankA.auerbach τ v hvm hvb hind δ hδpos
    set w : Fin n → Belief Ω → ℝ := fun k m => ∑ i, A⁻¹ k i * v i m with hw
    have hwm : ∀ k, Measurable (w k) := fun k =>
      Finset.measurable_sum _ (fun i _ => (hvm i).const_mul _)
    have hwi : ∀ k, Integrable (w k) τ := fun k =>
      integrable_finsetSum _ (fun i _ => (hvi i).const_mul _)
    have hw0 : ∀ k, ∫ m, w k m ∂τ = 0 := by
      intro k
      simp only [hw]
      rw [integral_finsetSum _ (fun i _ => (hvi i).const_mul _)]
      simp_rw [integral_const_mul, hv0, mul_zero, Finset.sum_const_zero]
    have hκsum : κ * ∑ k, ∫ m, |w k m| ∂τ ≤ 1 := by
      calc κ * ∑ k, ∫ m, |w k m| ∂τ ≤ κ * ∑ _k : Fin n, (1 + δ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hnorm k)) hκ0
        _ = κ * n * (1 + δ) := by simp; ring
        _ ≤ 1 := by
            rw [hδ]
            have hpos' : 0 < κ * n + 1 := by linarith
            rw [show κ * n * (1 + (1 - κ * n) / (κ * n + 1)) = 2 * (κ * n) / (κ * n + 1) by
              field_simp; ring]
            rw [div_le_one hpos']
            linarith
    -- v in terms of w
    have hvw : ∀ i m, v i m = ∑ k, A i k * w k m := by
      intro i m
      simp only [hw, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ l, ∑ k, A i k * (A⁻¹ k l * v l m) = (A * A⁻¹) i l * v l m := by
        intro l; rw [Matrix.mul_apply, Finset.sum_mul]; congr 1; funext k; ring
      simp_rw [this, Matrix.mul_nonsing_inv A hunit, Matrix.one_apply]
      simp
    have hspan' : ∀ ω, (fun s : Belief Ω => s.1 ω - μ₀.1 ω) =ᵐ[τ]
        fun m => ∑ k, (∫ s, (s.1 ω - μ₀.1 ω) * x k s ∂τ) * w k m := by
      intro ω
      obtain ⟨c, hc⟩ := hspan ω
      set d : Fin n → ℝ := fun k => ∑ i, c i * A i k with hd
      have hcd : ∀ m, ∑ i, c i * (m.1 (ωs i) - μ₀.1 (ωs i)) = ∑ k, d k * w k m := by
        intro m
        have : ∀ i, c i * (m.1 (ωs i) - μ₀.1 (ωs i)) = ∑ k, c i * A i k * w k m := by
          intro i
          have := hvw i m
          simp only [hv] at this
          rw [this, Finset.mul_sum]; congr 1; funext k; ring
        simp_rw [this]
        rw [Finset.sum_comm]
        congr 1; funext k
        simp only [hd, Finset.sum_mul]
      have hae : (fun s : Belief Ω => s.1 ω - μ₀.1 ω) =ᵐ[τ] fun m => ∑ k, d k * w k m := by
        filter_upwards [hc] with m hm
        rw [hm, hcd]
      have hcoef : ∀ k, ∫ s, (s.1 ω - μ₀.1 ω) * x k s ∂τ = d k := by
        intro k
        have hint : ∀ j, Integrable (fun m => d j * (w j m * x k m)) τ := by
          intro j
          refine ((hwi j).bdd_mul (c := 1) (hxm k).aestronglyMeasurable
            (Filter.Eventually.of_forall (fun m => by
              rw [Real.norm_eq_abs]; exact hx k m)) |>.congr
              (Filter.Eventually.of_forall (fun m => by ring))).const_mul _
        have hae2 : (fun s : Belief Ω => (s.1 ω - μ₀.1 ω) * x k s) =ᵐ[τ]
            fun m => (∑ j, d j * w j m) * x k m := by
          filter_upwards [hae] with m hm; rw [hm]
        rw [integral_congr_ae hae2]
        have e : ∀ m, (∑ j, d j * w j m) * x k m = ∑ j, d j * (w j m * x k m) := by
          intro m; rw [Finset.sum_mul]; congr 1; funext j; ring
        simp_rw [e]
        rw [integral_finsetSum _ (fun j _ => hint j)]
        simp_rw [integral_const_mul]
        have hb' : ∀ j, ∫ m, w j m * x k m ∂τ = if j = k then 1 else 0 := fun j => hbio k j
        simp_rw [hb']
        simp
      filter_upwards [hae] with m hm
      rw [hm]
      simp_rw [hcoef]
    obtain ⟨β, hβ⟩ := kernel_of_system μ₀ τ hbar α hα κ hκ0 hακ w x hwm hwi hw0 hxm hx
      hκsum hspan'
    exact ⟨hα, β, hβ⟩
  have hbdd : BddAbove S := ⟨1, fun a ha => ha.1.2⟩
  by_contra hcon
  push Not at hcon
  set m := max (sSup S) 0 with hm
  have hm1 : m < 1 / R := max_lt hcon (by positivity)
  set α := (m + 1 / R) / 2 with hα
  have hαS : α ∈ S := hkey α (by
    have : 0 ≤ m := le_max_right _ _
    have : 0 < 1 / (R : ℝ) := by positivity
    rw [hα]; linarith) (by rw [hα]; linarith)
  have := le_csSup hbdd hαS
  have : sSup S ≤ m := le_max_left _ _
  have : m < α := by rw [hα]; linarith
  unfold mva at *
  linarith

end MvaRank

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hR : 2 ≤ adviceRank τ) :
    1 / (adviceRank τ : ℝ) ≤ mva τ μ₀ :=
  MvaRank.main μ₀ τ hτ hR
