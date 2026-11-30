-- Prove2me | solution 1 for MemOracleLB.Optimization.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:49:49.182085+00:00
-- url     : https://prove2.me/submissions/93bfe327-5154-4dcd-a925-d2762f27185c

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.L34

noncomputable section

def eV (m : ℕ) : E (m + 1) := WithLp.toLp 2 (Pi.single (Fin.last m) (1 : ℝ))

def hw {m : ℕ} (x : E (m + 1)) : E (m + 1) := unit (eV m - unit x)

lemma householder_eq {m : ℕ} (x y : E (m + 1)) :
    householder x y = y - (2 * ⟪hw x, y⟫) • hw x := rfl

lemma inner_eq_sum {n : ℕ} (a b : E n) : ⟪a, b⟫ = ∑ l, a l * b l := by
  simp [PiLp.inner_apply, mul_comm]

lemma hw_cases {m : ℕ} (x : E (m + 1)) : hw x = 0 ∨ ‖hw x‖ = 1 := by
  unfold hw unit
  by_cases h : eV m - ‖x‖⁻¹ • x = 0
  · left; simp [h]
  · right; rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h)

def Wm {m : ℕ} (x : E (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun a b => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) a b - 2 * hw x a * hw x b

lemma mul_Wm {m : ℕ} (x : E (m + 1)) (X : Fin (m + 1) → E (m + 1)) :
    (Matrix.of fun a k => X a k) * Wm x = Matrix.of fun a k => householder x (X a) k := by
  ext a k
  simp only [Matrix.mul_apply, Wm, Matrix.of_apply, householder_eq, inner_eq_sum, mul_sub,
    Finset.sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma Wm_mul_self {m : ℕ} (x : E (m + 1)) : Wm x * Wm x = 1 := by
  have hs : (∑ l, hw x l * hw x l) • hw x = hw x := by
    rcases hw_cases x with h | h
    · simp [h]
    · have : ∑ l, hw x l * hw x l = 1 := by
        rw [← inner_eq_sum, real_inner_self_eq_norm_sq, h]; norm_num
      rw [this, one_smul]
  ext a b
  have hb := congrArg (fun v : E (m + 1) => v b) hs
  simp only [PiLp.smul_apply, smul_eq_mul] at hb
  simp only [Matrix.mul_apply, Wm, Matrix.of_apply, Matrix.one_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : ∑ l, 2 * hw x a * hw x l * (2 * hw x l * hw x b) =
      4 * hw x a * ((∑ l, hw x l * hw x l) * hw x b) := by
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this, hb]
  split_ifs <;> ring

lemma det_Wm_ne {m : ℕ} (x : E (m + 1)) : (Wm x).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (Wm_mul_self x)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

lemma eV_norm (m : ℕ) : ‖eV m‖ = 1 := by
  simp [eV]

lemma householder_self {m : ℕ} (x : E (m + 1)) (hx : x ≠ 0) :
    householder x x = ‖x‖ • eV m := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set v := unit x with hv
  have hvn : ‖v‖ = 1 := by
    rw [hv, unit, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hxn
  have hxv : x = ‖x‖ • v := by rw [hv, unit, smul_smul, mul_inv_cancel₀ hxn, one_smul]
  rw [householder_eq]
  by_cases hd : eV m - v = 0
  · have : hw x = 0 := by show unit (eV m - v) = 0; rw [hd]; simp [unit]
    rw [this]; simp only [inner_zero_left, mul_zero, zero_smul, sub_zero]
    rw [sub_eq_zero.1 hd] at *; exact hxv
  · set d := eV m - v with hdd
    have hwd : hw x = ‖d‖⁻¹ • d := rfl
    have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
    have hdv : ‖d‖ ^ 2 = -2 * ⟪d, v⟫ := by
      rw [← real_inner_self_eq_norm_sq, hdd]
      simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hvn, eV_norm,
        real_inner_comm (eV m) v]
      ring
    have hdv0 : ⟪d, v⟫ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdv; exact hdn (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hdv)
    have key : (2 * ⟪hw x, x⟫) • hw x = (-‖x‖) • d := by
      rw [hwd, inner_smul_left, smul_smul]
      conv_lhs => rw [hxv]
      rw [inner_smul_right]
      congr 1
      have h2 : ‖d‖⁻¹ * ‖d‖⁻¹ = (-2 * ⟪d, v⟫)⁻¹ := by rw [← hdv]; field_simp
      calc 2 * (‖d‖⁻¹ * (‖x‖ * ⟪d, v⟫)) * ‖d‖⁻¹
          = 2 * ‖x‖ * ⟪d, v⟫ * (‖d‖⁻¹ * ‖d‖⁻¹) := by ring
        _ = -‖x‖ := by rw [h2]; field_simp
    rw [key, hdd]
    nth_rewrite 1 [hxv]
    module

lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    simp_all [Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg, mul_pos, Real.sign_zero]

lemma det_insert {m : ℕ} (r : Fin (m + 1)) (x : E (m + 1)) (hx : x ≠ 0)
    (rest : Fin m → E (m + 1)) :
    Matrix.det (fun a b => (Fin.insertNth r x rest : Fin (m + 1) → E (m + 1)) a b) * (Wm x).det
      = (-1) ^ (r.val + m) * ‖x‖ *
        Matrix.det (fun a k => perpendicularCoordinates x (rest a) k) := by
  have h1 := mul_Wm x (Fin.insertNth r x rest)
  have h2 : Matrix.det (fun a b => (Fin.insertNth r x rest : Fin (m + 1) → E (m + 1)) a b) * (Wm x).det
      = Matrix.det (Matrix.of fun a k => householder x ((Fin.insertNth r x rest :
          Fin (m + 1) → E (m + 1)) a) k) := by
    rw [← h1, Matrix.det_mul]; rfl
  rw [h2, Matrix.det_succ_row _ r, Finset.sum_eq_single (Fin.last m)]
  · simp only [Matrix.of_apply, Fin.insertNth_apply_same, householder_self x hx, eV,
      PiLp.smul_apply, smul_eq_mul, Fin.val_last, Pi.single_eq_same, mul_one]
    congr 1
    rw [Fin.succAbove_last]
    congr 1
    ext a k
    simp [Matrix.submatrix, perpendicularCoordinates, Fin.insertNth_apply_succAbove]
  · intro k _ hk
    simp [householder_self x hx, eV, Pi.single_apply, hk]
  · simp

lemma sign_rel {m : ℕ} (r : Fin (m + 1)) (x : E (m + 1)) (hx : x ≠ 0) :
    ∃ c : ℝ, Real.sign c ≠ 0 ∧ ∀ rest : Fin m → E (m + 1),
      determinantSign (Fin.insertNth r x rest : Fin (m + 1) → E (m + 1)) =
        Real.sign c * determinantSign (fun a => perpendicularCoordinates x (rest a)) := by
  refine ⟨(-1) ^ (r.val + m) * ‖x‖ / (Wm x).det, ?_, fun rest => ?_⟩
  · rw [Ne, Real.sign_eq_zero_iff]
    have := det_Wm_ne x
    have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    positivity
  · have h := det_insert r x hx rest
    have hd := det_Wm_ne x
    have : Matrix.det (fun a b => (Fin.insertNth r x rest : Fin (m + 1) → E (m + 1)) a b) =
        (-1) ^ (r.val + m) * ‖x‖ / (Wm x).det *
          Matrix.det (fun a k => perpendicularCoordinates x (rest a) k) := by
      field_simp; linarith [h]
    unfold determinantSign
    rw [this, real_sign_mul]

lemma sign_rel_iff {m : ℕ} (r : Fin (m + 1)) (x : E (m + 1)) (hx : x ≠ 0) (j : Fin m)
    (rest : Fin m → E (m + 1)) (z : E (m + 1)) :
    (determinantSign (Fin.insertNth r x rest : Fin (m + 1) → E (m + 1)) ≠
      determinantSign (Fin.insertNth r x (Function.update rest j z) : Fin (m + 1) → E (m + 1))) ↔
    (determinantSign (fun a => perpendicularCoordinates x (rest a)) ≠
      determinantSign (Function.update (fun a => perpendicularCoordinates x (rest a)) j
        (perpendicularCoordinates x z))) := by
  obtain ⟨c, hc, hrel⟩ := sign_rel r x hx
  rw [hrel, hrel]
  have : (fun a => perpendicularCoordinates x (Function.update rest j z a)) =
      Function.update (fun a => perpendicularCoordinates x (rest a)) j
        (perpendicularCoordinates x z) := by
    ext1 a; by_cases ha : a = j <;> simp [ha, Function.update_of_ne]
  rw [this]
  constructor
  · intro h h'; exact h (by rw [h'])
  · intro h h'; exact h (mul_left_cancel₀ hc h')

lemma measurable_realSign : Measurable Real.sign := by
  show Measurable (fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0)
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma measurable_detSign {d : ℕ} : Measurable (fun X : Fin d → E d => determinantSign X) := by
  unfold determinantSign
  refine measurable_realSign.comp ?_
  apply Continuous.measurable
  fun_prop

lemma measurable_perp {m : ℕ} (x : E (m + 1)) : Measurable (perpendicularCoordinates x) := by
  apply Continuous.measurable
  unfold perpendicularCoordinates householder
  fun_prop

lemma measurableSet_flip {d : ℕ} (i : Fin d) :
    MeasurableSet {p : (Fin d → E d) × E d |
      determinantSign p.1 ≠ determinantSign (Function.update p.1 i p.2)} :=
  (measurableSet_eq_fun (measurable_detSign.comp measurable_fst)
    (measurable_detSign.comp measurable_update')).compl

theorem flip_succAbove {m : ℕ} (μ : Fin (m + 1) → Measure (E (m + 1)))
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i {0} = 0) (r : Fin (m + 1)) (j : Fin m) :
    Integrable (fun x => flip (exposedLaws μ r x) j) (μ r) ∧
    ∫ x, flip (exposedLaws μ r x) j ∂(μ r) = flip μ (r.succAbove j) := by
  classical
  set ρ : Measure (Fin m → E (m + 1)) := Measure.pi (fun k => μ (r.succAbove k)) with hρ
  set i := r.succAbove j with hi
  set ins : E (m + 1) × (Fin m → E (m + 1)) → (Fin (m + 1) → E (m + 1)) :=
    fun q => Fin.insertNth r q.1 q.2 with hins_def
  have hins : Measurable ins :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => E (m + 1)) r).symm.measurable
  set T : Set (E (m + 1) × ((Fin m → E (m + 1)) × E (m + 1))) :=
    {q | determinantSign (ins (q.1, q.2.1)) ≠
      determinantSign (ins (q.1, Function.update q.2.1 j q.2.2))} with hT_def
  have hT : MeasurableSet T := by
    refine (measurableSet_eq_fun (measurable_detSign.comp (hins.comp ?_))
      (measurable_detSign.comp (hins.comp ?_))).compl
    · exact measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    · exact measurable_fst.prodMk (measurable_update'.comp measurable_snd)
  set g : E (m + 1) → ℝ≥0∞ := fun x => (ρ.prod (μ i)) (Prod.mk x ⁻¹' T) with hg_def
  have hgm : Measurable g := measurable_measure_prodMk_left hT
  have hg1 : ∀ x, g x ≤ 1 := fun x => by
    calc g x ≤ (ρ.prod (μ i)) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  -- Step 1: flip μ i via the product decomposition
  have hG : MeasurePreserving
      (fun q : E (m + 1) × ((Fin m → E (m + 1)) × E (m + 1)) => (ins (q.1, q.2.1), q.2.2))
      ((μ r).prod (ρ.prod (μ i))) ((Measure.pi μ).prod (μ i)) := by
    have he := (measurePreserving_piFinSuccAbove μ r).symm
    have h2 := (he.prod (MeasurePreserving.id (μ i))).comp
      (measurePreserving_prodAssoc (μ r) ρ (μ i)).symm
    exact h2
  have hstep1 : flip μ i = (∫⁻ x, g x ∂(μ r)).toReal := by
    unfold flip
    rw [measureReal_def, ← hG.measure_preimage (measurableSet_flip i).nullMeasurableSet,
      Measure.prod_apply ((measurableSet_flip i).preimage hG.measurable)]
    congr 1
    refine lintegral_congr fun x => ?_
    congr 1
    ext q
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hT_def, hins_def]
    rw [Fin.insertNth_update]
  -- Step 2: pointwise identification for x ≠ 0
  have hstep2 : ∀ x : E (m + 1), x ≠ 0 → flip (exposedLaws μ r x) j = (g x).toReal := by
    intro x hx
    have hP := measurable_perp x
    haveI : ∀ k, IsProbabilityMeasure ((μ (r.succAbove k)).map (perpendicularCoordinates x)) :=
      fun k => Measure.isProbabilityMeasure_map hP.aemeasurable
    have hpi : Measure.pi (exposedLaws μ r x) =
        ρ.map (fun rest k => perpendicularCoordinates x (rest k)) := by
      rw [hρ, Measure.pi_map_pi (fun k => hP.aemeasurable)]; rfl
    have hF : Measurable (fun rest : Fin m → E (m + 1) => fun k => perpendicularCoordinates x (rest k)) :=
      measurable_pi_lambda _ fun k => hP.comp (measurable_pi_apply k)
    unfold flip
    rw [hpi]
    have hj : exposedLaws μ r x j = (μ i).map (perpendicularCoordinates x) := rfl
    rw [hj, Measure.map_prod_map _ _ hF hP, measureReal_def,
      Measure.map_apply (hF.prodMap hP) (measurableSet_flip j)]
    congr 2
    ext q
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Prod.map_fst, Prod.map_snd, hT_def, hins_def]
    exact (sign_rel_iff r x hx j q.1 q.2).symm
  have hae : (fun x => flip (exposedLaws μ r x) j) =ᵐ[μ r] fun x => (g x).toReal := by
    have : ∀ᵐ x ∂(μ r), x ≠ 0 := by
      rw [ae_iff]; simpa using h0 r
    filter_upwards [this] with x hx using hstep2 x hx
  have hint : Integrable (fun x => (g x).toReal) (μ r) := by
    refine Integrable.of_bound (C := 1) hgm.ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg1 x)
  refine ⟨hint.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_toReal hgm.aemeasurable
    (ae_of_all _ fun x => lt_of_le_of_lt (hg1 x) ENNReal.one_lt_top), hstep1]

end

end MemOracleLB.Optimization.L34

open MemOracleLB.Optimization MemOracleLB.Optimization.L34 in
theorem solution {m : ℕ} (hm : 1 ≤ m)
    (μ : Fin (m + 1) → Measure (E (m + 1)))
    [∀ i, IsProbabilityMeasure (μ i)] (hdensity : ∀ i, HasDensity (μ i)) :
    (∀ r : Fin (m + 1),
      Integrable (fun x => averageFlip (exposedLaws μ r x)) (μ r) ∧
      (∫ x, averageFlip (exposedLaws μ r x) ∂μ r) =
        (∑ j : Fin m, flip μ (r.succAbove j)) / m ∧
      (∑ j : Fin m, flip μ (r.succAbove j)) / m =
        ((m + 1 : ℝ) * averageFlip μ - flip μ r) / m) ∧
    ((∑ r, ∫ x, averageFlip (exposedLaws μ r x) ∂μ r) / (m + 1 : ℝ) =
      averageFlip μ) := by
  have h0 : ∀ i, μ i {0} = 0 := by
    intro i
    haveI : Nontrivial (E (m + 1)) := by
      refine ⟨⟨WithLp.toLp 2 (Pi.single 0 1), 0, fun h => ?_⟩⟩
      have := congrArg (fun v : E (m + 1) => v 0) h
      simp at this
    exact hdensity i (measure_singleton 0)
  have hF := flip_succAbove μ h0
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have key : ∀ r : Fin (m + 1),
      Integrable (fun x => averageFlip (exposedLaws μ r x)) (μ r) ∧
      (∫ x, averageFlip (exposedLaws μ r x) ∂μ r) =
        (∑ j : Fin m, flip μ (r.succAbove j)) / m := by
    intro r
    have hI : ∀ j, Integrable (fun x => flip (exposedLaws μ r x) j) (μ r) := fun j => (hF r j).1
    unfold averageFlip
    constructor
    · exact (integrable_finset_sum _ fun j _ => hI j).div_const _
    · rw [integral_div, integral_finset_sum _ (fun j _ => hI j)]
      congr 1
      exact Finset.sum_congr rfl fun j _ => (hF r j).2
  have hsum : ∀ r : Fin (m + 1),
      ∑ j : Fin m, flip μ (r.succAbove j) = (∑ i, flip μ i) - flip μ r := by
    intro r; rw [Fin.sum_univ_succAbove _ r]; ring
  have hav : (m + 1 : ℝ) * averageFlip μ = ∑ i, flip μ i := by
    unfold averageFlip; push_cast; field_simp
  refine ⟨fun r => ⟨(key r).1, (key r).2, ?_⟩, ?_⟩
  · rw [hsum r, hav]
  · simp_rw [fun r => (key r).2, hsum]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← hav]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
