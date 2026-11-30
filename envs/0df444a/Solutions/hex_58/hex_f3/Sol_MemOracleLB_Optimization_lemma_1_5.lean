-- Prove2me | solution 1 for MemOracleLB.Optimization.lemma_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:54:30.694056+00:00
-- url     : https://prove2.me/submissions/b70c5387-0ee8-4d49-a8b8-b927e99bf0d2

import Mathlib
import Definitions.hex_a2.hex_22.Def_MemOracleLB_Optimization_Partitions
import Theorems.hex_48.hex_14.Thm_MemOracleLB_Optimization_lemma_3_1
import Theorems.hex_18.hex_b2.Thm_MemOracleLB_Optimization_lemma_3_2
import Theorems.hex_aa.hex_e0.Thm_MemOracleLB_Optimization_theorem_3_3

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace


namespace MemOracleLB.Optimization.L15

/-- KL divergence of a conditional law w.r.t. the original law (measurable set). -/
theorem klDiv_cond_of_measurable {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) (h0 : ν s ≠ 0) :
    klDiv (ν[|s]) ν = ENNReal.ofReal (Real.log (1 / ν.real s)) := by
  set c : ℝ≥0∞ := (ν s)⁻¹ with hc
  have hcond : ν[|s] = ν.withDensity (s.indicator (fun _ => c)) := by
    rw [withDensity_indicator hs, withDensity_const, ProbabilityTheory.cond]
  haveI : IsProbabilityMeasure (ν[|s]) := cond_isProbabilityMeasure h0
  have hac : ν[|s] ≪ ν := by rw [hcond]; exact withDensity_absolutelyContinuous _ _
  have hrn : (ν[|s]).rnDeriv ν =ᵐ[ν] s.indicator (fun _ => c) := by
    rw [hcond]; exact Measure.rnDeriv_withDensity ν (measurable_const.indicator hs)
  have hin : ∀ᵐ x ∂(ν[|s]), x ∈ s := by
    rw [ae_iff]
    have : {a | ¬ a ∈ s} = sᶜ := rfl
    rw [this, cond_apply hs]; simp
  have hllr : llr (ν[|s]) ν =ᵐ[ν[|s]] fun _ => Real.log (1 / ν.real s) := by
    filter_upwards [hac.ae_le hrn, hin] with x hx hxs
    rw [llr, hx, Set.indicator_of_mem hxs, hc, ENNReal.toReal_inv, one_div]
    rfl
  have hint : Integrable (llr (ν[|s]) ν) (ν[|s]) :=
    (integrable_const _).congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr]
  simp

/-- Conditioning on any set: replace it by a measurable hull. -/
theorem klDiv_cond_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (s : Set α) (h0 : ν s ≠ 0) :
    klDiv (ν[|s]) ν = ENNReal.ofReal (Real.log (1 / ν.real s)) := by
  have h1 : ν[|s] = ν[|toMeasurable ν s] := by
    simp only [ProbabilityTheory.cond, measure_toMeasurable,
      Measure.restrict_toMeasurable (measure_ne_top ν s)]
  have h2 : ν.real s = ν.real (toMeasurable ν s) := by simp [Measure.real, measure_toMeasurable]
  rw [h1, h2]
  exact klDiv_cond_of_measurable ν (measurableSet_toMeasurable ν s) (by rwa [measure_toMeasurable])

end MemOracleLB.Optimization.L15


namespace MemOracleLB.Optimization.L15

variable {m : ℕ}

/-- Householder vector. -/
noncomputable def hw (u : E (m + 1)) : E (m + 1) :=
  unit ((WithLp.toLp 2 (Pi.single (Fin.last m) 1) : E (m + 1)) - unit u)

theorem householder_eq (u y : E (m + 1)) : householder u y = y - (2 * ⟪hw u, y⟫) • hw u := rfl

theorem unit_cases {n : ℕ} (x : E n) : unit x = 0 ∨ ‖unit x‖ = 1 := by
  by_cases hx : x = 0
  · left; simp [unit, hx]
  · right; simp [unit, norm_smul, hx]

theorem hw_cases (u : E (m + 1)) : hw u = 0 ∨ ⟪hw u, hw u⟫ = 1 := by
  rcases unit_cases ((WithLp.toLp 2 (Pi.single (Fin.last m) 1) : E (m + 1)) - unit u) with h | h
  · left; exact h
  · right; rw [real_inner_self_eq_norm_sq]; unfold hw; rw [h]; norm_num

theorem householder_inner (u y z : E (m + 1)) : ⟪householder u y, z⟫ = ⟪y, householder u z⟫ := by
  simp only [householder_eq, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_comm]
  simp; ring

theorem householder_invol (u y : E (m + 1)) : householder u (householder u y) = y := by
  rcases hw_cases u with h | h
  · simp [householder_eq, h]
  · simp only [householder_eq, inner_sub_right, inner_smul_right, h]
    rw [sub_sub, ← add_smul]; ring_nf; simp

theorem householder_norm (u z : E (m + 1)) : ‖householder u z‖ = ‖z‖ := by
  have h := householder_inner u (householder u z) z
  rw [householder_invol] at h
  have h2 : ⟪householder u z, householder u z⟫ = ⟪z, z⟫ := by
    rw [householder_inner, householder_invol]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
  nlinarith [norm_nonneg (householder u z), norm_nonneg z, sq_nonneg (‖householder u z‖ - ‖z‖),
    sq_nonneg (‖householder u z‖ + ‖z‖)]

theorem householder_smul (u y : E (m + 1)) (c : ℝ) : householder u (c • y) = c • householder u y := by
  simp only [householder_eq, inner_smul_right, smul_sub, smul_smul]; ring_nf

theorem householder_add (u y z : E (m + 1)) :
    householder u (y + z) = householder u y + householder u z := by
  simp only [householder_eq, inner_add_right, mul_add, add_smul]; abel

theorem householder_unit (u : E (m + 1)) (hu : ‖u‖ = 1) :
    householder u u = (WithLp.toLp 2 (Pi.single (Fin.last m) 1) : E (m + 1)) := by
  set e : E (m + 1) := WithLp.toLp 2 (Pi.single (Fin.last m) 1) with he
  have hun : unit u = u := by simp [unit, hu]
  have hen : ‖e‖ = 1 := by simp [he]
  by_cases hd : e - u = 0
  · have : hw u = 0 := by unfold hw; rw [← he, hun, hd]; simp [unit]
    rw [householder_eq, this]; simp; exact (sub_eq_zero.mp hd).symm
  · have hwdef : hw u = ‖e - u‖⁻¹ • (e - u) := by unfold hw; rw [← he, hun]; rfl
    have hnorm : ‖e - u‖ ^ 2 = 2 - 2 * ⟪e, u⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hen, hu, real_inner_comm]; ring
    have hpos : ‖e - u‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    rw [householder_eq, hwdef, inner_smul_left, smul_smul]
    simp only [RCLike.conj_to_real]
    have hinner : ⟪e - u, u⟫ = ⟪e, u⟫ - 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu]; ring
    rw [hinner]
    have hcoef : 2 * (‖e - u‖⁻¹ * (⟪e, u⟫ - 1)) * ‖e - u‖⁻¹ = -1 := by
      field_simp
      nlinarith [hnorm]
    rw [hcoef]; simp

/-- Zero-padding embedding `E m → E (m+1)`. -/
noncomputable def pad (t : E m) : E (m + 1) := WithLp.toLp 2 (Fin.snoc (fun j => t j) 0)

theorem pad_norm (t : E m) : ‖pad t‖ = ‖t‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [pad, Fin.sum_univ_castSucc]

theorem perp_inner (u y : E (m + 1)) (t : E m) :
    ⟪perpendicularCoordinates u y, t⟫ = ⟪y, householder u (pad t)⟫ := by
  rw [← householder_inner, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [perpendicularCoordinates, pad]

theorem perp_continuous (u : E (m + 1)) : Continuous (perpendicularCoordinates u) := by
  unfold perpendicularCoordinates
  have : Continuous (householder u) := by
    have h : householder u = fun y => y - (2 * ⟪hw u, y⟫) • hw u := funext (householder_eq u)
    rw [h]; fun_prop
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun j => (PiLp.continuous_apply 2 _ _).comp this

theorem perp_smul (u y : E (m + 1)) (c : ℝ) :
    perpendicularCoordinates u (c • y) = c • perpendicularCoordinates u y := by
  ext j; simp [perpendicularCoordinates, householder_smul]

theorem stdGaussian_map_perp (u : E (m + 1)) :
    (stdGaussian (E (m + 1))).map (perpendicularCoordinates u) = stdGaussian (E m) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_map (perp_continuous u).aemeasurable
    (by fun_prop)]
  simp_rw [perp_inner]
  rw [← charFun_apply, charFun_stdGaussian, householder_norm, pad_norm]

theorem scaledGaussian_map_perp (u : E (m + 1)) :
    (scaledGaussian (m + 1)).map (fun y => Real.sqrt (m + 1 : ℕ) • perpendicularCoordinates u y) =
      stdGaussian (E m) := by
  rw [scaledGaussian, Measure.map_map (g := fun y => Real.sqrt (m + 1 : ℕ) • perpendicularCoordinates u y) (by have := perp_continuous u; fun_prop) (by fun_prop)]
  have : ((fun y => Real.sqrt (m + 1 : ℕ) • perpendicularCoordinates u y) ∘
      fun x : E (m + 1) => (Real.sqrt (m + 1 : ℕ))⁻¹ • x) = perpendicularCoordinates u := by
    funext x
    simp only [Function.comp, perp_smul, smul_smul]
    rw [mul_inv_cancel₀ (by positivity), one_smul]
  rw [this, stdGaussian_map_perp]



theorem real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp [hx, hy, Real.sign_of_pos, Real.sign_of_neg, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg, mul_pos]

theorem real_sign_monotone : Monotone Real.sign := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp [hx, hy, Real.sign_of_pos, Real.sign_of_neg] <;> linarith

/-- Householder matrix. -/
noncomputable def hmat (u : E (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun k j => (if k = j then 1 else 0) - 2 * hw u k * hw u j

theorem hmat_vecMul (u r : E (m + 1)) (j : Fin (m + 1)) :
    ∑ k, r k * hmat u k j = householder u r j := by
  simp only [hmat, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, householder_eq, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem hmat_mul_self (u : E (m + 1)) : hmat u * hmat u = 1 := by
  ext k j
  rw [Matrix.mul_apply]
  have h1 : ∀ l, hmat u k l = householder u (EuclideanSpace.single k 1) l := by
    intro l
    rw [← hmat_vecMul]
    simp [EuclideanSpace.single_apply]
  simp_rw [h1]
  rw [hmat_vecMul u (householder u (EuclideanSpace.single k 1)) j, householder_invol]
  simp [EuclideanSpace.single_apply, Matrix.one_apply, eq_comm]

theorem det_hmat_sq (u : E (m + 1)) : (hmat u).det * (hmat u).det = 1 := by
  rw [← Matrix.det_mul, hmat_mul_self, Matrix.det_one]

/-- The rows-with-`u`-appended matrix used by `projectedSign`. -/
noncomputable def appMat (u : E (m + 1)) (A : Fin m → E (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => if h : i.val < m then A ⟨i.val, h⟩ j else u j

theorem det_appMat (u : E (m + 1)) (hu : ‖u‖ = 1) (A : Fin m → E (m + 1)) :
    (appMat u A).det * (hmat u).det =
      (Matrix.of fun i j : Fin m => perpendicularCoordinates u (A i) j).det := by
  rw [← Matrix.det_mul, Matrix.det_succ_row _ (Fin.last m)]
  have hrow : ∀ i j, (appMat u A * hmat u) i j = householder u
      (WithLp.toLp 2 (fun k => appMat u A i k)) j := by
    intro i j; rw [Matrix.mul_apply, ← hmat_vecMul]; try rfl
  have hlast : (WithLp.toLp 2 (fun k => appMat u A (Fin.last m) k) : E (m + 1)) = u := by
    ext k; simp [appMat]
  rw [Finset.sum_eq_single (Fin.last m)]
  · rw [hrow, hlast, householder_unit u hu]
    simp only [Fin.val_last, Fin.succAbove_last]
    have : ((-1 : ℝ) ^ (m + m)) = 1 := by rw [← two_mul, pow_mul]; simp
    simp only [this, one_mul, Pi.single_eq_same]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    have hA : (WithLp.toLp 2 fun k => appMat u A i.castSucc k : E (m + 1)) = A i := by
      ext k; simp [appMat]
    simp only [Matrix.submatrix_apply, hrow, perpendicularCoordinates, Matrix.of_apply, hA]
  · intro j _ hj
    rw [hrow, hlast, householder_unit u hu]
    simp [Pi.single_apply, hj]
  · simp

/-- The scaled perpendicular coordinates. -/
noncomputable def gmap (u : E (m + 1)) (y : E (m + 1)) : E m :=
  Real.sqrt (m + 1 : ℕ) • perpendicularCoordinates u y

theorem projectedSign_eq (u : E (m + 1)) (hu : ‖u‖ = 1) (A : Fin m → E (m + 1)) :
    projectedSign u A = Real.sign (hmat u).det * determinantSign (fun i => gmap u (A i)) := by
  have hσ := det_hmat_sq u
  have hσ2 : Real.sign (hmat u).det * Real.sign (hmat u).det = 1 := by
    rw [← real_sign_mul, hσ, Real.sign_one]
  have hd := congrArg Real.sign (det_appMat u hu A)
  rw [real_sign_mul] at hd
  have hg : determinantSign (fun i => gmap u (A i)) =
      Real.sign (Matrix.of fun i j : Fin m => perpendicularCoordinates u (A i) j).det := by
    unfold determinantSign gmap
    have : (Matrix.of fun i j : Fin m => (Real.sqrt (m + 1 : ℕ) • perpendicularCoordinates u (A i)) j)
        = Real.sqrt (m + 1 : ℕ) • (Matrix.of fun i j : Fin m => perpendicularCoordinates u (A i) j) := by
      ext i j; simp
    show Real.sign (Matrix.det (Matrix.of fun i j : Fin m =>
      (Real.sqrt (m + 1 : ℕ) • perpendicularCoordinates u (A i)) j)) = _
    rw [this, Matrix.det_smul, real_sign_mul, Fintype.card_fin,
      Real.sign_of_pos (by positivity : (0:ℝ) < Real.sqrt (m + 1 : ℕ) ^ m), one_mul]
    try rfl
  rw [hg, ← hd, mul_comm (Real.sign (appMat u A).det), ← mul_assoc, hσ2, one_mul]
  rfl

theorem determinantSign_measurable {d : ℕ} : Measurable (determinantSign (d := d)) := by
  unfold determinantSign
  refine real_sign_monotone.measurable.comp ?_
  refine Continuous.measurable ?_
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun i j => ?_
  exact (PiLp.continuous_apply 2 _ j).comp (continuous_apply i)

theorem gmap_measurable (u : E (m + 1)) : Measurable (gmap u) := by
  unfold gmap; have := perp_continuous u; fun_prop

theorem projectedFlip_eq (μ : Fin m → Measure (E (m + 1))) [∀ i, IsFiniteMeasure (μ i)]
    (u : E (m + 1)) (hu : ‖u‖ = 1) :
    projectedFlip μ u = averageFlip (fun i => (μ i).map (gmap u)) := by
  unfold projectedFlip averageFlip flip
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmap : (Measure.pi fun j => (μ j).map (gmap u)).prod ((μ i).map (gmap u)) =
      ((Measure.pi μ).prod (μ i)).map
        (Prod.map (fun x j => gmap u (x j)) (gmap u)) := by
    rw [← Measure.pi_map_pi (fun j => (gmap_measurable u).aemeasurable)]
    exact Measure.map_prod_map _ _ (measurable_pi_lambda _ fun j =>
        (gmap_measurable u).comp (measurable_pi_apply j)) (gmap_measurable u)
  have hmeas : MeasurableSet {p : (Fin m → E m) × E m |
      determinantSign p.1 ≠ determinantSign (Function.update p.1 i p.2)} := by
    refine (measurableSet_eq_fun (determinantSign_measurable.comp measurable_fst)
      (determinantSign_measurable.comp measurable_update')).compl
  have hΦ : Measurable (Prod.map (fun (x : Fin m → E (m + 1)) j => gmap u (x j)) (gmap u)) :=
    Measurable.prodMap (measurable_pi_lambda _ fun j =>
        (gmap_measurable u).comp (measurable_pi_apply j)) (gmap_measurable u)
  rw [hmap, map_measureReal_apply hΦ hmeas]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Prod.map_fst, Prod.map_snd]
  have hupd : Function.update (fun j => gmap u (p.1 j)) i (gmap u p.2) =
      fun j => gmap u (Function.update p.1 i p.2 j) := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hupd, projectedSign_eq u hu, projectedSign_eq u hu]
  have hσ := det_hmat_sq u
  have hσ0 : Real.sign (hmat u).det ≠ 0 := by
    intro h; rw [Real.sign_eq_zero_iff] at h; rw [h] at hσ; simp at hσ
  constructor
  · intro h h'; exact h (by rw [h'])
  · intro h h'; exact h (mul_left_cancel₀ hσ0 h')

end MemOracleLB.Optimization.L15

open MemOracleLB.Optimization MemOracleLB.Optimization.L15 in
theorem solution : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ c < 1 ∧
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m + 1 → LocalizingPartitionProperty m a c := by
  obtain ⟨c₁, C, hc₁, hc₁1, hC, N₁, hN₁, h31⟩ := lemma_3_1
  obtain ⟨c₃, hc₃, N₃, hN₃, h33⟩ := theorem_3_3
  set c₀ := min c₁ c₃ with hc₀def
  have hc₀ : 0 < c₀ := lt_min hc₁ hc₃
  have hc₀1 : c₀ < 1 := lt_of_le_of_lt (min_le_left _ _) hc₁1
  have hc₀3 : c₀ ≤ c₃ := min_le_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC
  refine ⟨c₀ / 4, c₀ / C, by positivity, by positivity, ?_, N₁ + N₃ + 3, by omega, ?_⟩
  · rw [div_lt_one hCpos]; linarith
  intro m hm
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmN₃ : N₃ ≤ m := by omega
  have hshort : ShortResidualProperty m c₀ C := by
    intro t ht ht1 μ hp hlc hcov v hv hl hf
    have := h31 m (by omega) t ht ht1 μ hp hlc hcov v hv hl hf
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le) this
  intro ι _ P S u η hη hη1 hmass hloc
  haveI hγ : IsProbabilityMeasure (scaledGaussian (m + 1)) := by
    unfold scaledGaussian; exact Measure.isProbabilityMeasure_map (by fun_prop)
  haveI hρ : IsProbabilityMeasure (rowLaw m (m + 1)) := by unfold rowLaw; infer_instance
  set f : ι → ℝ≥0∞ := fun p => rowLaw m (m + 1) (P.part p) with hf
  let Sp : Set ι := {p | p ∈ S ∧ 0 < f p}
  have hloc' : Localizes P Sp u (c₀ * η / C) := by
    intro p hp hpos
    have := hloc p hp.1 hpos
    rwa [show c₀ * η / C = c₀ / C * η by ring]
  have ht : 0 < c₀ * η := mul_pos hc₀ hη
  have ht1 : c₀ * η < 1 := by nlinarith
  obtain ⟨B, hBS, hBmass, hflip⟩ :=
    lemma_3_2 hm1 c₀ C hc₀ hc₀1 hC hshort (c₀ * η) ht ht1 P Sp (fun p hp => hp.2) u hloc'
  have hBmass' : P.mass B ≤ ENNReal.ofReal (η / 2) := by
    rwa [show c₀ * η / (2 * c₀) = η / 2 by field_simp] at hBmass
  have mass_eq : ∀ X : Set ι, P.mass X = ∑' p, X.indicator f p := fun X => tsum_subtype X f
  refine ⟨Sp \ B, fun p hp => hp.1.1, ?_, ?_⟩
  · -- mass bound
    have h1 : P.mass S = P.mass Sp := by
      rw [mass_eq, mass_eq]
      congr 1; funext p
      by_cases hpS : p ∈ S
      · by_cases hfp : 0 < f p
        · rw [Set.indicator_of_mem hpS, Set.indicator_of_mem (show p ∈ Sp from ⟨hpS, hfp⟩)]
        · rw [Set.indicator_of_mem hpS, Set.indicator_of_notMem (fun h => hfp h.2)]
          exact le_antisymm (not_lt.mp hfp) (by simp)
      · rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem (fun h => hpS h.1)]
    have h2 : P.mass Sp ≤ P.mass (Sp \ B) + P.mass B := by
      rw [mass_eq, mass_eq, mass_eq, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun p => ?_
      by_cases hpB : p ∈ B
      · rw [Set.indicator_of_mem hpB]; exact le_trans (Set.indicator_le_self _ _ _) le_add_self
      · by_cases hpS : p ∈ Sp
        · rw [Set.indicator_of_mem hpS, Set.indicator_of_mem (show p ∈ Sp \ B from ⟨hpS, hpB⟩)]
          exact le_self_add
        · rw [Set.indicator_of_notMem hpS]; simp
    have h3 : ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) ≤
        P.mass (Sp \ B) + ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
      calc ENNReal.ofReal η ≤ P.mass S := hmass
        _ = P.mass Sp := h1
        _ ≤ P.mass (Sp \ B) + P.mass B := h2
        _ ≤ P.mass (Sp \ B) + ENNReal.ofReal (η / 2) := add_le_add le_rfl hBmass'
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h3
  · -- part bound
    intro p hp
    have hpS : p ∈ Sp := hp.1
    have hfl := hflip p hp
    have hu : ‖u p‖ = 1 := (hloc p hpS.1 hpS.2).1
    by_contra hcon
    push_neg at hcon
    -- factorization
    have hprod : f p = ∏ i, scaledGaussian (m + 1) (P.factor p i) := by
      simp only [hf, ConvexProductPartition.part, rowLaw]
      exact Measure.pi_pi _ _
    have hne : ∀ i, scaledGaussian (m + 1) (P.factor p i) ≠ 0 := by
      intro i h
      have : f p = 0 := by rw [hprod]; exact Finset.prod_eq_zero (Finset.mem_univ i) h
      exact (ne_of_gt hpS.2) this
    haveI hcp : ∀ i, IsProbabilityMeasure (P.partLaws p i) := fun i =>
      cond_isProbabilityMeasure (hne i)
    let μ : Fin m → Measure (E m) := fun i => (P.partLaws p i).map (gmap (u p))
    have hμp : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
      Measure.isProbabilityMeasure_map (gmap_measurable (u p)).aemeasurable
    have hent : ∀ i, gaussianEntropy (μ i) ≤
        ENNReal.ofReal (Real.log (1 / (scaledGaussian (m + 1)).real (P.factor p i))) := by
      intro i
      have hmap : (scaledGaussian (m + 1)).map (gmap (u p)) = stdGaussian (E m) :=
        scaledGaussian_map_perp (u p)
      unfold gaussianEntropy
      rw [← hmap]
      refine le_trans (klDiv_map_le _ _ (gmap_measurable (u p))) ?_
      exact (klDiv_cond_le _ _ (hne i)).le
    have hxpos : ∀ i, 0 < (scaledGaussian (m + 1)).real (P.factor p i) := fun i =>
      ENNReal.toReal_pos (hne i) (measure_ne_top _ _)
    have hxle : ∀ i, (scaledGaussian (m + 1)).real (P.factor p i) ≤ 1 := fun i =>
      measureReal_le_one
    have hlognn : ∀ i, 0 ≤ Real.log (1 / (scaledGaussian (m + 1)).real (P.factor p i)) := fun i =>
      Real.log_nonneg (by rw [le_div_iff₀ (hxpos i)]; linarith [hxle i])
    have hqreal : (f p).toReal = ∏ i, (scaledGaussian (m + 1)).real (P.factor p i) := by
      rw [hprod, ENNReal.toReal_prod]; rfl
    have hqpos : 0 < (f p).toReal := by rw [hqreal]; exact Finset.prod_pos fun i _ => hxpos i
    have hsumlog : ∑ i, Real.log (1 / (scaledGaussian (m + 1)).real (P.factor p i)) =
        Real.log (1 / (f p).toReal) := by
      simp only [one_div, Real.log_inv, Finset.sum_neg_distrib, hqreal]
      rw [Real.log_prod (fun i _ => (hxpos i).ne')]
    -- the threshold
    set a := c₀ / 4
    have hlt : Real.exp (-a * (m + 1 : ℝ) ^ 2 / Real.log (m + 1)) < (f p).toReal := by
      have := hcon
      rwa [ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le (measure_ne_top _ _)] at this
    have hlogq : Real.log (1 / (f p).toReal) < a * (m + 1 : ℝ) ^ 2 / Real.log (m + 1) := by
      rw [one_div, Real.log_inv]
      have := Real.log_lt_log (Real.exp_pos _) hlt
      rw [Real.log_exp] at this
      have : -a * (m + 1 : ℝ) ^ 2 / Real.log (m + 1) = -(a * (m + 1 : ℝ) ^ 2 / Real.log (m + 1)) := by
        ring
      linarith
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hlogm : 0 < Real.log m := Real.log_pos (by linarith)
    have hlogmn : Real.log m ≤ Real.log (m + 1) := Real.log_le_log (by linarith) (by linarith)
    have hcmp : a * (m + 1 : ℝ) ^ 2 / Real.log (m + 1) ≤ c₃ * (m : ℝ) ^ 2 / Real.log m := by
      rw [div_le_div_iff₀ (by linarith) hlogm]
      have h1 : a * (m + 1 : ℝ) ^ 2 ≤ c₃ * (m : ℝ) ^ 2 := by
        have : (m + 1 : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
        have ha : a ≤ c₃ / 4 := by simp only [a]; linarith
        nlinarith
      calc a * (m + 1 : ℝ) ^ 2 * Real.log m ≤ c₃ * (m : ℝ) ^ 2 * Real.log m :=
            mul_le_mul_of_nonneg_right h1 hlogm.le
        _ ≤ c₃ * (m : ℝ) ^ 2 * Real.log (m + 1) :=
            mul_le_mul_of_nonneg_left hlogmn (by positivity)
    have hsum : (∑ i, gaussianEntropy (μ i)) ≤ ENNReal.ofReal (c₃ * (m : ℝ) ^ 2 / Real.log m) := by
      calc (∑ i, gaussianEntropy (μ i))
          ≤ ∑ i, ENNReal.ofReal (Real.log (1 / (scaledGaussian (m + 1)).real (P.factor p i))) :=
            Finset.sum_le_sum fun i _ => hent i
        _ = ENNReal.ofReal (∑ i, Real.log (1 / (scaledGaussian (m + 1)).real (P.factor p i))) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ => hlognn i).symm
        _ ≤ ENNReal.ofReal (c₃ * (m : ℝ) ^ 2 / Real.log m) := by
            rw [hsumlog]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hfin : ∀ i, gaussianEntropy (μ i) ≠ ⊤ := fun i =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hent i)
    have h8 := h33 m hmN₃ μ hμp hfin hsum
    have heq := projectedFlip_eq (P.partLaws p) (u p) hu
    have : projectedFlip (P.partLaws p) (u p) = averageFlip μ := heq
    linarith
