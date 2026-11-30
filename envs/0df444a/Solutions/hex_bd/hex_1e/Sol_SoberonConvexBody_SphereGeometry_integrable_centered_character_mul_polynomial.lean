-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integrable_centered_character_mul_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:34:39.001868+00:00
-- url     : https://prove2.me/submissions/9b45ecb9-06ee-4da5-a51d-95eae0165551

import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Mathlib.Tactic

section
open MeasureTheory Set SoberonConvexBody SoberonConvexBody.SphereGeometry
open scoped Pointwise

theorem aux_mp (e : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (sphereMap e) sphereVolume sphereVolume := by
  have hm : Measurable (sphereMap e) := (sphereMap e).continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have key : Ioo (0:ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' s)) = e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, _, ⟨sphereMap e u, hu, rfl⟩, ?_⟩
      simp
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨(sphereMap e).symm u, by simpa using hu, rfl⟩, ?_⟩
      apply e.injective
      simpa using h
  rw [key]
  refine (LinearIsometryEquiv.measurePreserving e).measure_preimage_emb ?_ _
  exact e.toHomeomorph.measurableEmbedding

theorem aux_odd (e : V ≃ₗᵢ[ℝ] V) (f : UnitSphere → ℝ) (h : ∀ᵐ u ∂ sphereVolume, f (sphereMap e u) = -f u) :
    (∫ u, f u ∂ sphereVolume) = 0 := by
  have h1 := (aux_mp e).integral_comp (sphereMap e).measurableEmbedding f
  rw [integral_congr_ae h, integral_neg] at h1
  linarith

theorem aux_null (i : Fin 4) : ∀ᵐ u : UnitSphere ∂ sphereVolume, (u : V) i ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  have hs : MeasurableSet {u : UnitSphere | (u : V) i = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ hs]
  have : volume (Ioo (0:ℝ) 1 • (Subtype.val '' {u : UnitSphere | (u : V) i = 0})) = 0 := by
    refine measure_mono_null (t := (coordinateKernel i : Set V)) ?_ ?_
    · rintro x ⟨r, _, y, ⟨u, hu, rfl⟩, rfl⟩
      show (r • (u : V)) i = 0
      have hu' : (u : V) i = 0 := hu
      simp [hu']
    · refine Measure.addHaar_submodule volume _ ?_
      intro h
      have : (EuclideanSpace.single i (1:ℝ) : V) ∈ coordinateKernel i := by rw [h]; trivial
      have : (EuclideanSpace.single i (1:ℝ) : V) i = 0 := this
      simp at this
  rw [this, mul_zero]
theorem aux_closedSign_neg (x : ℝ) (hx : x ≠ 0) : closedSign (-x) = -closedSign x := by
  unfold closedSign
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_pos (by linarith : (0:ℝ) ≤ -x), if_neg (not_le.2 h)]; ring
  · rw [if_neg (by linarith : ¬ (0:ℝ) ≤ -x), if_pos h.le]

theorem aux_char_flip (I : Finset (Fin 4)) (i : Fin 4) :
    ∀ᵐ u : UnitSphere ∂ sphereVolume, coordinateCharacter I (sphereMap (coordinateReflection i) u)
      = (if i ∈ I then -1 else 1) * coordinateCharacter I u := by
  filter_upwards [aux_null i] with u hu
  unfold coordinateCharacter
  have hpt : ∀ j ∈ I, closedSign ((sphereMap (coordinateReflection i) u : V) j)
      = (if j = i then (-1:ℝ) else 1) * closedSign ((u : V) j) := by
    intro j _
    have : (sphereMap (coordinateReflection i) u : V) j = if j = i then -(u : V) j else (u : V) j := by
      simp [coordinateReflection]
    rw [this]
    split_ifs with h
    · subst h; rw [aux_closedSign_neg _ hu]; ring
    · ring
  rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_ite_eq']

theorem aux_coord (i j : Fin 4) (u : UnitSphere) :
    (sphereMap (coordinateReflection i) u : V) j = (if j = i then (-1:ℝ) else 1) * (u : V) j := by
  have : (sphereMap (coordinateReflection i) u : V) j = if j = i then -(u : V) j else (u : V) j := by
    simp [coordinateReflection]
  rw [this]; split_ifs <;> ring
open SoberonConvexBody.Tensors in
theorem aux_integrable (I : Finset (Fin 4)) (f : UnitSphere → ℝ) (hf : Continuous f) :
    Integrable (fun u => coordinateCharacter I u * f u) sphereVolume := by
  have : IsFiniteMeasure sphereVolume := inferInstanceAs (IsFiniteMeasure ((volume : Measure V).toSphere))
  have hi : Integrable f sphereVolume := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hi.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall (fun u => ?_))
  · refine Measurable.aestronglyMeasurable ?_
    unfold coordinateCharacter
    refine Finset.measurable_prod _ (fun i _ => ?_)
    unfold closedSign
    refine Measurable.ite ?_ measurable_const measurable_const
    have : Continuous (fun u : UnitSphere => (u : V) i) := by fun_prop
    exact measurableSet_le measurable_const this.measurable
  · rw [Real.norm_eq_abs, abs_coordinateCharacter]

theorem aux_mono (I : Finset (Fin 4)) {n : ℕ} (m : Fin n → Fin 4)
    (h : (Function.Injective m ∧ Finset.univ.image m = I) ∨
      (¬ (Function.Injective m ∧ Finset.univ.image m = I) ∧
        ∃ i, Odd ((if i ∈ I then 1 else 0) + (Finset.univ.filter (fun t => m t = i)).card))) :
    (∫ u : UnitSphere, coordinateCharacter I u * ∏ t, (u : V) (m t) ∂sphereVolume)
      = if Function.Injective m ∧ Finset.univ.image m = I then coordinateMoment I else 0 := by
  rcases h with h | ⟨hn, i, hi⟩
  · rw [if_pos h]
    unfold coordinateMoment
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    have : ∏ t, (u : V) (m t) = ∏ i ∈ I, (u : V) i := by
      rw [← h.2, Finset.prod_image (fun a _ b _ e => h.1 e)]
    simp only [this, coordinateCharacter, absCoordinateProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    unfold closedSign
    split_ifs with hx
    · rw [one_mul, abs_of_nonneg hx]
    · rw [abs_of_neg (not_le.1 hx)]; ring
  · rw [if_neg hn]
    refine aux_odd (coordinateReflection i) _ ?_
    filter_upwards [aux_char_flip I i] with u hu
    rw [hu]
    simp only [aux_coord]
    rw [Finset.prod_mul_distrib]
    have : (∏ t, (if m t = i then (-1:ℝ) else 1)) = (-1)^(Finset.univ.filter (fun t => m t = i)).card := by
      rw [Finset.prod_ite]; simp
    rw [this]
    have hs : (if i ∈ I then (-1:ℝ) else 1) * (-1)^(Finset.univ.filter (fun t => m t = i)).card = -1 := by
      have : (if i ∈ I then (-1:ℝ) else 1) = (-1)^(if i ∈ I then 1 else 0) := by split_ifs <;> simp
      rw [this, ← pow_add, hi.neg_one_pow]
    linear_combination (coordinateCharacter I u * ∏ t, (u : V) (m t)) * hs
open SoberonConvexBody.Tensors

theorem aux_P_expand (tau : ℝ) (q : Fin 4 → V) (w : Fin 4 → ℝ) :
    tensorPolynomial tau (∑ i, w i • q i)
      = (∑ i, ∑ j, ∑ k, w i * w j * w k * A tau (q i) (q j) (q k))
        + ∑ i, ∑ j, ∑ k, ∑ l, w i * w j * w k * w l * B (q i) (q j) (q k) (q l) := by
  have A1 : ∀ y z : V, A tau (∑ i, w i • q i) y z = ∑ i, w i * A tau (q i) y z := by
    intro y z
    simp only [A, A0, C, mForm, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have A2 : ∀ x z : V, A tau x (∑ i, w i • q i) z = ∑ i, w i * A tau x (q i) z := by
    intro y z
    simp only [A, A0, C, mForm, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have A3 : ∀ x y : V, A tau x y (∑ i, w i • q i) = ∑ i, w i * A tau x y (q i) := by
    intro y z
    simp only [A, A0, C, mForm, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have N1 : ∀ y : V, nForm (∑ i, w i • q i) y = ∑ i, w i * nForm (q i) y := by
    intro y
    simp only [nForm, mForm, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have N2 : ∀ x : V, nForm x (∑ i, w i • q i) = ∑ i, w i * nForm x (q i) := by
    intro y
    simp only [nForm, mForm, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have B1 : ∀ x y z : V, B (∑ i, w i • q i) x y z = ∑ i, w i * B (q i) x y z := by
    intro x y z
    simp only [B, N1]; simp only [Fin.sum_univ_four]; ring
  have B2 : ∀ x y z : V, B x (∑ i, w i • q i) y z = ∑ i, w i * B x (q i) y z := by
    intro x y z
    simp only [B, N1, N2]; simp only [Fin.sum_univ_four]; ring
  have B3 : ∀ x y z : V, B x y (∑ i, w i • q i) z = ∑ i, w i * B x y (q i) z := by
    intro x y z
    simp only [B, N1, N2]; simp only [Fin.sum_univ_four]; ring
  have B4 : ∀ x y z : V, B x y z (∑ i, w i • q i) = ∑ i, w i * B x y z (q i) := by
    intro x y z
    simp only [B, N2]; simp only [Fin.sum_univ_four]; ring
  unfold tensorPolynomial
  congr 1
  · rw [A1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [A2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [A3, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  · rw [B1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [B2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [B3, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [B4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)

theorem aux_dec3 : ∀ I : Finset (Fin 4), 3 ≤ I.card → ∀ i j k : Fin 4, (Function.Injective ![i,j,k] ∧ Finset.univ.image ![i,j,k] = I) ∨
    (¬ (Function.Injective ![i,j,k] ∧ Finset.univ.image ![i,j,k] = I) ∧
      ∃ x, Odd ((if x ∈ I then 1 else 0) + (Finset.univ.filter (fun t => ![i,j,k] t = x)).card)) := by
  decide +kernel

theorem aux_dec4 : ∀ I : Finset (Fin 4), 3 ≤ I.card → ∀ i j k l : Fin 4, (Function.Injective ![i,j,k,l] ∧ Finset.univ.image ![i,j,k,l] = I) ∨
    (¬ (Function.Injective ![i,j,k,l] ∧ Finset.univ.image ![i,j,k,l] = I) ∧
      ∃ x, Odd ((if x ∈ I then 1 else 0) + (Finset.univ.filter (fun t => ![i,j,k,l] t = x)).card)) := by
  decide +kernel

theorem aux_main (tau : ℝ) (q : Fin 4 → V) (hq : IsONFrame q) (I : Finset (Fin 4)) (hI : 3 ≤ I.card) :
    (∫ u : UnitSphere, SoberonConvexBody.Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I (u : V) *
        tensorPolynomial tau (u : V) ∂ sphereVolume)
      = coordinateMoment I *
        ((∑ i, ∑ j, ∑ k, if Function.Injective ![i,j,k] ∧ Finset.univ.image ![i,j,k] = I
            then A tau (q i) (q j) (q k) else 0)
        + ∑ i, ∑ j, ∑ k, ∑ l, if Function.Injective ![i,j,k,l] ∧ Finset.univ.image ![i,j,k,l] = I
            then B (q i) (q j) (q k) (q l) else 0) := by
  set e := hq.toIsometry with he
  have heq : ∀ i, e (EuclideanSpace.single i 1) = q i := by
    intro i
    rw [he]
    unfold SoberonConvexBody.Tensors.IsONFrame.toIsometry
    rw [OrthonormalBasis.repr_symm_single]
    simp [SoberonConvexBody.Tensors.IsONFrame.toONBasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hexp : ∀ w : V, e w = ∑ i, w i • q i := by
    intro w
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, EuclideanSpace.basisFun_apply, heq, EuclideanSpace.basisFun_repr]
  have hchar : ∀ w : UnitSphere, SoberonConvexBody.Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I ((sphereMap e w : UnitSphere) : V)
      = coordinateCharacter I w := by
    intro w
    unfold SoberonConvexBody.Cells.signCharacter SoberonConvexBody.Walsh4.char SoberonConvexBody.Walsh4.charZ coordinateCharacter
    push_cast
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have : inner ℝ ((sphereMap e w : UnitSphere) : V) (q i) = (w : V) i := by
      rw [sphereMap_coe, ← heq i, e.inner_map_map]
      simp [EuclideanSpace.inner_single_right]
    simp only [SoberonConvexBody.Cells.pattern, closedSign, not_lt, decide_eq_true_eq, this]
  rw [← (aux_mp e).integral_comp (sphereMap e).measurableEmbedding]
  have hpt : ∀ w : UnitSphere, SoberonConvexBody.Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I ((sphereMap e w : UnitSphere) : V)
      * tensorPolynomial tau ((sphereMap e w : UnitSphere) : V)
      = (∑ i, ∑ j, ∑ k, A tau (q i) (q j) (q k) * (coordinateCharacter I w * ∏ t, (w : V) (![i,j,k] t)))
        + ∑ i, ∑ j, ∑ k, ∑ l, B (q i) (q j) (q k) (q l) * (coordinateCharacter I w * ∏ t, (w : V) (![i,j,k,l] t)) := by
    intro w
    rw [hchar, sphereMap_coe, hexp, aux_P_expand, mul_add]
    simp only [Finset.mul_sum, Fin.prod_univ_three, Fin.prod_univ_four, Matrix.cons_val]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring)))
    · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))))
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hint : ∀ {n : ℕ} (m : Fin n → Fin 4) (c : ℝ),
      Integrable (fun w : UnitSphere => c * (coordinateCharacter I w * ∏ t, (w : V) (m t))) sphereVolume := by
    intro n m c
    exact (aux_integrable I _ (by fun_prop)).const_mul c
  have hm3 : ∀ i j k : Fin 4, (∫ w : UnitSphere, coordinateCharacter I w * ∏ t, (w : V) (![i,j,k] t) ∂sphereVolume)
      = if Function.Injective ![i,j,k] ∧ Finset.univ.image ![i,j,k] = I then coordinateMoment I else 0 := by
    intro i j k
    exact aux_mono I _ (aux_dec3 I hI i j k)
  have hm4 : ∀ i j k l : Fin 4, (∫ w : UnitSphere, coordinateCharacter I w * ∏ t, (w : V) (![i,j,k,l] t) ∂sphereVolume)
      = if Function.Injective ![i,j,k,l] ∧ Finset.univ.image ![i,j,k,l] = I then coordinateMoment I else 0 := by
    intro i j k l
    exact aux_mono I _ (aux_dec4 I hI i j k l)
  have s3 : (∫ w : UnitSphere, ∑ i, ∑ j, ∑ k, A tau (q i) (q j) (q k) * (coordinateCharacter I w * ∏ t, (w : V) (![i,j,k] t)) ∂sphereVolume)
      = ∑ i, ∑ j, ∑ k, A tau (q i) (q j) (q k) * (if Function.Injective ![i,j,k] ∧ Finset.univ.image ![i,j,k] = I then coordinateMoment I else 0) := by
    rw [integral_finset_sum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hint _ _)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum _ (fun j _ => integrable_finsetSum _ (fun k _ => hint _ _))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finset_sum _ (fun k _ => hint _ _)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul, hm3]
  have s4 : (∫ w : UnitSphere, ∑ i, ∑ j, ∑ k, ∑ l, B (q i) (q j) (q k) (q l) * (coordinateCharacter I w * ∏ t, (w : V) (![i,j,k,l] t)) ∂sphereVolume)
      = ∑ i, ∑ j, ∑ k, ∑ l, B (q i) (q j) (q k) (q l) * (if Function.Injective ![i,j,k,l] ∧ Finset.univ.image ![i,j,k,l] = I then coordinateMoment I else 0) := by
    rw [integral_finset_sum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint _ _))))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum _ (fun j _ => integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint _ _)))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finset_sum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint _ _))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_finset_sum _ (fun l _ => hint _ _)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [integral_const_mul, hm4]
  rw [integral_add (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hint _ _))))
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint _ _))))), s3, s4, mul_add]
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  simp only [mul_comm]
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (tau : Real) (q : Fin 4 -> V) (I : Walsh4.Index) :
    Integrable (fun u : UnitSphere =>
      Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I (u : V) *
        Tensors.tensorPolynomial tau (u : V)) sphereVolume  := by
  have : IsFiniteMeasure sphereVolume := inferInstanceAs (IsFiniteMeasure ((volume : Measure V).toSphere))
  have hc : Continuous (fun u : UnitSphere => SoberonConvexBody.Tensors.tensorPolynomial tau (u : V)) := by
    unfold SoberonConvexBody.Tensors.tensorPolynomial SoberonConvexBody.Tensors.A SoberonConvexBody.Tensors.B SoberonConvexBody.Tensors.A0 SoberonConvexBody.Tensors.C SoberonConvexBody.Tensors.nForm SoberonConvexBody.Tensors.mForm; fun_prop
  have hi : Integrable (fun u : UnitSphere => SoberonConvexBody.Tensors.tensorPolynomial tau (u : V)) sphereVolume :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hi.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall (fun u => ?_))
  · refine Measurable.aestronglyMeasurable ?_
    unfold SoberonConvexBody.Cells.signCharacter
    have hp : Measurable (fun u : UnitSphere => SoberonConvexBody.Cells.pattern ⟨ q, fun _ => 0 ⟩ (u : V)) := by
      refine measurable_pi_lambda _ (fun i => ?_)
      refine measurable_to_countable' (fun b => ?_)
      have hcont : Continuous (fun u : UnitSphere => inner ℝ (u : V) (q i)) := by fun_prop
      have hm : MeasurableSet {u : UnitSphere | inner ℝ (u : V) (q i) < 0} := measurableSet_lt hcont.measurable measurable_const
      cases b
      · convert hm using 1
        ext u; simp [SoberonConvexBody.Cells.pattern]
      · convert hm.compl using 1
        ext u; simp [SoberonConvexBody.Cells.pattern]
    exact (measurable_of_countable (SoberonConvexBody.Walsh4.char I)).comp hp
  · rw [Real.norm_eq_abs]
    unfold SoberonConvexBody.Cells.signCharacter SoberonConvexBody.Walsh4.char SoberonConvexBody.Walsh4.charZ
    push_cast
    rw [Finset.abs_prod]
    refine le_of_eq (Finset.prod_eq_one (fun i _ => ?_))
    split_ifs <;> simp

