-- Prove2me | solution 1 for UniformKIV.proposition_2
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:18:40.040207+00:00
-- url     : https://prove2.me/submissions/18e54d40-585a-4cb7-9fe0-bbbef90267c2

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace Matrix
open MeasureTheory UniformKIV ContinuousLinearMap

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma ridge_unit {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    IsUnit (A + r • 1) := by
  let L := A + r • (1 : E →L[ℝ] E)
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp L
  have hc : IsCoercive B := by
    refine ⟨r, hr, fun x => ?_⟩
    change r * ‖x‖ * ‖x‖ ≤ ⟪A x + r • x, x⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [ha.inner_nonneg_left x]
  have eq : (⇑L) = ⇑hc.continuousLinearEquivOfBilin := by
    funext x
    exact ext_inner_right ℝ fun y => (hc.continuousLinearEquivOfBilin_apply x y).symm
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  change Function.Bijective L
  rw [eq]
  exact hc.continuousLinearEquivOfBilin.bijective

private lemma inverse_apply {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  change (A * Ring.inverse A) x = x
  rw [Ring.mul_inverse_cancel _ hu, ContinuousLinearMap.one_apply]

private lemma ridge_positive {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    (Ring.inverse (A + r • 1)).IsPositive := by
  let B := A + r • (1 : E →L[ℝ] E)
  let R := Ring.inverse B
  have hb : B.IsPositive := ha.add (isPositive_one.smul_of_nonneg hr.le)
  have he : ∀ x, B (R x) = x := inverse_apply (ridge_unit ha hr)
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    have e : ⟪B (R x), R y⟫_ℝ = ⟪R x, B (R y)⟫_ℝ := hb.isSymmetric _ _
    rw [he, he] at e
    exact e.symm
  · intro x
    have e := hb.inner_nonneg_right (R x)
    rw [he] at e
    exact e

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private lemma outer_integral {f : Ω → E} {g : Ω → F}
    (hi : Integrable (fun o => outer (g o) (f o)) P) (x : E) (y : F) :
    ⟪y, (∫ o, outer (g o) (f o) ∂P) x⟫_ℝ = ∫ o, ⟪x, f o⟫_ℝ * ⟪y, g o⟫_ℝ ∂P := by
  rw [ContinuousLinearMap.integral_apply hi, ← integral_inner (hi.apply_continuousLinearMap x)]
  apply integral_congr_ae
  filter_upwards with o
  change ⟪y, ⟪f o, x⟫_ℝ • g o⟫_ℝ = _
  rw [real_inner_smul_right, real_inner_comm (f o)]

private lemma cov_positive {f : Ω → E} (hi : Integrable (fun o => outer (f o) (f o)) P) :
    (∫ o, outer (f o) (f o) ∂P).IsPositive := by
  let L := ∫ o, outer (f o) (f o) ∂P
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    change ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ
    rw [real_inner_comm, outer_integral hi, outer_integral hi]
    simp only [mul_comm]
  · intro x
    rw [real_inner_comm, outer_integral hi]
    exact integral_nonneg fun _ => mul_self_nonneg _

end Operators

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

private lemma finite_power {A : E →L[ℝ] E} (ha : A.IsPositive) (x : E) :
    rpowApply A 1 x = A x := by
  classical
  have basis : ∃ (s : Set E) (b : HilbertBasis s ℝ E),
      ∀ i : s, A (b i) = ⟪b i, A (b i)⟫_ℝ • b i := by
    let b := ha.isSymmetric.eigenvectorBasis rfl
    let e := Equiv.ofInjective b b.orthonormal.linearIndependent.injective
    refine ⟨Set.range b, (b.reindex e).toHilbertBasis, ?_⟩
    intro i
    rw [OrthonormalBasis.coe_toHilbertBasis, OrthonormalBasis.reindex_apply]
    have he : A (b (e.symm i)) = (ha.isSymmetric.eigenvalues rfl (e.symm i) : ℝ) • b (e.symm i) :=
      ha.isSymmetric.apply_eigenvectorBasis rfl (e.symm i)
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one]
  unfold rpowApply
  rw [dif_pos basis]
  let b := basis.choose_spec.choose
  have hsum := (b.hasSum_repr x).mapL A
  refine Eq.trans (tsum_congr (g := fun i => A (b.repr x i • b i)) ?_) hsum.tsum_eq
  intro i
  rw [map_smul, HilbertBasis.repr_apply_apply, Real.rpow_one, mul_comm, mul_smul]
  exact congrArg (⟪b i, x⟫_ℝ • ·) (basis.choose_spec.choose_spec i).symm

private lemma large_trace {n : ℕ} {v : Fin n → E} (hv : Orthonormal ℝ v)
    {A : E →L[ℝ] E} (ha : A.IsPositive) {a : ℝ} (he : ∀ i, A (v i) = a • v i) :
    (n : ℝ) * a ≤ posTrace A := by
  let W := Submodule.span ℝ (Set.range v)
  have hdim : Module.finrank ℝ W = n := by
    unfold W
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
  have hall (x : E) (hx : x ∈ W) : A x = a • x := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact he _
    | zero => simp
    | add x y _ _ h k => rw [map_add, h, k, smul_add]
    | smul c x _ h => rw [map_smul, h, smul_comm]
  have eigen_lower (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ n) : a ≤ eigenvalue A s := by
    letI : Nonempty {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ s} :=
      ⟨⟨⊥, inferInstance, by simpa using hs⟩⟩
    apply le_ciInf
    intro V
    let L := V.val.orthogonalProjectionOnto.toLinearMap.comp W.subtype
    have hlt : Module.finrank ℝ V.val < Module.finrank ℝ W := by
      have hd := V.2.2
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
    have ho : (x : E) ∈ V.valᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hx
    have hx' : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
    let y : E := ‖(x : E)‖⁻¹ • (x : E)
    have hy : ‖y‖ = 1 := by
      rw [show y = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')]
    have hy' : y ∈ V.valᗮ := Submodule.smul_mem _ _ ho
    have hb : ⟪y, A y⟫_ℝ = a := by
      rw [hall y (Submodule.smul_mem _ _ x.property), real_inner_smul_right,
        real_inner_self_eq_norm_sq, hy, one_pow, mul_one]
    refine le_ciSup_of_le ?_ ⟨y, hy', hy⟩ hb.ge
    refine ⟨‖A‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (real_inner_le_norm _ _).trans (by
      rw [z.2.2, one_mul]
      simpa [z.2.2] using A.le_opNorm z.val)
  have hnn (s : ℕ) : 0 ≤ eigenvalue A s :=
    Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ => ha.inner_nonneg_right _
  let m := Module.finrank ℝ E
  have hn : n ≤ m := hdim.symm.trans_le (Submodule.finrank_le W)
  have htail (s : ℕ) (hs : m < s) : eigenvalue A s = 0 := by
    apply le_antisymm _ (hnn _)
    apply ciInf_le_of_le _ ⟨⊤, inferInstance, by simpa [m] using hs⟩
    · apply Real.iSup_le _ le_rfl
      intro x
      have hz : ⟪x.val, x.val⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp x.2.1 _ Submodule.mem_top
      rw [real_inner_self_eq_norm_sq, x.2.2, one_pow] at hz
      exact (one_ne_zero hz).elim
    · exact ⟨0, by rintro _ ⟨V, rfl⟩; exact Real.iSup_nonneg fun _ => ha.inner_nonneg_right _⟩
  unfold posTrace localWidthSq
  rw [tsum_eq_sum (s := Finset.Icc 1 m) (f := fun s => if 0 < s then eigenvalue A s else 0) (fun s hs => by
    simp only [Finset.mem_Icc] at hs
    split_ifs <;> first | rfl | exact htail s (by omega))]
  calc
    _ = ∑ _ ∈ Finset.Icc 1 n, a := by simp [Nat.card_Icc]
    _ ≤ ∑ s ∈ Finset.Icc 1 n, if 0 < s then eigenvalue A s else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨h, h'⟩ := Finset.mem_Icc.mp hs
      rw [if_pos (by omega)]
      exact eigen_lower s h h'
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hn)
      (by intros; split_ifs; exact hnn _; exact le_rfl)

private lemma ridge_vector {A : E →L[ℝ] E} (ha : A.IsPositive) {r a : ℝ}
    (hr : 0 < r) (har : a + r ≠ 0) (x : E) (hx : A x = a • x) :
    Ring.inverse (A + r • 1) x = (a + r)⁻¹ • x := by
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp (ridge_unit ha hr)).1
  rw [inverse_apply (ridge_unit ha hr), map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, hx, ← add_smul, inv_smul_smul₀ har]

end Spectral

section Law

variable {n : ℕ} [NeZero n] {Z X : Type*}
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (z : (Fin n × Bool) ≃ Z) (x : (Fin n × Bool × Bool) ≃ X)

private def obs (i : Fin n) (b c : Bool) : Z × X × ℝ := (z (i,b), x (i,b,c), 1)

private noncomputable def law : Measure (Z × X × ℝ) :=
  ENNReal.ofReal ((n : ℝ)⁻¹ / 4) • ∑ i, ∑ b, ∑ c, Measure.dirac (obs z x i b c)

private lemma prob_law : IsProbabilityMeasure (law z x) := by
  constructor
  rw [law, Measure.smul_apply, smul_eq_mul]
  simp only [Measure.finsetSum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : (n : ENNReal) * (↑(2 : ℕ) * (↑(2 : ℕ) * (1 : ENNReal))) =
      ENNReal.ofReal ((n : ℝ) * (2 * (2 * 1))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    norm_num
  rw [e, ← ENNReal.ofReal_mul (by positivity), show (n : ℝ)⁻¹ / 4 * (n * (2 * (2 * 1))) = 1 by
    field_simp <;> ring, ENNReal.ofReal_one]

private lemma support_law (p : Z × X × ℝ → Prop) (h : ∀ i b c, p (obs z x i b c)) :
    ∀ᵐ o ∂law z x, p o := by
  apply Measure.ae_smul_measure
  simp only [ae_finsetSum_measure_iff, ae_dirac_eq, Filter.eventually_pure]
  exact fun i _ b _ c _ => h i b c

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma int_law (f : Z × X × ℝ → E) : Integrable f (law z x) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  simp only [integrable_finsetSum_measure]
  exact fun _ _ _ _ _ _ => integrable_dirac (by finiteness)

private lemma mean_law (f : Z × X × ℝ → E) :
    (∫ o, f o ∂law z x) = ((n : ℝ)⁻¹ / 4) • ∑ i, ∑ b, ∑ c, f (obs z x i b c) := by
  rw [law, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum_measure]
    · apply Finset.sum_congr rfl
      intro b _
      rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
      simp only [integral_dirac]
    · intro b _
      exact integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by finiteness)
  · intro i _
    exact integrable_finsetSum_measure.mpr fun _ _ =>
      integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by finiteness)

private lemma cond_law [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : Z × X × ℝ → E) (g : Z → E)
    (h : ∀ i b, f (obs z x i b true) + f (obs z x i b false) = g (z (i,b)) + g (z (i,b))) :
    condExp zSigma (law z x) f =ᵐ[law z x] fun o => g o.1 := by
  classical
  let _ := prob_law z x
  have hd : zSigma ≤ (inferInstance : MeasurableSpace (Z × X × ℝ)) := measurable_fst.comap_le
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hd (int_law z x f)
  · exact fun s _ _ => (int_law z x _).integrableOn
  · intro s hs _
    rw [← integral_indicator (hd _ hs), ← integral_indicator (hd _ hs), mean_law, mean_law]
    obtain ⟨t, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_bool, Fintype.sum_bool]
    by_cases hh : z (i,b) ∈ t
    · simpa only [Set.indicator, Set.mem_preimage, obs, if_pos hh] using (h i b).symm
    · simp only [Set.indicator, Set.mem_preimage, obs, if_neg hh]
  · have hz : @Measurable _ _ zSigma _ (fun o : Z × X × ℝ => g o.1) :=
      (show Measurable g from Measurable.of_discrete).comp (Measurable.of_comap_le le_rfl)
    exact hz.aestronglyMeasurable

end Law

section Model

variable {n : ℕ} [NeZero n] {Z X H G : Type*}
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (z : (Fin n × Bool) ≃ Z) (x : (Fin n × Bool × Bool) ≃ X)
    (e : OrthonormalBasis (Option (Fin n)) ℝ H) (f : OrthonormalBasis (Fin n) ℝ G)

private noncomputable def signR (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def amp (c : Bool) : ℝ := if c then 3 else -1

private noncomputable def kiv : KIVModel Z X H G where
  P := law z x
  h0 := e none
  ψ a := amp (x.symm a).2.2 • e none + signR (x.symm a).2.1 • e (some (x.symm a).1)
  ϕ b := signR (z.symm b).2 • f (z.symm b).1

local notation "M" => kiv z x e f

private lemma psi (i : Fin n) (b c : Bool) :
    (M).ψ (x (i,b,c)) = amp c • e none + signR b • e (some i) := by simp [kiv]

private lemma phi (i : Fin n) (b : Bool) :
    (M).ϕ (z (i,b)) = signR b • f i := by simp [kiv]

private lemma noise (i : Fin n) (b c : Bool) : resid M (obs z x i b c) = 1 - amp c := by
  change 1 - ⟪e none, (M).ψ (x (i,b,c))⟫_ℝ = _
  rw [psi, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp [orthonormal_iff_ite.mp e.orthonormal]

private lemma full_span {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E)
    (V : Submodule ℝ E) (h : ∀ i, b i ∈ V) : Dense (V : Set E) := by
  suffices V = ⊤ by rw [this]; exact dense_univ
  apply Submodule.eq_top_iff'.mpr
  intro y
  rw [← b.sum_repr y]
  exact V.sum_mem fun i _ => V.smul_mem _ (h i)

private lemma stands : Standing M 4 1 2 := by
  refine ⟨prob_law z x, Measurable.of_discrete, Measurable.of_discrete, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨⟨i,b,c⟩, rfl⟩ := x.surjective a
    rw [psi]
    apply (norm_add_le _ _).trans
    cases b <;> cases c <;> norm_num [amp, signR, norm_smul, e.orthonormal.1]
  · intro a
    obtain ⟨⟨i,b⟩, rfl⟩ := z.surjective a
    cases b <;> norm_num [phi, signR, f.orthonormal.1]
  · let V := Submodule.span ℝ (Set.range (M).ψ)
    apply full_span e V
    have hh (i : Fin n) (b : Bool) : (-1 : ℝ) • e none + signR b • e (some i) ∈ V := by
      rw [show (-1 : ℝ) = amp false from rfl, ← psi z x e f]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hn : e none ∈ V := by
      have h := V.smul_mem (-1/2 : ℝ) (V.add_mem (hh 0 true) (hh 0 false))
      convert h using 1
      simp only [signR, ↓reduceIte, Bool.false_eq_true]
      module
    rintro (_ | i)
    · exact hn
    · simpa [signR, add_assoc] using V.add_mem hn (hh i true)
  · apply full_span f
    intro i
    exact Submodule.subset_span ⟨z (i,true), by simp [phi, signR]⟩
  · apply support_law
    intro i b c
    rw [noise]
    cases c <;> norm_num [amp]
  · exact cond_law z x (resid M) (fun _ => 0) (fun i b => by norm_num [noise, amp])

private lemma floor_noise : NoiseFloor M 2 := by
  refine ⟨by norm_num, ?_⟩
  have h := cond_law z x (fun o => resid M o ^ 2) (fun _ => 4)
    (fun i b => by norm_num [noise, amp])
  change ∀ᵐ o ∂law z x, (2 : ℝ)^2 ≤ condExp zSigma (law z x) (fun o => resid M o ^ 2) o
  filter_upwards [h] with o ho
  rw [ho]
  norm_num

private lemma mean_feature : cme M =ᵐ[(M).P] fun o =>
    e none + signR (z.symm o.1).2 • e (some (z.symm o.1).1) := by
  apply cond_law z x _ (fun a => e none + signR (z.symm a).2 • e (some (z.symm a).1))
  intro i b
  simp only [obs, psi, Equiv.symm_apply_apply, amp, ↓reduceIte, Bool.false_eq_true]
  module

private lemma mean_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Z × X × ℝ → E) (g : Fin n → E)
    (h : ∀ i, (F (obs z x i true true) + F (obs z x i true false)) +
      (F (obs z x i false true) + F (obs z x i false false)) = (4 : ℝ) • g i) :
    (∫ o, F o ∂law z x) = (n : ℝ)⁻¹ • ∑ i, g i := by
  rw [mean_law]
  simp only [Fintype.sum_bool, h, ← Finset.smul_sum, smul_smul, div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]

private lemma source_one : SourceCond M 1 (e none) := by
  let _ : IsProbabilityMeasure (M).P := prob_law z x
  have hp : (T M).IsPositive := cov_positive (int_law z x _)
  refine ⟨by norm_num, le_rfl, ?_⟩
  rw [finite_power hp]
  let g := fun o : Z × X × ℝ => e none + signR (z.symm o.1).2 • e (some (z.symm o.1).1)
  have he : T M = ∫ o, outer (g o) (g o) ∂law z x := by
    apply integral_congr_ae
    filter_upwards [mean_feature z x e f] with o ho
    rw [ho]
  rw [he, ContinuousLinearMap.integral_apply (int_law z x _)]
  have ho (i : Fin n) (b c : Bool) :
      outer (g (obs z x i b c)) (g (obs z x i b c)) (e none) =
        e none + signR b • e (some i) := by
    simp [g, obs, outer, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp e.orthonormal]
  rw [mean_four z x _ (fun _ => e none) (fun i => by
      rw [ho, ho, ho, ho]
      simp only [signR, ↓reduceIte, Bool.false_eq_true]
      module)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)]
  rfl

private lemma cross_formula (y : H) : S M y =
    (n : ℝ)⁻¹ • ∑ i, ⟪e (some i), y⟫_ℝ • f i := by
  change (∫ o, Si M o ∂law z x) y = _
  rw [ContinuousLinearMap.integral_apply (int_law z x _)]
  apply mean_four
  intro i
  have ho (b c : Bool) : Si M (obs z x i b c) y =
      (amp c * ⟪e none, y⟫_ℝ + signR b * ⟪e (some i), y⟫_ℝ) • signR b • f i := by
    change ⟪(M).ψ (x (i,b,c)), y⟫_ℝ • (M).ϕ (z (i,b)) = _
    rw [psi, phi, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [ho, ho, ho, ho]
  simp only [signR, amp, ↓reduceIte, Bool.false_eq_true]
  module

private lemma sz_formula (y : G) : Sz M y = (n : ℝ)⁻¹ • y := by
  change (∫ o, Szi M o ∂law z x) y = _
  rw [ContinuousLinearMap.integral_apply (int_law z x _)]
  refine Eq.trans (mean_four z x _ (fun i => ⟪f i, y⟫_ℝ • f i) ?_) ?_
  · intro i
    have ho (b c : Bool) : Szi M (obs z x i b c) y = ⟪f i, y⟫_ℝ • f i := by
      change ⟪(M).ϕ (z (i,b)), y⟫_ℝ • (M).ϕ (z (i,b)) = _
      cases b <;> simp [phi, signR]
    rw [ho, ho, ho, ho]
    module
  · simpa only [OrthonormalBasis.repr_apply_apply] using
      congrArg ((n : ℝ)⁻¹ • ·) (f.sum_repr y)

private lemma cross_zero : S M (e none) = 0 := by
  rw [cross_formula]
  simp [orthonormal_iff_ite.mp e.orthonormal]

private lemma cross_coord (i : Fin n) : S M (e (some i)) = (n : ℝ)⁻¹ • f i := by
  rw [cross_formula]
  simp [orthonormal_iff_ite.mp e.orthonormal, ite_smul]

private lemma star_coord (i : Fin n) : Sstar M (f i) = (n : ℝ)⁻¹ • e (some i) := by
  apply ext_inner_right ℝ
  intro y
  rw [Sstar, adjoint_inner_left, cross_formula, real_inner_smul_left, real_inner_smul_right,
    inner_sum]
  simp [real_inner_smul_right, orthonormal_iff_ite.mp f.orthonormal]

private lemma sz_pos : (Sz M).IsPositive := by
  let _ : IsProbabilityMeasure (M).P := prob_law z x
  exact cov_positive (int_law z x _)

private lemma link_half : LinkCond M (1/2) 1 := by
  refine ⟨le_rfl, by norm_num, zero_le_one, ?_⟩
  intro y g
  rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num, finite_power (sz_pos z x e f), sz_formula,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)) : 0 < (n : ℝ)⁻¹), one_mul]
  have he (i : Fin n) : ⟪f i, S M y⟫_ℝ = (n : ℝ)⁻¹ * ⟪e (some i), y⟫_ℝ := by
    rw [← adjoint_inner_left, show adjoint (S M) = Sstar M from rfl, star_coord,
      real_inner_smul_left]
  have hbound : ‖S M y‖ ≤ (n : ℝ)⁻¹ * ‖y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← f.sum_sq_inner_right, mul_pow, ← e.sum_sq_inner_right, Fintype.sum_option]
    simp_rw [he, mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hbound (norm_nonneg g)).trans_eq (by ring))

private lemma tpos {μ : ℝ} (hμ : 0 < μ) : (Tmu M μ).IsPositive :=
  (ridge_positive (sz_pos z x e f) hμ).adjoint_conj _

private lemma solution_zero {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) : hml M μ lam = 0 := by
  change TmlInv M μ lam (Sstar M (Rz M μ (S M (e none)))) = _
  rw [cross_zero, map_zero, map_zero, map_zero]

private lemma influence {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (i : Fin n) (b c : Bool) :
    U M μ lam (obs z x i b c) = TmlInv M μ lam (Sstar M (Rz M μ ((M).ϕ (z (i,b))))) := by
  let o := obs z x i b c
  let p := (M).ϕ (z (i,b))
  have ha : adjoint (Mi M μ o) (e none) = 0 := by
    apply ext_inner_right ℝ
    intro y
    rw [adjoint_inner_left, inner_zero_left]
    change ⟪e none, adjoint (S M) (Rz M μ ((Si M o - S M) y))⟫_ℝ = 0
    rw [adjoint_inner_right, cross_zero, inner_zero_left]
  have hn : Ni M μ o (e none) = 0 := by
    simp only [Ni, ContinuousLinearMap.comp_apply, cross_zero, map_zero]
  have hm : Mi M μ o (e none) = Sstar M (Rz M μ (amp c • p)) := by
    have hs : Si M o (e none) = amp c • p := by
      change ⟪(M).ψ (x (i,b,c)), e none⟫_ℝ • p = _
      rw [psi, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp [orthonormal_iff_ite.mp e.orthonormal]
    rw [Mi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, cross_zero, sub_zero, hs]
  rw [U, solution_zero z x e f hμ hlam, sub_zero, noise]
  change TmlInv M μ lam ((Mi M μ o (e none) + adjoint (Mi M μ o) (e none)) + Ni M μ o (e none)) +
    TmlInv M μ lam (Sstar M (Rz M μ ((1 - amp c) • p))) = _
  rw [ha, hn, hm, add_zero, add_zero, ← map_add, ← map_add, ← map_add, ← add_smul,
    add_sub_cancel, one_smul]

private noncomputable def Q (μ lam : ℝ) := TmlInv M μ lam ∘L Sstar M ∘L Rz M μ

private lemma variance_eq {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    SigmaU M μ lam = Q z x e f μ lam ∘L Sz M ∘L adjoint (Q z x e f μ lam) := by
  let L := Q z x e f μ lam
  ext y
  have hi : SigmaU M μ lam y = ∫ o, outer (L ((M).ϕ o.1)) (L ((M).ϕ o.1)) y ∂law z x := by
    change (∫ o, outer (U M μ lam o) (U M μ lam o) ∂law z x) y = _
    rw [ContinuousLinearMap.integral_apply (int_law z x _)]
    apply integral_congr_ae
    apply support_law
    intro i b c
    dsimp only
    rw [influence z x e f hμ hlam]
    rfl
  rw [hi]
  change _ = L ((∫ o, Szi M o ∂law z x) (adjoint L y))
  rw [ContinuousLinearMap.integral_apply (int_law z x _),
    ← L.integral_comp_comm (int_law z x _)]
  apply integral_congr_ae
  filter_upwards with o
  change ⟪L ((M).ϕ o.1), y⟫_ℝ • L ((M).ϕ o.1) = L (⟪(M).ϕ o.1, adjoint L y⟫_ℝ • (M).ϕ o.1)
  rw [adjoint_inner_right, map_smul]

private lemma self_adj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hp : A.IsPositive) : adjoint A = A := by
  ext y
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left]
  exact (hp.isSymmetric _ _).symm

private lemma trace_eq {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    posTrace (SigmaU M μ lam) = mtilde M μ lam := by
  have hp : (TmlInv M μ lam).IsPositive := ridge_positive (tpos z x e f hμ) hlam
  have hr : (Rz M μ).IsPositive := ridge_positive (sz_pos z x e f) hμ
  rw [variance_eq z x e f hμ hlam, Q, Sstar, adjoint_comp, adjoint_comp,
    adjoint_adjoint, self_adj hp, self_adj hr]
  rfl

private lemma response {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (he : r = (n : ℝ)⁻¹)
    (i : Fin n) : Q z x e f μ r (f i) = (2 * r + μ)⁻¹ • e (some i) := by
  have rz : Rz M μ (f i) = (r + μ)⁻¹ • f i :=
    ridge_vector (sz_pos z x e f) hμ (by positivity : r + μ ≠ 0) _ (he.symm ▸ sz_formula z x e f _)
  have tm : Tmu M μ (e (some i)) = (r * ((r + μ)⁻¹ * r)) • e (some i) := by
    change Sstar M (Rz M μ (S M (e (some i)))) = _
    rw [cross_coord, ← he, map_smul, rz, map_smul, map_smul, star_coord, ← he,
      smul_smul, smul_smul]
    congr 1
    ring
  have inv : TmlInv M μ r (e (some i)) =
      (r * ((r + μ)⁻¹ * r) + r)⁻¹ • e (some i) :=
    ridge_vector (tpos z x e f hμ) hr (by positivity) _ tm
  change TmlInv M μ r (Sstar M (Rz M μ (f i))) = _
  rw [rz, map_smul, star_coord, ← he, map_smul, map_smul, inv, smul_smul, smul_smul]
  congr 1
  field_simp
  ring

open ProbabilityTheory

private lemma square_integral (i : Fin n) :
    (∫ g, ⟪f i, g⟫_ℝ ^ 2 ∂stdGaussian G) = 1 := by
  let L := InnerProductSpace.toDual ℝ G (f i)
  have h := variance_dual_stdGaussian L
  rw [variance_eq_integral L.continuous.aemeasurable, integral_strongDual_stdGaussian] at h
  simpa only [L, sub_zero, InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.norm_map,
    f.orthonormal.1, one_pow] using h

include f in
private lemma norm_integral : (∫ g, ‖g‖ ^ 2 ∂stdGaussian G) = n := by
  have hi (i : Fin n) : Integrable (fun g => ⟪f i, g⟫_ℝ ^ 2) (stdGaussian G) :=
    (IsGaussian.memLp_dual (stdGaussian G) (innerSL ℝ (f i)) 2 (by simp)).integrable_sq
  simp_rw [← f.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [square_integral f]

private lemma gaussian_model {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (he : r = (n : ℝ)⁻¹) :
    ∃ ν : Measure H, IsGaussianWithCov ν (SigmaU M μ r) ∧ IsGaussian ν ∧
      (∫ y, ‖y‖ ^ 2 ∂ν) = (n : ℝ) * (r * ((2 * r + μ)⁻¹)^2) := by
  let A := Q z x e f μ r
  let L := Real.sqrt r • A
  refine ⟨(stdGaussian G).map L, ⟨inferInstance, ?_⟩, inferInstance, ?_⟩
  · intro y
    let z' := adjoint A y
    let k := InnerProductSpace.toDual ℝ G (Real.sqrt r • z')
    have hcomp : (fun x => ⟪x, y⟫_ℝ) ∘ L = ⇑k := by
      funext g
      change ⟪Real.sqrt r • A g, y⟫_ℝ = ⟪Real.sqrt r • adjoint A y, g⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_left, adjoint_inner_left, real_inner_comm y]
    have hcov : ⟪y, SigmaU M μ r y⟫_ℝ = ‖k‖ ^ 2 := by
      rw [variance_eq z x e f hμ hr]
      change ⟪y, A (Sz M z')⟫_ℝ = _
      rw [← adjoint_inner_left, sz_formula, ← he, real_inner_smul_right]
      change r * ⟪z', z'⟫_ℝ = ‖InnerProductSpace.toDual ℝ G (Real.sqrt r • z')‖ ^ 2
      rw [real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hr.le]
    rw [Measure.map_map (by fun_prop) L.continuous.measurable, hcomp, IsGaussian.map_eq_gaussianReal,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian, hcov]
  · have hl (g : G) : ‖L g‖ ^ 2 = (r * ((2 * r + μ)⁻¹)^2) * ‖g‖ ^ 2 := by
      have expansion : A g = ∑ i, ⟪f i, g⟫_ℝ • (2 * r + μ)⁻¹ • e (some i) := by
        have h := congrArg A (f.sum_repr g)
        simp only [A, map_sum, map_smul, OrthonormalBasis.repr_apply_apply,
          response z x e f hμ hr he] at h
        exact h.symm
      have hx : ⟪e none, A g⟫_ℝ = 0 := by
        rw [expansion, inner_sum]
        simp [real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
      have hi (j : Fin n) : ⟪e (some j), A g⟫_ℝ = ⟪f j, g⟫_ℝ * (2 * r + μ)⁻¹ := by
        rw [expansion, inner_sum]
        simp [real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
      change ‖Real.sqrt r • A g‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hr.le, ← e.sum_sq_inner_right, Fintype.sum_option, hx, zero_pow (by decide),
        zero_add]
      simp_rw [hi, mul_pow]
      rw [← Finset.sum_mul, f.sum_sq_inner_right]
      ring
    rw [integral_map L.continuous.aemeasurable (by fun_prop)]
    simp_rw [hl]
    rw [integral_const_mul, norm_integral f, mul_comm]

private lemma sufficient_mass {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (he : r = (n : ℝ)⁻¹) :
    (n : ℝ) * (r * ((2 * r + μ)⁻¹)^2) ≤ mtilde M μ r := by
  let L := Q z x e f μ r
  let v := fun i => e (some i)
  have hv : Orthonormal ℝ v := e.orthonormal.comp _ (Option.some_injective _)
  have had (i : Fin n) : adjoint L (v i) = (2 * r + μ)⁻¹ • f i := by
    apply f.repr.injective
    ext j
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      adjoint_inner_right, show L (f j) = _ from response z x e f hμ hr he j,
      real_inner_smul_left, real_inner_smul_right]
    simp [v, orthonormal_iff_ite.mp e.orthonormal, orthonormal_iff_ite.mp f.orthonormal]
  have ho (i : Fin n) : (L ∘L Sz M ∘L adjoint L) (v i) = (r * ((2 * r + μ)⁻¹)^2) • v i := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, had, sz_formula,
      ← he, map_smul, map_smul, show L (f i) = _ from response z x e f hμ hr he i,
      smul_smul, smul_smul, sq, mul_assoc]
  rw [← trace_eq z x e f hμ hr, variance_eq z x e f hμ hr]
  exact large_trace hv ((sz_pos z x e f).conj_adjoint L) ho

private lemma effective_lower {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (he : r = (n : ℝ)⁻¹)
    (hμr : μ ≤ r) : StrongInstrument M μ r (1/9) 2 := by
  refine ⟨by norm_num, le_trans ?_ (sufficient_mass z x e f hμ hr he)⟩
  rw [Real.rpow_neg hr.le, Real.rpow_two, ← mul_assoc, show (n:ℝ) * r = 1 by
    rw [he, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)], one_mul]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hμr hr.le]

end Model

open ProbabilityTheory

private lemma tail_contradiction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsGaussian ν]
    {r m : ℝ} (hr : 0 < r) (hr' : r < 1/100000) (hm : 1/9 * r ^ (-(2:ℝ)) ≤ m)
    (he : (∫ y, ‖y‖ ^ 2 ∂ν) ≤ m)
    (h : 1 - 1/4 ≤ (ν {y : H | Real.sqrt ((1/2) * (2:ℝ)^2 * m) -
        (2 + Real.sqrt (2 * Real.log (1 / (1/4)))) * Real.sqrt (2 * (2:ℝ)^2 / r) ≤ ‖y‖}).toReal) :
    False := by
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have ha : 7/5 * Real.sqrt m ≤ Real.sqrt ((1/2) * (2:ℝ)^2 * m) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hm'.le, Real.sq_sqrt (by positivity)]
    linarith
  have hb : 2 + Real.sqrt (2 * Real.log (1 / (1/4))) ≤ 5 := by
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    have hs : Real.sqrt (2 * Real.log 4) ≤ 3 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))]
      linarith
    rw [show (1 : ℝ) / (1/4) = 4 by norm_num]
    linarith
  have hc : 5 * Real.sqrt (2 * (2:ℝ)^2 / r) ≤ 1/5 * Real.sqrt m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hm'.le]
    rw [Real.rpow_neg hr.le, Real.rpow_two] at hm
    calc
      _ ≤ (1/5 : ℝ)^2 * (1/9 * (r^2)⁻¹) := by field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  have hd := (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans hc
  have hsub : {y : H | Real.sqrt ((1/2) * (2:ℝ)^2 * m) -
        (2 + Real.sqrt (2 * Real.log (1 / (1/4)))) * Real.sqrt (2 * (2:ℝ)^2 / r) ≤ ‖y‖} ⊆
      {y : H | 36/25 * m ≤ ‖y‖ ^ 2} := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    have ht : 6/5 * Real.sqrt m ≤ ‖y‖ := by linarith only [ha, hd, hy]
    have hs := pow_le_pow_left₀ (by positivity) ht 2
    rw [mul_pow, Real.sq_sqrt hm'.le] at hs
    linarith only [hs]
  have hi : Integrable (fun y : H => ‖y‖ ^ 2) ν :=
    MemLp.integrable_norm_pow' (p := 2) (f := id) (by simpa using (IsGaussian.memLp_two_id (μ := ν)))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun y => sq_nonneg ‖y‖))
    hi (36/25 * m)
  have hh : 1 - 1/4 ≤ ν.real {y : H | 36/25 * m ≤ ‖y‖ ^ 2} := h.trans (measureReal_mono hsub)
  have hbad := (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 36/25*m)).trans (hmarkov.trans he)
  linarith only [hbad, hm']

universe u v w z

private theorem uniformCounterexample : ¬ (∀ (κx κz σbar σlow α β r W δbar cm ρx : ℝ), 0 ≤ δbar → δbar < 1 → 1 < ρx →
    ∃ c1s > (0 : ℝ), ∃ c2s > (0 : ℝ), ∃ lam0 > (0 : ℝ),
    ∀ {𝒵 : Type u} {𝒳 : Type v} {Hx : Type w} {Hz : Type z}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar → NoiseFloor M σlow →
      ∀ w0 : Hx, SourceCond M α w0 → ‖w0‖ ≤ W → LinkCond M β r →
      ∀ (μ lam c1 c2 : ℝ), AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s →
        lam ≤ lam0 → μ ≤ lam → r * μ ^ β ≤ δbar * lam ^ ((1 : ℝ) / 2) →
        StrongInstrument M μ lam cm ρx →
        ∀ ν : Measure Hx, IsGaussianWithCov ν (SigmaU M μ lam) →
        ∀ η : ℝ, 0 < η → η < 1 →
          1 - η ≤ (ν {z : Hx | Real.sqrt ((1 / 2) * σlow ^ 2 * mtilde M μ lam) -
              (2 + Real.sqrt (2 * Real.log (1 / η))) * Real.sqrt (2 * σbar ^ 2 / lam) ≤ ‖z‖}).toReal) := by
  intro claim
  obtain ⟨a, ha, b, hb, l, hl, h⟩ := claim 4 1 2 2 1 (1/2) 1 1 (1/2) (1/9) 2
    (by norm_num) (by norm_num) (by norm_num)
  let d := min b (1/4)
  have hd : 0 < d := lt_min hb (by norm_num)
  have hd' : d ≤ 1/4 := min_le_right _ _
  obtain ⟨n, hn⟩ := exists_nat_gt ((min (1/100000) (min l (a*d)))⁻¹)
  have hmin : 0 < min (1/100000) (min l (a*d)) := by positivity
  have hnp : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let _ : NeZero n := ⟨(Nat.cast_pos.mp hnp).ne'⟩
  let r := (n : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr hnp
  have hbnd : r < min (1/100000) (min l (a*d)) := (inv_lt_comm₀ hnp hmin).mpr hn
  obtain ⟨hr0, hr2, hr3⟩ := (lt_min_iff.mp hbnd).imp_right lt_min_iff.mp
  have hr1 : r < 1 := by linarith
  have hμ := mul_pos hd hr
  have hμr : d * r ≤ r := by nlinarith
  have hD : AssumptionD1 1 (d*r) r a d := by
    refine ⟨hμ, hμr.trans_lt hr1, hr, hr1, ha, hd, ?_, le_rfl⟩
    rw [min_eq_right (by norm_num : (2:ℝ)*1+1 ≥ 2), Real.rpow_two, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr3.le hr.le
  have hratio : 1 * (d*r)^((1:ℝ)/2) ≤ 1/2 * r^((1:ℝ)/2) := by
    rw [one_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hμ.le, mul_pow, Real.sq_sqrt hr.le]
    nlinarith
  let ez : (Fin n × Bool) ≃ ULift.{u} (Fin n × Bool) := Equiv.ulift.symm
  let ex : (Fin n × Bool × Bool) ≃ ULift.{v} (Fin n × Bool × Bool) := Equiv.ulift.symm
  let e := (EuclideanSpace.basisFun (ULift.{w} (Option (Fin n))) ℝ).reindex Equiv.ulift
  let f := (EuclideanSpace.basisFun (ULift.{z} (Fin n)) ℝ).reindex Equiv.ulift
  have hs := effective_lower ez ex e f hμ hr rfl hμr
  obtain ⟨ν, hν, hgauss, hnorm⟩ := gaussian_model ez ex e f hμ hr rfl
  have hu := h (kiv ez ex e f) (stands ez ex e f) (floor_noise ez ex e f) (e none)
    (source_one ez ex e f) (e.orthonormal.1 none).le (link_half ez ex e f)
    (d*r) r a d hD le_rfl (min_le_left _ _) hr2.le hμr hratio hs ν hν (1/4)
    (by norm_num) (by norm_num)
  exact tail_contradiction ν hr hr0 hs.2 (hnorm.trans_le (sufficient_mass ez ex e f hμ hr rfl)) hu

theorem solution : ¬ (∀ (κx κz σbar σlow α β r W δbar cm ρx : ℝ), 0 ≤ δbar → δbar < 1 → 1 < ρx →
    ∃ c1s > (0 : ℝ), ∃ c2s > (0 : ℝ), ∃ lam0 > (0 : ℝ),
    ∀ {𝒵 𝒳 Hx Hz : Type}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar → NoiseFloor M σlow →
      ∀ w0 : Hx, SourceCond M α w0 → ‖w0‖ ≤ W → LinkCond M β r →
      ∀ (μ lam c1 c2 : ℝ), AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s →
        lam ≤ lam0 → μ ≤ lam → r * μ ^ β ≤ δbar * lam ^ ((1 : ℝ) / 2) →
        StrongInstrument M μ lam cm ρx →
        ∀ ν : Measure Hx, IsGaussianWithCov ν (SigmaU M μ lam) →
        ∀ η : ℝ, 0 < η → η < 1 →
          1 - η ≤ (ν {z : Hx | Real.sqrt ((1 / 2) * σlow ^ 2 * mtilde M μ lam) -
              (2 + Real.sqrt (2 * Real.log (1 / η))) * Real.sqrt (2 * σbar ^ 2 / lam) ≤ ‖z‖}).toReal) :=
  uniformCounterexample.{0,0,0,0}
