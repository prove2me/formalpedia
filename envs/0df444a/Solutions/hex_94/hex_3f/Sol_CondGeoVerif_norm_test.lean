-- Prove2me | solution 1 for CondGeoVerif.norm_test
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T11:23:40.279337+00:00
-- url     : https://prove2.me/submissions/70bfe147-01ec-4cb8-883b-dabadb334f30

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_63.hex_95.Def_CondGeoVerif_risk
import Definitions.hex_b5.hex_74.Def_CondGeoVerif_Jprog
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Definitions.hex_1c.hex_a2.Def_CondGeoVerif_hiddenErr
import Definitions.hex_02.hex_26.Def_CondGeoVerif_IsRotInvStiefelLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_e6.hex_c0.Def_CondGeoVerif_projClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Definitions.hex_99.hex_08.Def_CondGeoVerif_IVerifier
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Finset.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Real.Sqrt
-- CGSplitMomentAlgebra
section CGSource0

open scoped BigOperators

namespace CondGeoVerif

theorem cg_protocol_split_moment_expansion {I : Type*} [Fintype I] (μ : I → ℝ)
    (C : I → I → ℝ) (r : ℝ) :
    (∑ i, ∑ j, (μ i * μ j + r * C i j)^2) - (∑ i, (μ i)^2)^2 =
      2*r*(∑ i, ∑ j, μ i * μ j * C i j) + r^2*(∑ i, ∑ j, (C i j)^2) := by
  have H (i j) : (μ i * μ j + r * C i j)^2 =
      (μ i)^2*(μ j)^2+(2*r)*(μ i*μ j*C i j)+r^2*(C i j)^2 := by ring
  simp_rw [H,Finset.sum_add_distrib,← Finset.mul_sum]
  have hfac : (∑ i, (μ i)^2 * ∑ j, (μ j)^2) = (∑ i, (μ i)^2)^2 := by
    rw [pow_two,Finset.sum_mul]
  rw [hfac]
  ring

theorem cg_protocol_split_moment_variance_bound {I : Type*} [Fintype I] (μ : I → ℝ)
    (C : I → I → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hC : (∑ i, ∑ j, μ i * μ j * C i j) ≤ ∑ i, (μ i)^2)
    (hF : (∑ i, ∑ j, (C i j)^2) ≤ (Fintype.card I : ℝ)) :
    (∑ i, ∑ j, (μ i * μ j + r * C i j)^2) - (∑ i, (μ i)^2)^2 ≤
      2*r*(∑ i, (μ i)^2) + r^2*(Fintype.card I : ℝ) := by
  rw [cg_protocol_split_moment_expansion]
  exact add_le_add (mul_le_mul_of_nonneg_left hC (by positivity))
    (mul_le_mul_of_nonneg_left hF (sq_nonneg _))

theorem cg_protocol_split_moment_sqrt_budget {d : ℕ} (hd : 1 ≤ d) {m t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hm : 64 * Real.sqrt (d:ℝ) / t^2 ≤ m) :
    0 < m ∧ 2/m + (d:ℝ)/m^2 ≤ t^2/8 := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) ≤ d := by positivity
  have hs : (1:ℝ) ≤ Real.sqrt (d:ℝ) := by
    simpa using Real.sqrt_le_sqrt hd1
  have ht2 : 0 < t^2 := by positivity
  have hm0 : 0 < m := (by positivity : 0 < 64 * Real.sqrt (d:ℝ) / t^2).trans_le hm
  have H := (div_le_iff₀ ht2).mp hm
  have hw : 64 ≤ m*t^2 := (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤64) hs).trans H
  have hsmall : 2/m ≤ t^2 / 32 := by apply (div_le_iff₀ hm0).mpr; linarith
  have hhs : (64*Real.sqrt (d:ℝ))^2 ≤ (m*t^2)^2 := by
    exact pow_le_pow_left₀ (by positivity) H 2
  rw [mul_pow,Real.sq_sqrt hd0,mul_pow] at hhs
  have hbig : (d:ℝ) / m^2 ≤ t^2/64 := by
    apply (div_le_iff₀ (sq_pos_of_pos hm0)).mpr
    have hu : t^2 ≤ 1 := by nlinarith
    have h := mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg m) (sq_nonneg t))
    nlinarith only [hhs,h,hd0]
  exact ⟨hm0,by linarith⟩

end CondGeoVerif
end CGSource0

-- CGCovarianceColumnBound
section CGSource1

open scoped BigOperators

namespace CondGeoVerif

theorem cg_protocol_covariance_frob {I : Type*} [Fintype I] (C : I → I → ℝ)
    (hdiag : ∀ j, 0 ≤ C j j ∧ C j j ≤ 1)
    (hquad : ∀ v : I → ℝ, (∑ i, ∑ j, v i * v j * C i j) ≤ ∑ i, (v i)^2)
    (hCS : ∀ (v : I → ℝ) j, (∑ i, v i * C i j)^2 ≤
        C j j * (∑ i, ∑ l, v i * v l * C i l)) :
    (∑ i, ∑ j, (C i j)^2) ≤ (Fintype.card I : ℝ) := by
  classical
  have H (j : I) : (∑ i, (C i j)^2) ≤ 1 := by
    let v (i : I) := C i j
    let S := ∑ i, (v i)^2
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h := hCS v j
    have E : (∑ i, v i * C i j) = S := by
      unfold S
      apply Finset.sum_congr rfl
      intro i _
      simp [v,pow_two]
    rw [E] at h
    have h2 := h.trans (mul_le_mul_of_nonneg_left (hquad v) (hdiag j).1)
    change S ≤ 1
    rcases eq_or_lt_of_le hS with hzero|hpos
    · linarith
    · apply (le_of_mul_le_mul_right _ hpos)
      have hd := (hdiag j).2
      have ht := mul_le_mul_of_nonneg_right hd hS
      nlinarith only [h2,ht]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => H j)).trans_eq (by simp)

end CondGeoVerif
end CGSource1

-- CGAllocationCore
section CGSource2

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory

namespace CondGeoVerif
open scoped Matrix MatrixOrder

theorem cg_ind_bounds (v : Bool) : 0 ≤ ind v ∧ ind v ≤ 1 := by cases v <;> simp [ind]
theorem cg_ind_measurable : Measurable ind := Measurable.of_discrete

theorem cg_coordinate_mean (r : ℕ) (i : Fin r) :
    ∫ z : Vec r, z i ∂(gauss r) = 0 := by
  let L : Vec r →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin r => ℝ) i
  exact integral_strongDual_stdGaussian L

theorem cg_const_alloc {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (fun _ => η) ∈ errorAllocs j η r := by
  refine ⟨measurable_const,fun _ => ⟨hη0,hη1⟩,by simp,?_⟩
  intro _ i
  rw [integral_mul_const,cg_coordinate_mean,zero_mul]

theorem cg_alloc_subset {r : ℕ} {η : ℝ} : errorAllocs 1 η r ⊆ errorAllocs 0 η r := by
  intro e he
  exact ⟨he.1,he.2.1,he.2.2.1,fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h)⟩

theorem cg_bounded_alloc_integrable {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) : Integrable e (gauss r) := by
  apply Integrable.of_bound he.aestronglyMeasurable 1
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1]
  exact (hb z).2

theorem cg_bounded_obj_integrable {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) {D : Vec r → Bool} (hD : Measurable D) :
    Integrable (fun z => e z * ind (D z)) (gauss r) := by
  apply cg_bounded_alloc_integrable (he.mul (cg_ind_measurable.comp hD))
  intro z
  have H := cg_ind_bounds (D z)
  exact ⟨mul_nonneg (hb z).1 H.1, (mul_le_of_le_one_right (hb z).1 H.2).trans (hb z).2⟩

noncomputable def cgObj {r : ℕ} (D : Vec r → Bool) (e : Vec r → ℝ) : ℝ :=
  ∫ z, e z * ind (D z) ∂(gauss r)

theorem cg_obj_range {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) {D : Vec r → Bool} (hD : Measurable D) :
    0 ≤ cgObj D e ∧ cgObj D e ≤ 1 := by
  constructor
  · exact integral_nonneg (fun z => mul_nonneg (hb z).1 (cg_ind_bounds _).1)
  · have H := integral_mono (cg_bounded_obj_integrable he hb hD)
      (integrable_const (1 : ℝ) (μ:=gauss r)) (fun z =>
        (mul_le_of_le_one_right (hb z).1 (cg_ind_bounds _).2).trans (hb z).2)
    simpa [cgObj] using H

theorem cg_Mprog_bdd {r : ℕ} (j : Fin 2) (η : ℝ) {D : Vec r → Bool} (hD : Measurable D) :
    BddAbove (cgObj D '' errorAllocs j η r) := by
  refine ⟨1,?_⟩
  rintro _ ⟨e,he,rfl⟩
  exact (cg_obj_range he.1 he.2.1 hD).2

theorem cg_Mprog_bounds {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {D : Vec r → Bool} (hD : Measurable D) : 0 ≤ Mprog j η D ∧ Mprog j η D ≤ 1 := by
  let e : Vec r → ℝ := fun _ => η
  have he : e ∈ errorAllocs j η r := cg_const_alloc j hη0 hη1
  change 0 ≤ sSup (cgObj D '' errorAllocs j η r) ∧ _
  refine ⟨(cg_obj_range he.1 he.2.1 hD).1.trans
    (le_csSup (cg_Mprog_bdd j η hD) ⟨e,he,rfl⟩),?_⟩
  exact csSup_le ⟨_,⟨e,he,rfl⟩⟩ (fun _ ⟨a,ha,hr⟩ => hr ▸ (cg_obj_range ha.1 ha.2.1 hD).2)

theorem cg_Mprog_order {r : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {D : Vec r → Bool}
    (hD : Measurable D) : Mprog 1 η D ≤ Mprog 0 η D := by
  change sSup (cgObj D '' errorAllocs 1 η r) ≤ sSup (cgObj D '' errorAllocs 0 η r)
  apply csSup_le (Set.Nonempty.image _ ⟨fun _ => η,cg_const_alloc 1 hη0 hη1⟩)
  rintro _ ⟨e,he,rfl⟩
  exact le_csSup (cg_Mprog_bdd 0 η hD) ⟨e,cg_alloc_subset he,rfl⟩

theorem cg_Mprog_false {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Mprog j η (fun _ : Vec r => false) = 0 := by
  have he : errorAllocs j η r |>.Nonempty := ⟨fun _ => η,cg_const_alloc j hη0 hη1⟩
  have h : (cgObj (fun _ : Vec r => false) '' errorAllocs j η r) = {0} := by
    ext x
    constructor
    · rintro ⟨e,_,rfl⟩
      simp [cgObj,ind]
    · intro H
      obtain ⟨e,he⟩ := he
      exact ⟨e,he,by simpa [cgObj,ind] using H.symm⟩
  change sSup (cgObj (fun _ : Vec r => false) '' errorAllocs j η r)=0
  rw [h,csSup_singleton]

theorem cg_matVec_measurable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (matVec A) := by
  unfold matVec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x : Vec n => ∑ j : Fin n, A i j * x j)
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable

theorem cg_Dfga_joint {k : ℕ} (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (fun p : Vec k × Vec k => Dfga f g A p.1 p.2) := by
  have h := hg.comp (((cg_matVec_measurable Aᵀ).comp measurable_fst).add
    ((cg_matVec_measurable (sqrtGram A)).comp measurable_snd))
  have hh : (fun p : Vec k × Vec k => Dfga f g A p.1 p.2) =
      fun p => if g (matVec Aᵀ p.1 + matVec (sqrtGram A) p.2) ≠ f p.1 then true else false := by
    funext p
    by_cases h : g (matVec Aᵀ p.1 + matVec (sqrtGram A) p.2) ≠ f p.1 <;> simp [Dfga,h]
  rw [hh]
  exact measurable_const.ite ((measurableSet_eq_fun h (hf.comp measurable_fst)).compl) measurable_const

theorem cg_Dfga_diagonal {k : ℕ} (f : Vec k → Bool) (u z : Vec k) :
    Dfga f f (1 : Matrix (Fin k) (Fin k) ℝ) u z = false := by
  have h₀ : sqrtGram (1 : Matrix (Fin k) (Fin k) ℝ) = 0 := by simp [sqrtGram,CFC.sqrt_zero]
  have h₁ : matVec (1 : Matrix (Fin k) (Fin k) ℝ) u = u := by simp [matVec]
  have h₂ : matVec (0 : Matrix (Fin k) (Fin k) ℝ) z = 0 := by simp [matVec]
  simp [Dfga, h₀,h₁,h₂]

theorem cg_Jprog_diagonal {k : ℕ} (f : Vec k → Bool) (j : Fin 2) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Jprog j f f 1 η=0 := by
  have h (u : Vec k) : Dfga f f (1 : Matrix (Fin k) (Fin k) ℝ) u = fun _ => false :=
    funext (cg_Dfga_diagonal f u)
  simp [Jprog,h,cg_Mprog_false j hη0 hη1]

end CondGeoVerif
end CGSource2

-- CGLabelLaw
section CGSource3

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_labelLaw_error_real {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) (p : Vec d → ℝ) (hP : IsLabelLaw P h p)
    (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {A : Set (Vec d)}
    (hA : MeasurableSet A) :
    P.real {z | z.1 ∈ A ∧ z.2 ≠ h z.1} = ∫ x in A, p x ∂(gauss d) := by
  unfold Measure.real
  rw [hP.2 A hA, ← ofReal_integral_eq_lintegral_ofReal
    (cg_bounded_alloc_integrable hp hb).restrict
    (Filter.Eventually.of_forall fun x => (hb x).1)]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun x => (hb x).1))

theorem cg_native_labelLaw_risk {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) (p : Vec d → ℝ) (hP : IsLabelLaw P h p)
    (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    risk P h = ∫ x, p x ∂(gauss d) := by
  have heq : {z : Vec d × Bool | h z.1 ≠ z.2} =
      {z | z.1 ∈ Set.univ ∧ z.2 ≠ h z.1} := by
    ext z; simp [ne_comm]
  unfold risk
  rw [heq]
  simpa [Measure.real] using cg_labelLaw_error_real P h p hP hp hb MeasurableSet.univ

theorem cg_native_paired_loss {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (h g : Vec d → Bool) (hm : Measurable h) (gm : Measurable g)
    (p : Vec d → ℝ) (hP : IsLabelLaw P h p)
    (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    risk P h - risk P g = ∫ x in {x | h x ≠ g x}, (2*p x-1) ∂(gauss d) := by
  let A : Set (Vec d) := {x | h x ≠ g x}
  have hA : MeasurableSet A := (measurableSet_eq_fun hm gm).compl
  let E : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ h z.1}
  let F : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ g z.1}
  let Common : Set (Vec d × Bool) := {z | z.1 ∉ A ∧ z.2 ≠ h z.1}
  have mE : MeasurableSet E := (measurable_fst hA).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
  have mF : MeasurableSet F := (measurable_fst hA).inter
    (measurableSet_eq_fun measurable_snd (gm.comp measurable_fst)).compl
  have mC : MeasurableSet Common := (measurable_fst hA.compl).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
  have hED : Disjoint E Common := Set.disjoint_left.mpr
    (fun z hz hc => hc.1 hz.1)
  have hFD : Disjoint F Common := Set.disjoint_left.mpr
    (fun z hz hc => hc.1 hz.1)
  have hEF : Disjoint E F := by
    refine Set.disjoint_left.mpr ?_
    intro z hz h' 
    have H : h z.1 ≠ g z.1 := hz.1
    have Hh : z.2 ≠ h z.1 := hz.2
    have Hg : z.2 ≠ g z.1 := h'.2
    cases a : z.2 <;> cases b : h z.1 <;> cases c : g z.1 <;> simp [a,b,c] at *
  have hU : E ∪ F = Prod.fst ⁻¹' A := by
    ext z
    constructor
    · exact fun hz => hz.elim (fun h => h.1) (fun h => h.1)
    · intro hz
      have hh : h z.1 ≠ g z.1 := hz
      by_cases he : z.2 = h z.1
      · exact Or.inr ⟨hz,he ▸ hh⟩
      · exact Or.inl ⟨hz,he⟩
  have hH : {z : Vec d × Bool | h z.1 ≠ z.2} = E ∪ Common := by
    ext z
    by_cases hz : z.1 ∈ A <;>
      simp [E, Common, hz, ne_comm]
  have hG : {z : Vec d × Bool | g z.1 ≠ z.2} = F ∪ Common := by
    ext z
    by_cases hz : z.1 ∈ A
    · simp [F, Common, hz, ne_comm]
    · have hEq : h z.1 = g z.1 := not_not.mp hz
      simp [F, Common, hz, hEq, ne_comm]
  have hadd : P.real E + P.real F = (gauss d).real A := by
    rw [← measureReal_union hEF mF, hU]
    unfold Measure.real
    rw [← Measure.map_apply measurable_fst hA, hP.1]
  have hInt : P.real E = ∫ x in A, p x ∂(gauss d) :=
    cg_labelLaw_error_real P h p hP hp hb hA
  dsimp [risk]
  change P.real {z | h z.1 ≠ z.2} - P.real {z | g z.1 ≠ z.2} = _
  rw [hH, hG, measureReal_union hED mC, measureReal_union hFD mC]
  change _ = ∫ x in A, 2 * p x - 1 ∂(gauss d)
  rw [integral_sub ((cg_bounded_alloc_integrable hp hb).restrict.const_mul 2) (integrable_const 1),
    integral_const_mul, setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  linarith

end CondGeoVerif

end CGSource3

-- CGLabelDensity
section CGSource4

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_labelLaw_success {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hP : IsLabelLaw P h p) {A : Set (Vec d)} (hA : MeasurableSet A) :
    P {z | z.1 ∈ A ∧ z.2 = h z.1} =
      ∫⁻ x in A, ENNReal.ofReal (1 - p x) ∂(gauss d) := by
  let E : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ h z.1}
  let C : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 = h z.1}
  have hmC : MeasurableSet C := (measurable_fst hA).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  have hd : Disjoint E C := disjoint_left.mpr (fun z hz hc => hz.2 hc.2)
  have hc : E ∪ C = Prod.fst ⁻¹' A := by
    ext z
    constructor
    · exact fun hz => hz.elim (fun h => h.1) (fun h => h.1)
    · intro hz
      by_cases hh : z.2 = h z.1
      · exact Or.inr ⟨hz,hh⟩
      · exact Or.inl ⟨hz,hh⟩
  have heq : P E + P C = gauss d A := by
    rw [← measure_union hd hmC, hc, ← Measure.map_apply measurable_fst hA, hP.1]
  have hi : (∫⁻ x in A, ENNReal.ofReal (p x) ∂(gauss d)) +
      (∫⁻ x in A, ENNReal.ofReal (1-p x) ∂(gauss d)) = gauss d A := by
    have hAdd := lintegral_add_left (μ := (gauss d).restrict A)
      (f := fun x => ENNReal.ofReal (p x)) (ENNReal.measurable_ofReal.comp hp)
      (fun x => ENNReal.ofReal (1-p x))
    rw [← hAdd]
    have HH : (fun x => ENNReal.ofReal (p x) + ENNReal.ofReal (1-p x)) =
        fun _ => (1 : ℝ≥0∞) := by
      funext x
      rw [← ENNReal.ofReal_add (hb x).1 (sub_nonneg.mpr (hb x).2)]
      simp
    rw [HH, lintegral_const, Measure.restrict_apply_univ, one_mul]
  change P C = _
  apply (ENNReal.add_right_inj (a := P E) (measure_ne_top _ _)).mp
  rw [heq, show P E = _ from hP.2 A hA, hi]

noncomputable def cgWrongGraph {d : ℕ} (h : Vec d → Bool) (x : Vec d) : Vec d × Bool :=
  (x, !h x)

noncomputable def cgRightGraph {d : ℕ} (h : Vec d → Bool) (x : Vec d) : Vec d × Bool :=
  (x, h x)

theorem cg_graphs_measurable {d : ℕ} (h : Vec d → Bool) (hm : Measurable h) :
    Measurable (cgWrongGraph h) ∧ Measurable (cgRightGraph h) := by
  exact ⟨measurable_id.prodMk ((Measurable.of_discrete : Measurable Bool.not).comp hm),
    measurable_id.prodMk hm⟩

/-- Two measurable label graphs give a disjoint decomposition of the law. -/
theorem cg_labelLaw_graphs {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hP : IsLabelLaw P h p) :
    P = ((gauss d).withDensity (fun x => ENNReal.ofReal (p x))).map (cgWrongGraph h) +
      ((gauss d).withDensity (fun x => ENNReal.ofReal (1-p x))).map (cgRightGraph h) := by
  have hmG := cg_graphs_measurable h hm
  ext S hS
  let A := cgWrongGraph h ⁻¹' S
  let B := cgRightGraph h ⁻¹' S
  have hA : MeasurableSet A := hmG.1 hS
  have hB : MeasurableSet B := hmG.2 hS
  let E : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ h z.1}
  let C : Set (Vec d × Bool) := {z | z.1 ∈ B ∧ z.2 = h z.1}
  have hd : Disjoint E C := disjoint_left.mpr (fun z hz hc => hz.2 hc.2)
  have hmC : MeasurableSet C := (measurable_fst hB).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  have wk (z : Vec d × Bool) (hz : z.2 ≠ h z.1) : cgWrongGraph h z.1 = z := by
    refine Prod.ext ?_ ?_
    · rfl
    change (!h z.1) = z.2
    cases ha : h z.1 <;> cases hy : z.2 <;> simp [ha, hy] at *
  have rt (z : Vec d × Bool) (hz : z.2 = h z.1) : cgRightGraph h z.1 = z :=
    Prod.ext rfl hz.symm
  have hpart : S = E ∪ C := by
    ext z
    constructor
    · intro hz
      by_cases hh : z.2 = h z.1
      · exact Or.inr ⟨show cgRightGraph h z.1 ∈ S by rwa [rt z hh],hh⟩
      · exact Or.inl ⟨show cgWrongGraph h z.1 ∈ S by rwa [wk z hh],hh⟩
    · intro hz
      rcases hz with hh | hh
      · have ho : cgWrongGraph h z.1 ∈ S := hh.1
        rwa [wk z hh.2] at ho
      · have ho : cgRightGraph h z.1 ∈ S := hh.1
        rwa [rt z hh.2] at ho
  have hSum : P S =
      (∫⁻ x in A, ENNReal.ofReal (p x) ∂(gauss d)) +
      (∫⁻ x in B, ENNReal.ofReal (1-p x) ∂(gauss d)) := by
    rw [hpart, measure_union hd hmC, show P E = _ from hP.2 A hA,
      show P C = _ from cg_labelLaw_success P h hm p hp hb hP hB]
  rw [hSum, Measure.add_apply, Measure.map_apply hmG.1 hS,
    Measure.map_apply hmG.2 hS, withDensity_apply _ hA, withDensity_apply _ hB]

end CondGeoVerif

end CGSource4

-- CGNormalizedAlloc
section CGSource5

open MeasureTheory ProbabilityTheory

namespace CondGeoVerif

theorem cg_normalized_alloc_measurable {k : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) :
    Measurable (fun p : Vec k × Vec k => normAlloc η e p.1 p.2) :=
  (he.sub_const _).div_const _

theorem cg_normalized_alloc_mean_zero {k : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) :
    (∫ z, normAlloc η e u z ∂(gauss k)) = 0 := by
  unfold normAlloc
  rw [integral_div, integral_sub (cg_bounded_alloc_integrable he.1 he.2.1) (integrable_const _),
      he.2.2.1]
  simp

theorem cg_normalized_alloc_first_zero {k : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    {u : Vec k} (he : e u ∈ errorAllocs 1 η k) (i : Fin k) :
    (∫ z, z i * normAlloc η e u z ∂(gauss k)) = 0 := by
  have hI : Integrable (fun z : Vec k => z i) (gauss k) := by
    let L : Vec k →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) i
    exact L.integrable_comp IsGaussian.integrable_fun_id
  have hIe : Integrable (fun z : Vec k => z i * e u z) (gauss k) := by
    apply hI.mul_bdd he.1.aestronglyMeasurable (c := 1)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (he.2.1 x).1]
    exact (he.2.1 x).2
  have hh (z : Vec k) : z i * normAlloc η e u z =
      ((z i * e u z) - z i * η) / Real.sqrt (η*(1-η)) := by
    unfold normAlloc
    rw [← mul_div_assoc, mul_sub]
  simp_rw [hh]
  rw [integral_div, integral_sub hIe (hI.mul_const _), integral_mul_const,
      he.2.2.2 rfl i, cg_coordinate_mean]
  simp

/-- The standardized allocation has second moment at most one. -/
theorem cg_normalized_alloc_second_le_one {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) :
    (∫ z, normAlloc η e u z ^ 2 ∂(gauss k)) ≤ 1 := by
  let c := Real.sqrt (η*(1-η))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c^2 = η*(1-η) := Real.sq_sqrt (by positivity)
  have hI := cg_bounded_alloc_integrable he.1 he.2.1
  have hsq : Integrable (fun z => (e u z - η)^2) (gauss k) := by
    apply Integrable.of_bound ((he.1.sub_const η).pow_const 2).aestronglyMeasurable 1
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := he.2.1 z
    have H : |e u z - η| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) H 2).trans_eq (by norm_num)
  have hupper : (∫ z, (e u z - η)^2 ∂(gauss k)) ≤ η*(1-η) := by
    have hint : (∫ z, (1-2*η)*e u z + η^2 ∂(gauss k)) = η * (1-η) := by
      rw [integral_add (hI.const_mul _) (integrable_const _),
          integral_const_mul, he.2.2.1]
      simp
      ring
    rw [← hint]
    apply integral_mono hsq ((hI.const_mul _).add (integrable_const _))
    intro z
    have hh := mul_nonneg (he.2.1 z).1 (sub_nonneg.mpr (he.2.1 z).2)
    change (e u z - η)^2 ≤ (1-2*η)*e u z + η^2
    nlinarith
  change (∫ z, ((e u z - η) / c)^2 ∂(gauss k)) ≤ 1
  simp_rw [div_pow]
  rw [integral_div, hc2, div_le_one (by positivity)]
  exact hupper

end CondGeoVerif

end CGSource5

-- CGLikelihoodAlgebra
section CGSource6

namespace CondGeoVerif

/-- Two conditional binary likelihood ratios, averaged under the anchor law. -/
theorem cg_binary_likelihood_product (η e e' : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    η * (e / η) * (e' / η) +
      (1-η) * ((1-e) / (1-η)) * ((1-e') / (1-η)) =
        1 + (e-η)*(e'-η)/(η*(1-η)) := by
  have hh : (1 - η : ℝ) ≠ 0 := by linarith
  field_simp [hη0.ne', hh]
  <;> ring

theorem cg_binary_normalized_likelihood (η e e' : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    η * (e / η) * (e' / η) +
      (1-η) * ((1-e) / (1-η)) * ((1-e') / (1-η)) =
        1 + ((e-η)/Real.sqrt (η*(1-η))) * ((e'-η)/Real.sqrt (η*(1-η))) := by
  rw [cg_binary_likelihood_product η e e' hη0 hη1, div_mul_div_comm]
  congr 2
  rw [← pow_two, Real.sq_sqrt (by positivity)]

theorem cg_binary_likelihood_nonnegative (η e e' : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (he : 0 ≤ e ∧ e ≤ 1) (he' : 0 ≤ e' ∧ e' ≤ 1) :
    0 ≤ 1 + ((e-η)/Real.sqrt (η*(1-η))) * ((e'-η)/Real.sqrt (η*(1-η))) := by
  rw [← cg_binary_normalized_likelihood η e e' hη0 hη1]
  have h1 : 0 ≤ 1-η := by linarith
  have h2 : 0 ≤ 1-e := by linarith [he.2]
  have h3 : 0 ≤ 1-e' := by linarith [he'.2]
  exact add_nonneg
    (mul_nonneg (mul_nonneg hη0.le (div_nonneg he.1 hη0.le)) (div_nonneg he'.1 hη0.le))
    (mul_nonneg (mul_nonneg h1 (div_nonneg h2 h1)) (div_nonneg h3 h1))

end CondGeoVerif

end CGSource6

-- CGLikelihoodRatio
section CGSource7

open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 800000

namespace CondGeoVerif

theorem cg_withDensity_map_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply hf hS, withDensity_apply _ (hf hS),
    setLIntegral_map hS hg hf]
  rfl

noncomputable def cgLabelRatio {d : ℕ} (h : Vec d → Bool) (η : ℝ)
    (p : Vec d → ℝ) (z : Vec d × Bool) : ℝ :=
  if z.2 = h z.1 then (1 - p z.1) / (1 - η) else p z.1 / η

theorem cg_labelRatio_measurable {d : ℕ} {h : Vec d → Bool} (hm : Measurable h)
    {p : Vec d → ℝ} (hp : Measurable p) (η : ℝ) : Measurable (cgLabelRatio h η p) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  · exact (measurable_const.sub (hp.comp measurable_fst)).div_const _
  · exact (hp.comp measurable_fst).div_const _

theorem cg_labelRatio_nonneg {d : ℕ} {h : Vec d → Bool} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {p : Vec d → ℝ} (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z : Vec d × Bool) :
    0 ≤ cgLabelRatio h η p z := by
  unfold cgLabelRatio
  split
  · exact div_nonneg (sub_nonneg.mpr (hb _).2) (by linarith)
  · exact div_nonneg (hb _).1 hη0.le

theorem cg_ratio_error_graph {d : ℕ} (h : Vec d → Bool) (η : ℝ)
    (p : Vec d → ℝ) (x : Vec d) : cgLabelRatio h η p (cgWrongGraph h x) = p x / η := by
  unfold cgLabelRatio cgWrongGraph
  change (if (!h x) = h x then _ else _) = _
  cases hx : h x <;> simp [hx]

theorem cg_ratio_success_graph {d : ℕ} (h : Vec d → Bool) (η : ℝ)
    (p : Vec d → ℝ) (x : Vec d) : cgLabelRatio h η p (cgRightGraph h x) = (1-p x)/(1-η) := by
  simp [cgLabelRatio,cgRightGraph]

/-- Native labeled law has the explicit binary likelihood relative to the constant-noise anchor. -/
theorem cg_labelLaw_withDensity {d : ℕ} (Q P : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (p : Vec d → ℝ) (hp : Measurable p)
    (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hQ : IsLabelLaw Q h (fun _ => η))
    (hP : IsLabelLaw P h p) :
    P = Q.withDensity (fun z => ENNReal.ofReal (cgLabelRatio h η p z)) := by
  let L : Vec d × Bool → ℝ≥0∞ := fun z => ENNReal.ofReal (cgLabelRatio h η p z)
  have hL : Measurable L := ENNReal.measurable_ofReal.comp (cg_labelRatio_measurable hm hp η)
  have hgraphs := cg_graphs_measurable h hm
  rw [cg_labelLaw_graphs Q h hm (fun _ => η) measurable_const (fun _ => ⟨hη0.le,hη1.le⟩) hQ,
    cg_labelLaw_graphs P h hm p hp hb hP, withDensity_add_measure,
    cg_withDensity_map_pullback _ hgraphs.1 hL,
    cg_withDensity_map_pullback _ hgraphs.2 hL]
  change _ =
    (((gauss d).withDensity (fun _ => ENNReal.ofReal η)).withDensity (L ∘ cgWrongGraph h)).map _ +
    (((gauss d).withDensity (fun _ => ENNReal.ofReal (1-η))).withDensity (L ∘ cgRightGraph h)).map _
  rw [← withDensity_mul _ measurable_const (hL.comp hgraphs.1),
      ← withDensity_mul _ measurable_const (hL.comp hgraphs.2)]
  have he : (fun _ : Vec d => ENNReal.ofReal η) * (L ∘ cgWrongGraph h) =
      fun x => ENNReal.ofReal (p x) := by
    funext x
    change ENNReal.ofReal η * ENNReal.ofReal (cgLabelRatio h η p (cgWrongGraph h x)) = _
    rw [cg_ratio_error_graph, ← ENNReal.ofReal_mul hη0.le]
    congr 1
    field_simp
  have hc : (fun _ : Vec d => ENNReal.ofReal (1-η)) * (L ∘ cgRightGraph h) =
      fun x => ENNReal.ofReal (1-p x) := by
    funext x
    have H : 0 < (1-η : ℝ) := by linarith
    change ENNReal.ofReal (1-η) * ENNReal.ofReal (cgLabelRatio h η p (cgRightGraph h x)) = _
    rw [cg_ratio_success_graph, ← ENNReal.ofReal_mul H.le]
    congr 1
    field_simp
  rw [he,hc]

theorem cg_labelLaw_rnDeriv {d : ℕ} (Q P : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (p : Vec d → ℝ) (hp : Measurable p)
    (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hQ : IsLabelLaw Q h (fun _ => η))
    (hP : IsLabelLaw P h p) :
    (fun z => (P.rnDeriv Q z).toReal) =ᵐ[Q] cgLabelRatio h η p := by
  rw [cg_labelLaw_withDensity Q P h hm hη0 hη1 p hp hb hQ hP]
  have H : (Q.withDensity (fun z => ENNReal.ofReal (cgLabelRatio h η p z))).rnDeriv Q =ᵐ[Q]
      (fun z => ENNReal.ofReal (cgLabelRatio h η p z)) :=
    Measure.rnDeriv_withDensity Q
      (ENNReal.measurable_ofReal.comp (cg_labelRatio_measurable hm hp η))
  filter_upwards [H] with x hx
  rw [hx, ENNReal.toReal_ofReal (cg_labelRatio_nonneg hη0 hη1 hb x)]

end CondGeoVerif

end CGSource7

-- CGLikelihoodKernel
section CGSource8

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_label_integral {d : ℕ} (Q : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hQ : IsLabelLaw Q h p) (G : Vec d × Bool → ℝ) (hG : Measurable G)
    (hGi : Integrable G Q) :
    (∫ z, G z ∂Q) =
      (∫ x, p x * G (cgWrongGraph h x) ∂(gauss d)) +
      (∫ x, (1-p x) * G (cgRightGraph h x) ∂(gauss d)) := by
  let e (x : Vec d) := ENNReal.ofReal (p x)
  let c (x : Vec d) := ENNReal.ofReal (1-p x)
  let μe := ((gauss d).withDensity e).map (cgWrongGraph h)
  let μc := ((gauss d).withDensity c).map (cgRightGraph h)
  have he : Measurable e := ENNReal.measurable_ofReal.comp hp
  have hc : Measurable c := ENNReal.measurable_ofReal.comp (measurable_const.sub hp)
  have H : Q = μe + μc := cg_labelLaw_graphs Q h hm p hp hb hQ
  rw [H] at hGi ⊢
  rw [integral_add_measure hGi.left_of_add_measure hGi.right_of_add_measure]
  have hg := cg_graphs_measurable h hm
  change (∫ z, G z ∂μe) + (∫ z, G z ∂μc) = _
  unfold μe μc
  rw [integral_map hg.1.aemeasurable hG.aestronglyMeasurable,
    integral_map hg.2.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul he (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hc (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [(show ∀ x, (e x).toReal = p x from fun x => ENNReal.toReal_ofReal (hb x).1),
    (show ∀ x, (c x).toReal = 1-p x from fun x => ENNReal.toReal_ofReal (sub_nonneg.mpr (hb x).2))]

theorem cg_labelRatio_le {d : ℕ} {h : Vec d → Bool} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {p : Vec d → ℝ} (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z : Vec d × Bool) :
    cgLabelRatio h η p z ≤ 1/η + 1/(1-η) := by
  have hp := hb z.1
  have h1 : 0 < 1-η := by linarith
  unfold cgLabelRatio
  split
  · have hh := div_le_div_of_nonneg_right (show 1-p z.1 ≤ 1 by linarith [hp.1]) h1.le
    linarith [div_nonneg (show 0 ≤ (1 : ℝ) by norm_num) hη0.le]
  · have hh := div_le_div_of_nonneg_right hp.2 hη0.le
    linarith [div_nonneg (show 0 ≤ (1 : ℝ) by norm_num) h1.le]

set_option maxHeartbeats 800000 in
theorem cg_native_label_kernel {d : ℕ} (Q P P' : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : Vec d → Bool) (hm : Measurable h) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (p p' : Vec d → ℝ) (hp : Measurable p) (hp' : Measurable p')
    (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hb' : ∀ x, 0 ≤ p' x ∧ p' x ≤ 1)
    (hQ : IsLabelLaw Q h (fun _ => η)) (hP : IsLabelLaw P h p) (hP' : IsLabelLaw P' h p') :
    likKernel Q P P' =
        1 + ∫ x, ((p x-η)/Real.sqrt (η*(1-η))) * ((p' x-η)/Real.sqrt (η*(1-η))) ∂(gauss d) ∧
      0 ≤ likKernel Q P P' := by
  let G (z : Vec d × Bool) := cgLabelRatio h η p z * cgLabelRatio h η p' z
  let B : ℝ := 1/η + 1/(1-η)
  have hη : 0 < 1-η := by linarith
  have hB : 0 ≤ B := add_nonneg (div_nonneg zero_le_one hη0.le) (div_nonneg zero_le_one hη.le)
  have hG := (cg_labelRatio_measurable hm hp η).mul (cg_labelRatio_measurable hm hp' η)
  have hGm : Measurable G := hG
  have hG0 (z : Vec d × Bool) : 0 ≤ G z :=
    mul_nonneg (cg_labelRatio_nonneg hη0 hη1 hb z) (cg_labelRatio_nonneg hη0 hη1 hb' z)
  have hGb (z : Vec d × Bool) : G z ≤ B*B := by
    exact mul_le_mul (cg_labelRatio_le hη0 hη1 hb z) (cg_labelRatio_le hη0 hη1 hb' z)
      (cg_labelRatio_nonneg hη0 hη1 hb' z) hB
  have hGi : Integrable G Q := by
    apply Integrable.of_bound hGm.aestronglyMeasurable (B*B)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
    exact hGb z
  have he := cg_labelLaw_rnDeriv Q P h hm hη0 hη1 p hp hb hQ hP
  have hc := cg_labelLaw_rnDeriv Q P' h hm hη0 hη1 p' hp' hb' hQ hP'
  have hEQ : likKernel Q P P' = ∫ z, G z ∂Q :=
    integral_congr_ae (by filter_upwards [he,hc] with z h1 h2 using congrArg₂ (· * ·) h1 h2)
  rw [hEQ]
  refine ⟨?_, integral_nonneg hG0⟩
  rw [cg_label_integral Q h hm (fun _ => η) measurable_const (fun _ => ⟨hη0.le,hη1.le⟩) hQ G hGm hGi]
  have hh (f : Vec d → Vec d × Bool) (hf : Measurable f) (a : ℝ) (ha : 0 ≤ a) :
      Integrable (fun x => a * G (f x)) (gauss d) := by
    apply Integrable.of_bound (measurable_const.mul (hGm.comp hf)).aestronglyMeasurable (a*(B*B))
    filter_upwards [] with x
    change ‖a * G (f x)‖ ≤ a*(B*B)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (hG0 (f x)))]
    exact mul_le_mul_of_nonneg_left (hGb (f x)) ha
  have hgraph := cg_graphs_measurable h hm
  rw [← integral_add (hh _ hgraph.1 η hη0.le) (hh _ hgraph.2 _ hη.le)]
  simp_rw [G, cg_ratio_error_graph, cg_ratio_success_graph]
  have hpoint (x : Vec d) :
      η * (p x / η * (p' x / η)) + (1-η)*((1-p x)/(1-η) * ((1-p' x)/(1-η))) =
      1 + (p x-η)/Real.sqrt (η*(1-η)) * ((p' x-η)/Real.sqrt (η*(1-η))) := by
    simpa only [mul_assoc] using cg_binary_normalized_likelihood η (p x) (p' x) hη0 hη1
  simp_rw [hpoint]
  have hprod : Integrable (fun x => (p x-η)/Real.sqrt (η*(1-η)) *
      ((p' x-η)/Real.sqrt (η*(1-η)))) (gauss d) := by
    have H := (hh _ hgraph.1 η hη0.le).add (hh _ hgraph.2 _ hη.le)
    have H' := H.sub (integrable_const (1 : ℝ))
    have HE : (fun x => η * G (cgWrongGraph h x) + (1-η)*G (cgRightGraph h x) - 1) =
        fun x => (p x-η)/Real.sqrt (η*(1-η)) * ((p' x-η)/Real.sqrt (η*(1-η))) := by
      funext x
      simp only [G, cg_ratio_error_graph, cg_ratio_success_graph, hpoint, add_sub_cancel_left]
    exact HE ▸ H'
  rw [integral_add (integrable_const _) hprod]
  simp

end CondGeoVerif

end CGSource8

-- CGGaussianFrame
section CGSource9

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_continuous {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (matVec W) := by
  have h : matVec W = (fun x => W.toEuclideanLin x) := by
    funext x
    exact (Matrix.toEuclideanLin_apply W x).symm
  rw [h]
  exact W.toEuclideanLin.continuous_of_finiteDimensional

private theorem cg_transpose_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1

theorem cg_matVec_mul {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin p) ℝ) (x : Vec p) :
    matVec W (matVec V x) = matVec (W * V) x := by
  unfold matVec
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem cg_norm_frame {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) (t : Vec k) :
    ‖matVec W t‖ = ‖t‖ := by
  have hWt : Wᵀ * W = 1 := hW
  have hh : ⟪matVec W t, matVec W t⟫ = ⟪t, matVec Wᵀ (matVec W t)⟫ := by
    simpa only [Matrix.toEuclideanLin_apply, matVec] using
      (show ⟪W.toEuclideanLin t, W.toEuclideanLin t⟫ =
          ⟪t, Wᵀ.toEuclideanLin (W.toEuclideanLin t)⟫ by
        rw [cg_transpose_adjoint, LinearMap.adjoint_inner_right])
  rw [cg_matVec_mul, hWt] at hh
  have h1 : matVec (1 : Matrix (Fin k) (Fin k) ℝ) t = t := by simp [matVec]
  rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (matVec W t), norm_nonneg t]

theorem cg_gauss_frame_map {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : (gauss d).map (matVec Wᵀ) = gauss k := by
  have hmeas : Measurable (matVec Wᵀ) := (cg_matVec_continuous Wᵀ).measurable
  letI : IsProbabilityMeasure ((gauss d).map (matVec Wᵀ)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((gauss d).map (matVec Wᵀ)) t = charFun (gauss d) (matVec W t) := by
      rw [charFun_apply, charFun_apply,
        integral_map hmeas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      congr 1
      funext x
      have hh : ⟪matVec Wᵀ x, t⟫ = ⟪x, matVec W t⟫ := by
        simpa only [Matrix.toEuclideanLin_apply, matVec] using
          (show ⟪Wᵀ.toEuclideanLin x, t⟫ = ⟪x, W.toEuclideanLin t⟫ by
            rw [← LinearMap.adjoint_inner_right, ← cg_transpose_adjoint, Matrix.transpose_transpose])
      rw [hh]
    _ = charFun (gauss k) t := by rw [charFun_stdGaussian, charFun_stdGaussian, cg_norm_frame hW]

end CondGeoVerif

end CGSource9

-- CGHiddenBlocks
section CGSource10

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_splitU_coord {k D : ℕ} (x : Vec (k+D)) (i : Fin k) :
    splitU x i = x (Fin.castAdd D i) := by
  classical
  have H (a : Fin (k+D)) : a.val = i.val ↔ a = Fin.castAdd D i :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  change (∑ a : Fin (k+D), (if a.val = i.val then (1:ℝ) else 0)*x a) = _
  simp [H, ite_mul]

theorem cg_splitU_continuous {k D : ℕ} : Continuous (splitU : Vec (k+D) → Vec k) :=
  cg_matVec_continuous (coordFrame (k+D) k)ᵀ

theorem cg_splitZ_continuous {k D : ℕ} : Continuous (splitZ : Vec (k+D) → Vec D) := by
  unfold splitZ
  exact (PiLp.continuous_toLp 2 (fun _ : Fin D => ℝ)).comp
    (continuous_pi (fun i => PiLp.continuous_apply 2 (fun _ : Fin (k+D) => ℝ) (Fin.natAdd k i)))

set_option maxHeartbeats 800000 in
theorem cg_gauss_split_blocks (k D : ℕ) :
    (gauss (k+D)).map (fun x => (splitU x, splitZ x)) = (gauss k).prod (gauss D) := by
  let G := gaussianReal 0 1
  let s (x : Fin (k+D) → ℝ) : (Fin k → ℝ) × (Fin D → ℝ) :=
    (fun i => x (Fin.castAdd D i), fun i => x (Fin.natAdd k i))
  have hs : MeasurePreserving s (Measure.pi (fun _ : Fin (k+D) => G))
      ((Measure.pi (fun _ : Fin k => G)).prod (Measure.pi (fun _ : Fin D => G))) := by
    have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin D => ℝ)
      (fun _ => G) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm
    have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin D => ℝ) (fun _ => G)
    convert h2.comp h1 using 1
    funext x
    apply Prod.ext
    · funext i
      change x (Fin.castAdd D i) = MeasurableEquiv.piCongrLeft
        (fun _ : Fin k ⊕ Fin D => ℝ) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm x (Sum.inl i)
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    · funext i
      change x (Fin.natAdd k i) = MeasurableEquiv.piCongrLeft
        (fun _ : Fin k ⊕ Fin D => ℝ) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm x (Sum.inr i)
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  let to₁ := (WithLp.toLp 2 : (Fin k → ℝ) → Vec k)
  let to₂ := (WithLp.toLp 2 : (Fin D → ℝ) → Vec D)
  let to₀ := (WithLp.toLp 2 : (Fin (k+D) → ℝ) → Vec (k+D))
  have m₁ : Measurable to₁ := (PiLp.continuous_toLp 2 _).measurable
  have m₂ : Measurable to₂ := (PiLp.continuous_toLp 2 _).measurable
  have m₀ : Measurable to₀ := (PiLp.continuous_toLp 2 _).measurable
  have hm : Measurable (fun x : Vec (k+D) => (splitU x, splitZ x)) :=
    cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  calc
    _ = (Measure.pi (fun _ : Fin (k+D) => G)).map ((Prod.map to₁ to₂) ∘ s) := by
      have h := (map_pi_eq_stdGaussian (ι := Fin (k+D))).symm
      change ((gauss (k+D)).map (fun x => (splitU x, splitZ x))) = _
      rw [show gauss (k+D) = (Measure.pi (fun _ : Fin (k+D) => G)).map to₀ from h,
        Measure.map_map hm m₀]
      congr 1
      funext x
      apply Prod.ext
      · ext i
        exact cg_splitU_coord (to₀ x) i
      · rfl
    _ = ((Measure.pi (fun _ : Fin k => G)).prod (Measure.pi (fun _ : Fin D => G))).map
          (Prod.map to₁ to₂) := by
      rw [← Measure.map_map (m₁.prodMap m₂) hs.measurable, hs.map_eq]
    _ = _ := by
      rw [← Measure.map_prod_map _ _ m₁ m₂]
      exact congrArg₂ Measure.prod (map_pi_eq_stdGaussian (ι := Fin k))
        (map_pi_eq_stdGaussian (ι := Fin D))

theorem cg_hidden_coordinates_map {k D : ℕ} {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) :
    (gauss (k+D)).map (fun x => (splitU x, matVec Vᵀ (splitZ x))) = (gauss k).prod (gauss k) := by
  have hm := cg_splitU_continuous (k := k) (D := D) |>.measurable.prodMk
    (cg_splitZ_continuous (k := k) (D := D)).measurable
  have hm' := (cg_matVec_continuous Vᵀ).measurable
  have H : (fun x : Vec (k+D) => (splitU (k := k) (D := D) x, matVec Vᵀ (splitZ x))) =
      Prod.map (id : Vec k → Vec k) (matVec Vᵀ) ∘
        (fun x : Vec (k+D) => (splitU x,splitZ x)) := rfl
  rw [H, ← Measure.map_map (measurable_id.prodMap hm') hm, cg_gauss_split_blocks,
      ← Measure.map_prod_map _ _ measurable_id hm', Measure.map_id, cg_gauss_frame_map hV]

end CondGeoVerif

end CGSource10

-- CGHiddenFrame
section CGSource11

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_sqrtGram_symm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (sqrtGram A)ᵀ = sqrtGram A := by
  have H := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᵀ * A))).isHermitian
  simpa [sqrtGram, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using H

noncomputable def cgHiddenFrame {k D : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin D) (Fin k) ℝ) : Matrix (Fin (k+D)) (Fin k) ℝ :=
  fun i j => Fin.addCases (fun a => A a j) (fun b => (V * sqrtGram A) b j) i

theorem cg_hiddenFrame_gram {k D : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin D) (Fin k) ℝ) :
    (cgHiddenFrame A V)ᵀ * cgHiddenFrame A V =
      Aᵀ * A + (V * sqrtGram A)ᵀ * (V * sqrtGram A) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]
  simp [cgHiddenFrame, Matrix.mul_apply]

theorem cg_hiddenFrame_stiefel {k D : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsContraction A) {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) : cgHiddenFrame A V ∈ stiefel (k+D) k := by
  have ha : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ 1 - Aᵀ * A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hs : sqrtGram A * sqrtGram A = 1 - Aᵀ * A := CFC.sqrt_mul_sqrt_self _ ha
  have hv : Vᵀ * V = 1 := hV
  change (cgHiddenFrame A V)ᵀ * cgHiddenFrame A V = 1
  rw [cg_hiddenFrame_gram, Matrix.transpose_mul, cg_sqrtGram_symm]
  have heq : sqrtGram A * Vᵀ * (V * sqrtGram A) = sqrtGram A * (Vᵀ * V) * sqrtGram A := by
    simp only [Matrix.mul_assoc]
  rw [heq, hv, mul_one, hs]
  abel

theorem cg_hiddenFrame_value {k D : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin D) (Fin k) ℝ)
    (x : Vec (k+D)) : matVec Aᵀ (splitU x) + matVec (sqrtGram A) (matVec Vᵀ (splitZ x)) =
      matVec (cgHiddenFrame A V)ᵀ x := by
  rw [cg_matVec_mul, ← cg_sqrtGram_symm A, ← Matrix.transpose_mul]
  ext i
  change (∑ j : Fin k, A j i * splitU x j) +
    (∑ j : Fin D, (V * sqrtGram A) j i * splitZ x j) =
      ∑ j : Fin (k+D), cgHiddenFrame A V j i * x j
  rw [Fin.sum_univ_add]
  simp [cgHiddenFrame, cg_splitU_coord, splitZ]

theorem cg_hiddenFrame_prediction {k D : ℕ} (g : Vec k → Bool)
    (A : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin D) (Fin k) ℝ)
    (x : Vec (k+D)) : hiddenComp g A V x = frameRule g (cgHiddenFrame A V) x := by
  unfold hiddenComp frameRule
  rw [cg_hiddenFrame_value]

theorem cg_hiddenComp_proper {k D : ℕ} {F : Set (Vec k → Bool)} {g : Vec k → Bool}
    (hg : g ∈ F) {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsContraction A)
    {V : Matrix (Fin D) (Fin k) ℝ} (hV : V ∈ stiefel D k) :
    hiddenComp g A V ∈ projClass F (k+D) :=
  ⟨g,hg,cgHiddenFrame A V,cg_hiddenFrame_stiefel hA hV,funext (cg_hiddenFrame_prediction g A V)⟩

end CondGeoVerif

end CGSource11

-- CGGaussianCovariance
section CGSource12

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) (y : Vec m) :
    ⟪matVec W x,y⟫ = ⟪x, matVec Wᵀ y⟫ := by
  have H : Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
  simpa only [Matrix.toEuclideanLin_apply, matVec] using
    (show ⟪W.toEuclideanLin x, y⟫ = ⟪x,Wᵀ.toEuclideanLin y⟫ by
      rw [H, LinearMap.adjoint_inner_right])

theorem cg_gauss_linear_char {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (y : Vec m) :
    charFun ((gauss n).map (matVec W)) y = charFun (gauss n) (matVec Wᵀ y) := by
  have hm := (cg_matVec_continuous W).measurable
  rw [charFun_apply, charFun_apply,
      integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  congr 1
  funext x
  rw [cg_matVec_adjoint]

theorem cg_gauss_linear_map_eq_of_gram {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin m) (Fin p) ℝ) (h : W * Wᵀ = V * Vᵀ) :
    (gauss n).map (matVec W) = (gauss p).map (matVec V) := by
  letI : IsProbabilityMeasure ((gauss n).map (matVec W)) :=
    Measure.isProbabilityMeasure_map (cg_matVec_continuous W).measurable.aemeasurable
  letI : IsProbabilityMeasure ((gauss p).map (matVec V)) :=
    Measure.isProbabilityMeasure_map (cg_matVec_continuous V).measurable.aemeasurable
  apply Measure.ext_of_charFun
  funext y
  rw [cg_gauss_linear_char, cg_gauss_linear_char, charFun_stdGaussian, charFun_stdGaussian]
  have hw : ‖matVec Wᵀ y‖ ^ 2 = ⟪y, matVec (W * Wᵀ) y⟫ := by
    rw [← real_inner_self_eq_norm_sq, cg_matVec_adjoint, Matrix.transpose_transpose, cg_matVec_mul]
  have hv : ‖matVec Vᵀ y‖ ^ 2 = ⟪y, matVec (V * Vᵀ) y⟫ := by
    rw [← real_inner_self_eq_norm_sq, cg_matVec_adjoint, Matrix.transpose_transpose, cg_matVec_mul]
  have hs : ‖matVec Wᵀ y‖ ^ 2 = ‖matVec Vᵀ y‖ ^ 2 := by rw [hw,hv,h]
  have he : ‖matVec Wᵀ y‖ = ‖matVec Vᵀ y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  rw [he]

/-- Concatenation of two frame matrices. -/
noncomputable def cgJoinCols {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) :
    Matrix (Fin D) (Fin (k+k)) ℝ :=
  fun i j => Fin.addCases (fun a => V i a) (fun b => W i b) j

theorem cg_joinCols_gram_eq {D E k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (V' W' : Matrix (Fin E) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (hV' : V' ∈ stiefel E k) (hW' : W' ∈ stiefel E k)
    (h : Vᵀ * W = V'ᵀ * W') :
    (cgJoinCols V W)ᵀ * cgJoinCols V W = (cgJoinCols V' W')ᵀ * cgJoinCols V' W' := by
  have hVV : Vᵀ * V = 1 := hV
  have hWW : Wᵀ * W = 1 := hW
  have hVV' : V'ᵀ * V' = 1 := hV'
  have hWW' : W'ᵀ * W' = 1 := hW'
  have hrev : Wᵀ * V = W'ᵀ * V' := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose h
  ext i j
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · have hh := congrFun (congrFun (hVV.trans hVV'.symm) i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun h i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun hrev i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun (hWW.trans hWW'.symm) i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh

theorem cg_joinCols_split {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) (z : Vec D) :
    (splitU (matVec (cgJoinCols V W)ᵀ z), splitZ (matVec (cgJoinCols V W)ᵀ z)) =
      (matVec Vᵀ z, matVec Wᵀ z) := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [cg_splitU_coord]
    change (∑ j, cgJoinCols V W j (Fin.castAdd k i) * z j) = ∑ j, V j i * z j
    simp [cgJoinCols, -Fin.natAdd_eq_addNat]
  · ext i
    change (∑ j, cgJoinCols V W j (Fin.natAdd k i) * z j) = ∑ j, W j i * z j
    simp [cgJoinCols, -Fin.natAdd_eq_addNat]

theorem cg_gauss_joint_frames_of_cross {D E k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (V' W' : Matrix (Fin E) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (hV' : V' ∈ stiefel E k) (hW' : W' ∈ stiefel E k)
    (h : Vᵀ * W = V'ᵀ * W') :
    (gauss D).map (fun z => (matVec Vᵀ z,matVec Wᵀ z)) =
      (gauss E).map (fun z => (matVec V'ᵀ z,matVec W'ᵀ z)) := by
  have hCov : (cgJoinCols V W)ᵀ * ((cgJoinCols V W)ᵀ)ᵀ =
      (cgJoinCols V' W')ᵀ * ((cgJoinCols V' W')ᵀ)ᵀ := by
    simpa only [Matrix.transpose_transpose] using cg_joinCols_gram_eq V W V' W' hV hW hV' hW' h
  have h1 := cg_gauss_linear_map_eq_of_gram _ _ hCov
  let S (x : Vec (k+k)) : Vec k × Vec k := (splitU x, splitZ x)
  have hS : Measurable S := cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have H := congrArg (Measure.map S) h1
  rw [Measure.map_map hS (cg_matVec_continuous _).measurable,
      Measure.map_map hS (cg_matVec_continuous _).measurable] at H
  have hL : S ∘ matVec (cgJoinCols V W)ᵀ = fun z => (matVec Vᵀ z, matVec Wᵀ z) :=
    funext (cg_joinCols_split V W)
  have hR : S ∘ matVec (cgJoinCols V' W')ᵀ = fun z => (matVec V'ᵀ z, matVec W'ᵀ z) :=
    funext (cg_joinCols_split V' W')
  rw [hL,hR] at H
  exact H

end CondGeoVerif

end CGSource12

-- CGFrameCorrelation
section CGSource13

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_corr_coord_stiefel {d k : ℕ} (h : k ≤ d) : coordFrame d k ∈ stiefel d k := by
  classical
  change (coordFrame d k)ᵀ * coordFrame d k = 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordFrame]
  by_cases hij : i = j
  · subst j
    have H (a : Fin d) : a.val = i.val ↔ a = Fin.castLE h i := by
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [H, Matrix.one_apply]
  · have H (a : Fin d) :
      ((if a.val = i.val then (1 : ℝ) else 0) * (if a.val = j.val then 1 else 0)) = 0 := by
      by_cases ha : a.val = i.val
      · have hb : a.val ≠ j.val := fun hb => hij (Fin.ext (ha.symm.trans hb))
        simp [ha, (show i.val ≠ j.val from fun h => hij (Fin.ext h))]
      · simp [ha]
    simp [H, Matrix.one_apply, hij]

theorem cg_frame_cross_contraction {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) : IsContraction (Vᵀ * W) := by
  let R := Vᵀ * W
  let C := W - V * R
  have hv : Vᵀ * V = 1 := hV
  have hw : Wᵀ * W = 1 := hW
  have hc : Vᵀ * C = 0 := by
    unfold C
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hv, Matrix.one_mul, sub_self]
  have hct : Cᵀ * V = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hc
  have hWsplit : W = V * R + C := by dsimp [C]; abel
  have xcalc : Wᵀ * W = Rᵀ * R + Cᵀ * C := by
    calc
      Wᵀ * W = (V * R + C)ᵀ * (V * R + C) :=
        congrArg (fun M => Mᵀ * M) hWsplit
      _ = _ := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_add, Matrix.mul_assoc Rᵀ Vᵀ (V*R),
          ← Matrix.mul_assoc Vᵀ V R, hv, Matrix.one_mul,
          Matrix.mul_assoc Rᵀ Vᵀ C, hc, Matrix.mul_zero,
          ← Matrix.mul_assoc Cᵀ V R, hct, Matrix.zero_mul, add_zero, zero_add]
  have heq : 1 - Rᵀ * R = Cᵀ * C := by
    rw [← hw, xcalc]
    abel
  change (1 - Rᵀ * R).PosSemidef
  rw [heq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self C

theorem cg_canonical_frame_cross {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) :
    (coordFrame (k+k) k)ᵀ * cgHiddenFrame R 1 = R := by
  classical
  apply Matrix.ext
  intro i j
  have H (a : Fin (k+k)) : a.val = i.val ↔ a = Fin.castAdd k i :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  change (∑ a : Fin (k+k), coordFrame (k+k) k a i * cgHiddenFrame R 1 a j) = R i j
  simp [coordFrame, H, cgHiddenFrame, ite_mul]

theorem cg_frame_pair_map {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) :
    (gauss D).map (fun z => (matVec Vᵀ z,matVec Wᵀ z)) = corrPair (Vᵀ * W) := by
  let R := Vᵀ * W
  let U := coordFrame (k+k) k
  let H := cgHiddenFrame R (1 : Matrix (Fin k) (Fin k) ℝ)
  have hI : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ stiefel k k := by
    change (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1
    simp
  have hU : U ∈ stiefel (k+k) k := cg_corr_coord_stiefel (Nat.le_add_right k k)
  have hH : H ∈ stiefel (k+k) k := cg_hiddenFrame_stiefel (cg_frame_cross_contraction V W hV hW) hI
  have hCross : Vᵀ * W = Uᵀ * H := (cg_canonical_frame_cross R).symm
  have hPair := cg_gauss_joint_frames_of_cross V W U H hV hW hU hH hCross
  have fSplit : Measurable (fun x : Vec (k+k) => (splitU (k := k) x, splitZ (k := k) x)) :=
    cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have hT : Measurable (fun p : Vec k × Vec k =>
      (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)) :=
    measurable_fst.prodMk (((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd))
  have hg (x : Vec (k+k)) :
      matVec Rᵀ (splitU x) + matVec (sqrtGram R) (splitZ x) = matVec Hᵀ x := by
    simpa only [Matrix.transpose_one, matVec, Matrix.one_mulVec, WithLp.toLp_ofLp] using
      cg_hiddenFrame_value R (1 : Matrix (Fin k) (Fin k) ℝ) x
  change _ = corrPair R
  rw [hPair]
  unfold corrPair
  rw [← cg_gauss_split_blocks k k, Measure.map_map hT fSplit]
  have H' : (fun z : Vec (k+k) => (matVec Uᵀ z, matVec Hᵀ z)) =
      (fun p : Vec k × Vec k => (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)) ∘
        (fun x : Vec (k+k) => (splitU (k := k) x, splitZ (k := k) x)) := by
    funext z
    exact Prod.ext rfl (hg z).symm
  rw [H']

end CondGeoVerif

end CGSource13

-- CGChaosOrthogonality
section CGSource14

open MeasureTheory ProbabilityTheory

namespace CondGeoVerif

theorem cg_poly_orthogonality_low {k : ℕ} (j : Fin 2) (b : Vec k → ℝ)
    (hi : Integrable b (gauss k)) (h0 : (∫ x, b x ∂(gauss k)) = 0)
    (h1 : j = 1 → ∀ i : Fin k, Integrable (fun z => z i * b z) (gauss k) ∧
      (∫ z, z i * b z ∂(gauss k)) = 0)
    (q : MvPolynomial (Fin k) ℝ) (hq : q.totalDegree < (j : ℕ)+1) :
    (∫ z, b z * MvPolynomial.eval (fun i => z i) q ∂(gauss k)) = 0 := by
  classical
  let T (a : Fin k →₀ ℕ) (z : Vec k) :=
    b z * MvPolynomial.eval (fun i => z i) (MvPolynomial.monomial a (q.coeff a))
  have hT (a : Fin k →₀ ℕ) (ha : a ∈ q.support) :
      Integrable (T a) (gauss k) ∧ (∫ z, T a z ∂(gauss k)) = 0 := by
    have H : a.degree ≤ q.totalDegree := MvPolynomial.le_totalDegree ha
    by_cases hz : a.degree = 0
    · have ha' : a = 0 := (Finsupp.degree_eq_zero_iff a).mp hz
      have hEq : T a = fun z => b z * q.coeff a := by
        funext z; simp [T, MvPolynomial.eval_monomial, ha']
      rw [hEq, integral_mul_const, h0, zero_mul]
      exact ⟨hi.mul_const _, rfl⟩
    · have hJ : j = 1 := by
        have hj : (j : ℕ) < 2 := j.isLt
        apply Fin.ext
        change (j : ℕ) = 1
        omega
      have hd : a.degree = 1 := by
        have hj : (j : ℕ) < 2 := j.isLt
        omega
      obtain ⟨i, hi⟩ := (show a ∈ Set.range (fun i : Fin k => Finsupp.single i 1) by
        rw [Finsupp.range_single_one]; exact hd)
      have hEq : T a = fun z => (z i * b z) * q.coeff a := by
        funext z
        rw [← hi]
        dsimp only [T]
        rw [← MvPolynomial.C_mul_X_eq_monomial, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring
      rw [hEq, integral_mul_const, (h1 hJ i).2, zero_mul]
      exact ⟨(h1 hJ i).1.mul_const _, rfl⟩
  have heq (z : Vec k) : b z * MvPolynomial.eval (fun i => z i) q =
      ∑ a ∈ q.support, T a z := by
    have H := congrArg (MvPolynomial.eval (fun i => z i)) q.as_sum
    rw [map_sum] at H
    rw [H, Finset.mul_sum]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun a ha => (hT a ha).1)]
  exact Finset.sum_eq_zero (fun a ha => (hT a ha).2)

theorem cg_normalized_low_orthogonality {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k)
    (q : MvPolynomial (Fin k) ℝ) (hq : q.totalDegree < (j : ℕ)+1) :
    (∫ z, normAlloc η e u z * MvPolynomial.eval (fun i => z i) q ∂(gauss k)) = 0 := by
  let B := normAlloc η e u
  have hI := cg_bounded_alloc_integrable he.1 he.2.1
  have hBI : Integrable B (gauss k) :=
    (hI.sub (integrable_const _)).div_const _
  refine cg_poly_orthogonality_low j B hBI (cg_normalized_alloc_mean_zero j he) ?_ q hq
  intro hj i
  have he1 : e u ∈ errorAllocs 1 η k := hj ▸ he
  refine ⟨?_, cg_normalized_alloc_first_zero he1 i⟩
  have hI : Integrable (fun z : Vec k => z i) (gauss k) := by
    let L : Vec k →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) i
    exact L.integrable_comp IsGaussian.integrable_fun_id
  have hIe : Integrable (fun z : Vec k => z i * e u z) (gauss k) := by
    apply hI.mul_bdd he.1.aestronglyMeasurable (c := 1)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (he.2.1 x).1]
    exact (he.2.1 x).2
  have H (z : Vec k) : z i * B z =
      ((z i * e u z) - z i * η) / Real.sqrt (η*(1-η)) := by
    dsimp [B,normAlloc]
    rw [← mul_div_assoc, mul_sub]
  simp_rw [H]
  exact (hIe.sub (hI.mul_const _)).div_const _

theorem cg_normalized_memLp_two {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) :
    MemLp (normAlloc η e u) 2 (gauss k) := by
  let c := Real.sqrt (η*(1-η))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hm : Measurable (normAlloc η e u) := (he.1.sub_const _).div_const _
  apply MemLp.of_bound hm.aestronglyMeasurable (1/c)
  filter_upwards [] with x
  change ‖(e u x - η)/c‖ ≤ 1/c
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hc.le]
  have hb := he.2.1 x
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩) hc.le

end CondGeoVerif


end CGSource14

-- CGChaosBoundary
section CGSource15

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

theorem cg_corrPair_zero {k : ℕ} :
    corrPair (0 : Matrix (Fin k) (Fin k) ℝ) = (gauss k).prod (gauss k) := by
  have H : sqrtGram (0 : Matrix (Fin k) (Fin k) ℝ) = 1 := by simp [sqrtGram, CFC.sqrt_one]
  simpa [corrPair,H,matVec,Prod.mk.eta] using (Measure.map_id (μ := (gauss k).prod (gauss k)))

theorem cg_corrPair_centered_independent {k : ℕ} (b c : Vec k → ℝ)
    (hb : Integrable b (gauss k)) (hc : Integrable c (gauss k))
    (hmean : (∫ x, b x ∂(gauss k)) = 0) :
    (∫ p, b p.1 * c p.2 ∂(corrPair (0 : Matrix (Fin k) (Fin k) ℝ))) = 0 := by
  rw [cg_corrPair_zero, integral_prod_mul, hmean, zero_mul]

theorem cg_corrPair_fst {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) :
    (corrPair R).map Prod.fst = gauss k := by
  have hM : Measurable (fun p : Vec k × Vec k =>
      (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)) :=
    measurable_fst.prodMk (((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd))
  unfold corrPair
  rw [Measure.map_map measurable_fst hM]
  change ((gauss k).prod (gauss k)).map Prod.fst = _
  simp

theorem cg_corrPair_snd {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (hR : IsContraction R) :
    (corrPair R).map Prod.snd = gauss k := by
  let V : Matrix (Fin k) (Fin k) ℝ := 1
  have hV : V ∈ stiefel k k := by change Vᵀ * V = 1; simp [V]
  let g (p : Vec k × Vec k) := matVec Rᵀ p.1 + matVec (sqrtGram R) p.2
  have hg : Measurable g :=
    ((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd)
  let s (x : Vec (k+k)) : Vec k × Vec k := (splitU x, splitZ x)
  have hs : Measurable s := cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have heq : g ∘ s = matVec (cgHiddenFrame R V)ᵀ := by
    funext x
    have H := cg_hiddenFrame_value R V x
    have H1 : matVec Vᵀ (splitZ x) = splitZ x := by simp [V,matVec]
    rw [H1] at H
    exact H
  unfold corrPair
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hg)]
  change ((gauss k).prod (gauss k)).map g = _
  rw [← cg_gauss_split_blocks k k, Measure.map_map hg hs, heq,
    cg_gauss_frame_map (cg_hiddenFrame_stiefel hR hV)]

/-- Endpoint estimate for any correlation, including singular laws.
The interior improvement by the correlation norm requires chaos cancellation. -/
theorem cg_corrPair_cauchy {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (b c : Vec k → ℝ)
    (hb : MemLp b 2 (gauss k)) (hc : MemLp c 2 (gauss k)) :
    |∫ p, b p.1 * c p.2 ∂(corrPair R)| ≤
      Real.sqrt (∫ x, b x^2 ∂(gauss k)) * Real.sqrt (∫ x, c x^2 ∂(gauss k)) := by
  let Q := corrPair R
  let f (p : Vec k × Vec k) := b p.1
  let g (p : Vec k × Vec k) := c p.2
  have hfst : MeasurePreserving Prod.fst Q (gauss k) := ⟨measurable_fst, cg_corrPair_fst R⟩
  have hsnd : MeasurePreserving Prod.snd Q (gauss k) := ⟨measurable_snd, cg_corrPair_snd R hR⟩
  have hf : MemLp f 2 Q := hb.comp_measurePreserving hfst
  have hg : MemLp g 2 Q := hc.comp_measurePreserving hsnd
  have H := integral_mul_norm_le_Lp_mul_Lq (μ := Q) (f := f) (g := g) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have he1 : (∫ p, f p^2 ∂Q) = ∫ x, b x^2 ∂(gauss k) := by
    change (∫ p, b p.1^2 ∂Q) = _
    have hm : AEStronglyMeasurable (fun x => b x^2) (Q.map Prod.fst) :=
      hfst.map_eq.symm ▸ hb.integrable_sq.aestronglyMeasurable
    rw [← integral_map hfst.measurable.aemeasurable hm, hfst.map_eq]
  have he2 : (∫ p, g p^2 ∂Q) = ∫ x, c x^2 ∂(gauss k) := by
    change (∫ p, c p.2^2 ∂Q) = _
    have hm : AEStronglyMeasurable (fun x => c x^2) (Q.map Prod.snd) :=
      hsnd.map_eq.symm ▸ hc.integrable_sq.aestronglyMeasurable
    rw [← integral_map hsnd.measurable.aemeasurable hm, hsnd.map_eq]
  change |∫ p, f p * g p ∂Q| ≤ _
  calc
    _ ≤ ∫ p, ‖f p‖ * ‖g p‖ ∂Q := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        (norm_integral_le_integral_norm (f := fun p => f p * g p) (μ := Q))
    _ ≤ _ := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow, he1, he2] using H

end CondGeoVerif


end CGSource15

-- CGFrameKernel
section CGSource16

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_normalized_abs_bound {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) (z : Vec k) :
    |normAlloc η e u z| ≤ 1 / Real.sqrt (η*(1-η)) := by
  have hc : 0 < Real.sqrt (η*(1-η)) := by positivity
  unfold normAlloc
  rw [abs_div, abs_of_nonneg hc.le]
  have hb := he.2.1 z
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩) hc.le

theorem cg_hiddenErr_measurable {k D : ℕ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (V : Matrix (Fin D) (Fin k) ℝ) :
    Measurable (hiddenErr e V) :=
  he.comp (cg_splitU_continuous.measurable.prodMk
    ((cg_matVec_continuous Vᵀ).measurable.comp cg_splitZ_continuous.measurable))

set_option maxHeartbeats 900000 in
theorem cg_hidden_kernel_equalities {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q PV PW : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (V W : Matrix (Fin D) (Fin k) ℝ)
    (hPV : IsLabelLaw (PV : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (hPW : IsLabelLaw (PW : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (hiddenErr e W)) :
    let a : ℝ := 1 - 2*η
    let Δ : Matrix (Fin D) (Fin k) ℝ → Vec (k+D) → ℝ := fun V' x =>
      sgn (f (splitU x)) * (1 - 2 * hiddenErr e V' x) - a * sgn (f (splitU x))
    let K := likKernel (Q : Measure (Vec (k+D) × Bool)) (PV : Measure (Vec (k+D) × Bool))
      (PW : Measure (Vec (k+D) × Bool))
    K = 1 + (∫ x, Δ V x * Δ W x ∂(gauss (k+D))) / (1 - a^2) ∧
    K = 1 + ∫ u, ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D) ∂(gauss k) ∧
    0 ≤ K := by
  intro a Δ K
  let c := Real.sqrt (η*(1-η))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c^2 = η*(1-η) := Real.sq_sqrt (by positivity)
  have heB (S : Matrix (Fin D) (Fin k) ℝ) (x : Vec (k+D)) :
      0 ≤ hiddenErr e S x ∧ hiddenErr e S x ≤ 1 :=
    (heE (splitU x)).2.1 _
  let bV (x : Vec (k+D)) := (hiddenErr e V x-η)/c
  let bW (x : Vec (k+D)) := (hiddenErr e W x-η)/c
  obtain ⟨hK,hK0⟩ := cg_native_label_kernel (Q : Measure (Vec (k+D) × Bool))
    (PV : Measure (Vec (k+D) × Bool)) (PW : Measure (Vec (k+D) × Bool))
    (fun x => f (splitU x)) (hf.comp cg_splitU_continuous.measurable)
    hη0 hη1 (hiddenErr e V) (hiddenErr e W) (cg_hiddenErr_measurable he V)
    (cg_hiddenErr_measurable he W) (heB V) (heB W) hQ hPV hPW
  change K = 1 + ∫ x, bV x * bW x ∂(gauss (k+D)) at hK
  refine ⟨?_,?_,hK0⟩
  · have hden : 1 - a^2 = 4*c^2 := by rw [hc2]; dsimp [a]; ring
    have H (x : Vec (k+D)) : Δ V x * Δ W x = (4*c^2) * (bV x * bW x) := by
      have hh : sgn (f (splitU x)) ^ 2 = 1 := by cases f (splitU x) <;> norm_num [sgn]
      have hΔ (S : Matrix (Fin D) (Fin k) ℝ) : Δ S x =
          -2 * sgn (f (splitU x)) * (hiddenErr e S x - η) := by dsimp [Δ,a]; ring
      rw [hΔ V, hΔ W]
      dsimp [bV,bW]
      calc
        _ = 4 * sgn (f (splitU x))^2 * ((hiddenErr e V x-η)*(hiddenErr e W x-η)) := by ring
        _ = _ := by rw [hh]; field_simp [hc.ne'] <;> ring
    simp_rw [H]
    rw [integral_const_mul, hden]
    have hn : (4*c^2 : ℝ) ≠ 0 := by positivity
    rw [mul_comm (4*c^2), mul_div_cancel_right₀ _ hn]
    exact hK
  · let G (p : Vec k × Vec D) :=
      normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)
    have hG : Measurable G := by
      exact ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
        ((cg_matVec_continuous Vᵀ).measurable.comp measurable_snd))).mul
        ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
          ((cg_matVec_continuous Wᵀ).measurable.comp measurable_snd)))
    have hGi : Integrable G ((gauss k).prod (gauss D)) := by
      apply Integrable.of_bound hG.aestronglyMeasurable ((1/c)*(1/c))
      filter_upwards [] with p
      change |normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)| ≤ _
      rw [abs_mul]
      exact mul_le_mul (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _)
        (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _) (abs_nonneg _) (by positivity)
    have hs : Measurable (fun x : Vec (k+D) => (splitU x, splitZ x)) :=
      cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
    have H : (∫ x, bV x * bW x ∂(gauss (k+D))) = ∫ p, G p ∂((gauss k).prod (gauss D)) := by
      change (∫ x, G (splitU x, splitZ x) ∂(gauss (k+D))) = _
      rw [← integral_map hs.aemeasurable hG.aestronglyMeasurable, cg_gauss_split_blocks]
    rw [hK,H,integral_prod _ hGi]

end CondGeoVerif

end CGSource16

-- CGDensityProducts
section CGSource17

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace CondGeoVerif

theorem cg_lintegral_ofReal_finite_product {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)] (f : I → X → ℝ)
    (hf : ∀ i, Measurable (f i)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ B) :
    (∫⁻ x, ENNReal.ofReal (∏ i, f i (x i)) ∂Measure.pi μ) =
      ∏ i, (∫⁻ x, ENNReal.ofReal (f i x) ∂(μ i)) := by
  classical
  have hb' (i : I) : Integrable (f i) (μ i) := by
    apply Integrable.of_bound (hf i).aestronglyMeasurable B
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hb i x).1]
    exact (hb i x).2
  have hP : Integrable (fun x => ∏ i, f i (x i)) (Measure.pi μ) := by
    apply Integrable.of_bound (Finset.measurable_prod _ (fun i _ =>
      (hf i).comp (measurable_pi_apply i))).aestronglyMeasurable (B^Fintype.card I)
    filter_upwards [] with x
    have H : 0 ≤ ∏ i, f i (x i) := Finset.prod_nonneg (fun i _ => (hb i _).1)
    change ‖∏ i, f i (x i)‖ ≤ B ^ Fintype.card I
    rw [Real.norm_eq_abs,abs_of_nonneg H]
    calc
      _ ≤ ∏ _ : I, B := Finset.prod_le_prod (fun i _ => (hb i _).1) (fun i _ => (hb i _).2)
      _ = _ := by simp
  rw [← ofReal_integral_eq_lintegral_ofReal hP
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg (fun i _ => (hb i _).1)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => (hb i x).1))]
  exact Finset.prod_congr rfl (fun i _ =>
    ofReal_integral_eq_lintegral_ofReal (hb' i) (Filter.Eventually.of_forall fun x => (hb i x).1))

theorem cg_pi_withDensity_real {X I : Type*} [MeasurableSpace X] [Fintype I]
    (Q P : Measure X) [IsFiniteMeasure Q] [IsFiniteMeasure P]
    (L : X → ℝ) (hL : Measurable L) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, 0 ≤ L x ∧ L x ≤ B) (hP : P = Q.withDensity (fun x => ENNReal.ofReal (L x))) :
    Measure.pi (fun _ : I => P) =
      (Measure.pi (fun _ : I => Q)).withDensity (fun xs => ENNReal.ofReal (∏ i, L (xs i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [cg_lintegral_ofReal_finite_product (fun i => Q.restrict (s i)) (fun _ => L)
      (fun _ => hL) hB (fun _ => hb)]
  simp_rw [hP]
  exact Finset.prod_congr rfl (fun i _ => (withDensity_apply _ (hs i)).symm)

/-- A mixture of explicit densities has the integrated density. -/
theorem cg_bind_withDensity {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) (Q : Measure X) [SFinite ν] [SFinite Q]
    (f : U × X → ℝ≥0∞) (hf : Measurable f) :
    ν.bind (fun u => Q.withDensity (fun x => f (u,x))) =
      Q.withDensity (fun x => ∫⁻ u, f (u,x) ∂ν) := by
  have hme : Measurable (fun u => Q.withDensity (fun x => f (u,x))) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [withDensity_apply _ hS]
    exact hf.lintegral_prod_right' (ν := Q.restrict S)
  ext S hS
  rw [Measure.bind_apply hS hme.aemeasurable, withDensity_apply _ hS]
  simp_rw [withDensity_apply _ hS]
  exact lintegral_lintegral_swap (μ := ν) (ν := Q.restrict S) hf.aemeasurable

end CondGeoVerif

end CGSource17

-- CGDensityMixture
section CGSource18

open MeasureTheory Set
open scoped ENNReal BigOperators

set_option maxHeartbeats 280000

namespace CondGeoVerif

section

variable {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]

noncomputable def cgSampleDensity (g : U × X → ℝ) (n : ℕ) (u : U) (x : Fin n → X) : ℝ :=
  ∏ i, g (u,x i)

theorem cgSampleDensity_measurable (g : U × X → ℝ) (hm : Measurable g) (n : ℕ) :
    Measurable (fun p : U × (Fin n → X) => cgSampleDensity g n p.1 p.2) := by
  unfold cgSampleDensity
  exact Finset.measurable_prod _ (fun i _ =>
    hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem cgSampleDensity_bounded (g : U × X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B) (n : ℕ) (u : U) (xs : Fin n → X) :
    0 ≤ cgSampleDensity g n u xs ∧ cgSampleDensity g n u xs ≤ B^n := by
  unfold cgSampleDensity
  refine ⟨Finset.prod_nonneg (fun i _ => (hb (u,xs i)).1), ?_⟩
  have H := Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin n => B)
    (fun i _ => (hb (u,xs i)).1) (fun i _ => (hb (u,xs i)).2)
  simpa using H

noncomputable def cgMixtureDensity (ν : Measure U) (g : U × X → ℝ) (n : ℕ) (x : Fin n → X) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (cgSampleDensity g n u x) ∂ν

theorem cgMixtureDensity_measurable (ν : Measure U) [SFinite ν]
    (g : U × X → ℝ) (hm : Measurable g) (n : ℕ) :
    Measurable (cgMixtureDensity ν g n) :=
  (ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)).lintegral_prod_left'

theorem cgMixtureDensity_bound (ν : Measure U) [IsProbabilityMeasure ν]
    (g : U × X → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B)
    (n : ℕ) (x : Fin n → X) : cgMixtureDensity ν g n x ≤ ENNReal.ofReal (B^n) := by
  calc
    _ ≤ ∫⁻ _ : U, ENNReal.ofReal (B^n) ∂ν :=
      lintegral_mono (fun u => ENNReal.ofReal_le_ofReal (cgSampleDensity_bounded g hB hb n u x).2)
    _ = _ := by simp

theorem cg_sample_mixture_eq {P : U → Measure X} [∀ u, IsFiniteMeasure (P u)]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B)
    (hP : ∀ᵐ u ∂ν, P u = Q.withDensity (fun x => ENNReal.ofReal (g (u,x)))) (n : ℕ) :
    ν.bind (fun u => Measure.pi (fun _ : Fin n => P u)) =
      (Measure.pi (fun _ : Fin n => Q)).withDensity (cgMixtureDensity ν g n) := by
  have heq : (fun u => Measure.pi (fun _ : Fin n => P u)) =ᵐ[ν]
      (fun u => (Measure.pi (fun _ : Fin n => Q)).withDensity
        (fun x => ENNReal.ofReal (cgSampleDensity g n u x))) := by
    filter_upwards [hP] with u hu
    exact cg_pi_withDensity_real Q (P u) (fun x => g (u,x))
      (hm.comp (measurable_const.prodMk measurable_id)) hB (fun x => hb (u,x)) hu
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let F : U × (Fin n → X) → ℝ≥0∞ := fun z => ENNReal.ofReal (cgSampleDensity g n z.1 z.2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)
  calc
    _ = ν.bind (fun u => Qn.withDensity (fun x => F (u,x))) := Measure.bind_congr_right heq
    _ = _ := cg_bind_withDensity ν Qn F hF

/-- The nonnegative second moment of the mixture density is the moment of
two independent latent states and n independent observations. -/
theorem cg_sample_mixture_cross_moment (ν : Measure U) [IsProbabilityMeasure ν]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B) (n : ℕ) :
    (∫⁻ x, (cgMixtureDensity ν g n x)^2 ∂(Measure.pi (fun _ : Fin n => Q))) =
      ∫⁻ q, (∫⁻ x, ENNReal.ofReal (g (q.1,x)*g (q.2,x)) ∂Q)^n ∂(ν.prod ν) := by
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let F (z : (Fin n → X) × (U × U)) := ENNReal.ofReal (cgSampleDensity g n z.2.1 z.1) *
    ENNReal.ofReal (cgSampleDensity g n z.2.2 z.1)
  have hF : Measurable F := by
    have H := ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)
    exact (H.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      (H.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have he (xs : Fin n → X) : cgMixtureDensity ν g n xs ^2 =
      ∫⁻ q, F (xs,q) ∂(ν.prod ν) := by
    have hh : Measurable (fun u => ENNReal.ofReal (cgSampleDensity g n u xs)) :=
      (ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)).comp
        (measurable_id.prodMk measurable_const)
    rw [show (fun q => F (xs,q)) = fun q => ENNReal.ofReal (cgSampleDensity g n q.1 xs) *
        ENNReal.ofReal (cgSampleDensity g n q.2 xs) from rfl, lintegral_prod_mul hh.aemeasurable hh.aemeasurable]
    rw [pow_two]
    rfl
  change (∫⁻ x, (cgMixtureDensity ν g n x)^2 ∂Qn) = _
  rw [lintegral_congr he]
  have hswap := lintegral_lintegral_swap (μ := Qn) (ν := ν.prod ν)
    (f := fun xs q => F (xs,q)) (by exact hF.aemeasurable)
  rw [hswap]
  apply lintegral_congr
  intro q
  let d (x : X) := g (q.1,x)*g (q.2,x)
  have hd : Measurable d :=
    (hm.comp (measurable_const.prodMk measurable_id)).mul
      (hm.comp (measurable_const.prodMk measurable_id))
  have hdb (x : X) : 0 ≤ d x ∧ d x ≤ B*B := by
    exact ⟨mul_nonneg (hb (q.1,x)).1 (hb (q.2,x)).1,
      mul_le_mul (hb (q.1,x)).2 (hb (q.2,x)).2 (hb (q.2,x)).1 hB⟩
  have hh (xs : Fin n → X) : F (xs,q) = ENNReal.ofReal (∏ i, d (xs i)) := by
    unfold F cgSampleDensity d
    rw [Finset.prod_mul_distrib, ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => (hb _).1))]
  rw [lintegral_congr hh]
  rw [cg_lintegral_ofReal_finite_product (fun _ : Fin n => Q) (fun _ => d)
      (fun _ => hd) (mul_nonneg hB hB) (fun _ => hdb)]
  simp [d]

end

end CondGeoVerif

end CGSource18

-- CGTVChi
section CGSource19

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_density_real_bounded {X : Type*} [MeasurableSpace X] {Q : Measure X}
    [IsProbabilityMeasure Q] {L : X → ℝ≥0∞} (hL : Measurable L) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, L x ≤ ENNReal.ofReal B) :
    (∀ x, L x ≠ ⊤) ∧ (∀ x, 0 ≤ (L x).toReal ∧ (L x).toReal ≤ B) ∧
      Integrable (fun x => (L x).toReal) Q := by
  have ht (x : X) : L x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb x)
  have hc (x : X) : 0 ≤ (L x).toReal ∧ (L x).toReal ≤ B := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb x)
  have hi : Integrable (fun x => (L x).toReal) Q := by
    apply Integrable.of_bound (ENNReal.measurable_toReal.comp hL).aestronglyMeasurable B
    filter_upwards [] with x
    change ‖(L x).toReal‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (hc x).1]
    exact (hc x).2
  exact ⟨ht,hc,hi⟩

theorem cg_density_integral_mass {X : Type*} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {L : X → ℝ≥0∞} (hL : Measurable L)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, L x ≤ ENNReal.ofReal B) (hP : P = Q.withDensity L) :
    (∫ x, (L x).toReal ∂Q) = 1 := by
  obtain ⟨ht,hc,hi⟩ := cg_density_real_bounded (Q := Q) hL hB hb
  have H := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => (hc x).1)
  simp_rw [ENNReal.ofReal_toReal (ht _)] at H
  have hmass : (∫⁻ x, L x ∂Q) = 1 := by
    calc
      _ = Q.withDensity L univ := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := by rw [← hP, measure_univ]
  rw [hmass,← ENNReal.ofReal_one] at H
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun x => (hc x).1)) zero_le_one).mp H

set_option maxHeartbeats 1000000 in
theorem cg_tv_le_half_sqrt_chi {X : Type*} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {L : X → ℝ≥0∞} (hL : Measurable L)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, L x ≤ ENNReal.ofReal B) (hP : P = Q.withDensity L) :
    MarkovChainCLT.tvDist P Q ≤ (1/2) * Real.sqrt (chiSq P Q) := by
  obtain ⟨ht,hc,hi⟩ := cg_density_real_bounded (Q := Q) hL hB hb
  let l (x : X) := (L x).toReal
  let g (x : X) := l x - 1
  have hlm : Measurable l := ENNReal.measurable_toReal.comp hL
  have hmass : (∫ x, l x ∂Q) = 1 := cg_density_integral_mass Q P hL hB hb hP
  have hgi : Integrable g Q := hi.sub (integrable_const _)
  have hg0 : (∫ x, g x ∂Q) = 0 := by
    unfold g
    rw [integral_sub hi (integrable_const _), hmass]
    simp
  have hgsq : Integrable (fun x => g x^2) Q := by
    apply Integrable.of_bound ((hlm.sub_const _).pow_const 2).aestronglyMeasurable ((B+1)^2)
    filter_upwards [] with x
    change ‖g x^2‖ ≤ (B+1)^2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h := hc x
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) 2
  have hgLp : MemLp g 2 Q := (memLp_two_iff_integrable_sq hgi.aestronglyMeasurable).mpr hgsq
  have hlLp : MemLp l 2 Q := by
    apply MemLp.of_bound hlm.aestronglyMeasurable B
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hc x).1]
    exact (hc x).2
  have hRn : (fun x => (P.rnDeriv Q x).toReal) =ᵐ[Q] l := by
    rw [hP]
    exact (Measure.rnDeriv_withDensity Q hL).mono (fun x hx => congrArg ENNReal.toReal hx)
  have hchi : chiSq P Q = ∫ x, g x^2 ∂Q := by
    unfold chiSq
    have H := integral_congr_ae (hRn.mono fun x hx => congrArg (fun y : ℝ => y^2) hx)
    rw [H]
    have hpoint (x : X) : g x^2 = (l x^2 - 2*l x)+1 := by dsimp [g]; ring
    simp_rw [hpoint]
    have him : Integrable l Q := hi
    change (∫ x, l x^2 ∂Q) - 1 =
      ∫ x, (((fun y => l y^2) - (fun y => 2 * l y)) x + (fun _ => (1:ℝ)) x) ∂Q
    rw [integral_add (hlLp.integrable_sq.sub (him.const_mul 2)) (integrable_const 1)]
    change _ = (∫ x, l x^2 - 2*l x ∂Q) + _
    rw [integral_sub hlLp.integrable_sq (him.const_mul 2)]
    rw [integral_const_mul, hmass]
    simp
    ring
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := Q) (f := g) (g := fun _ => (1:ℝ))
    Real.HolderConjugate.two_two (by simpa using hgLp) (memLp_const 1)
  have hCS : (∫ x, |g x| ∂Q) ≤ Real.sqrt (∫ x, g x^2 ∂Q) := by
    simpa only [Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,sq_abs,
      ← Real.sqrt_eq_rpow, integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,Real.sqrt_one,one_pow]
      using hholder
  unfold MarkovChainCLT.tvDist
  apply csSup_le
  · exact ⟨0,∅,MeasurableSet.empty,by simp⟩
  rintro r ⟨A,hA,rfl⟩
  have hAden : (P A).toReal = ∫ x in A, l x ∂Q := by
    rw [hP, withDensity_apply _ hA]
    change (∫⁻ x, L x ∂(Q.restrict A)).toReal = ∫ x, l x ∂(Q.restrict A)
    exact (integral_toReal hL.aemeasurable
      (Filter.Eventually.of_forall fun x => (ht x).lt_top)).symm
  have hAg : (P A).toReal - (Q A).toReal = ∫ x in A, g x ∂Q := by
    unfold g
    have hil : Integrable l (Q.restrict A) := hi.restrict
    rw [hAden, integral_sub hil (integrable_const _), setIntegral_const]
    simp [Measure.real]
  have hAc : (∫ x in Aᶜ, g x ∂Q) = -(∫ x in A, g x ∂Q) := by
    have H := integral_add_compl hA hgi
    linarith
  have h1 : |∫ x in A, g x ∂Q| ≤ ∫ x in A, |g x| ∂Q := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f := g) (μ := Q.restrict A))
  have h2 : |∫ x in A, g x ∂Q| ≤ ∫ x in Aᶜ, |g x| ∂Q := by
    have H := norm_integral_le_integral_norm (f := g) (μ := Q.restrict Aᶜ)
    simpa only [Real.norm_eq_abs,hAc,abs_neg] using H
  have hh := integral_add_compl hA hgi.abs
  rw [hAg,hchi]
  linarith

end CondGeoVerif

end CGSource19

-- CGMixtureReal
section CGSource20

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

set_option maxHeartbeats 1500000 in
theorem cg_mixture_chi_real {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B) (n : ℕ) (Pn : Measure (Fin n → X))
    (hPn : Pn = (Measure.pi (fun _ : Fin n => Q)).withDensity (cgMixtureDensity ν g n)) :
    1 + chiSq Pn (Measure.pi (fun _ : Fin n => Q)) =
      ∫ q, (∫ x, g (q.1,x)*g (q.2,x) ∂Q)^n ∂(ν.prod ν) := by
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let L := cgMixtureDensity ν g n
  let d (q : U × U) (x : X) := g (q.1,x)*g (q.2,x)
  let J (q : U × U) := ∫⁻ x, ENNReal.ofReal (d q x) ∂Q
  have hL : Measurable L := cgMixtureDensity_measurable ν g hm n
  have hLt (x : Fin n → X) : L x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cgMixtureDensity_bound ν g hB hb n x)
  have hd : Measurable (fun z : (U × U) × X => d z.1 z.2) :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hd0 (q : U × U) (x : X) : 0 ≤ d q x := mul_nonneg (hb _).1 (hb _).1
  have hdb (q : U × U) (x : X) : d q x ≤ B*B :=
    mul_le_mul (hb (q.1,x)).2 (hb (q.2,x)).2 (hb (q.2,x)).1 hB
  have hJ : Measurable J :=
    (ENNReal.measurable_ofReal.comp hd).lintegral_prod_right'
  have hJt (q : U × U) : J q ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (B*B)) ENNReal.ofReal_ne_top ?_
    calc
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal (B*B) ∂Q :=
        lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hdb q x))
      _ = _ := by simp
  have heq (q : U × U) : (J q).toReal = ∫ x, d q x ∂Q := by
    have hm' : AEMeasurable (fun x => ENNReal.ofReal (d q x)) Q :=
      (ENNReal.measurable_ofReal.comp
        (hd.comp (measurable_const.prodMk measurable_id))).aemeasurable
    calc
      _ = ∫ x, (ENNReal.ofReal (d q x)).toReal ∂Q :=
        (integral_toReal hm' (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => ENNReal.toReal_ofReal (hd0 q x))
  have hre : (fun x => (Pn.rnDeriv Qn x).toReal ^ 2) =ᵐ[Qn] fun x => (L x).toReal ^ 2 := by
    rw [hPn]
    exact (Measure.rnDeriv_withDensity Qn hL).mono (fun x hx => congrArg (fun y : ℝ≥0∞ => y.toReal^2) hx)
  change 1 + chiSq Pn Qn = ∫ q, (∫ x, d q x ∂Q)^n ∂(ν.prod ν)
  unfold chiSq
  rw [integral_congr_ae hre]
  rw [show 1 + ((∫ x, (L x).toReal ^ 2 ∂Qn) - 1) = (∫ x, (L x).toReal ^ 2 ∂Qn) by ring]
  have H := congrArg ENNReal.toReal (cg_sample_mixture_cross_moment ν Q g hm hB hb n)
  change (∫⁻ x, L x^2 ∂Qn).toReal = (∫⁻ q, J q^n ∂(ν.prod ν)).toReal at H
  rw [← integral_toReal (hL.pow_const 2).aemeasurable
      (Filter.Eventually.of_forall fun x => (ENNReal.pow_ne_top (hLt x)).lt_top),
    ← integral_toReal (hJ.pow_const n).aemeasurable
      (Filter.Eventually.of_forall fun q => (ENNReal.pow_ne_top (hJt q)).lt_top)] at H
  simp_rw [ENNReal.toReal_pow, heq] at H
  exact H

end CondGeoVerif
end CGSource20

-- CGExactMixture
section CGSource21

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_joint_hiddenErr {k D : ℕ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) :
    Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) => hiddenErr e p.1 p.2) := by
  refine he.comp ((cg_splitU_continuous.measurable.comp measurable_snd).prodMk ?_)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp (measurable_pi_iff.mpr ?_)
  intro i
  change Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) =>
    ∑ d : Fin D, p.1 d i * splitZ p.2 d)
  apply Finset.measurable_sum
  intro d hd
  have hm : Measurable (fun M : Matrix (Fin D) (Fin k) ℝ => M d i) := by
    change Measurable (fun M : Fin D → Fin k → ℝ => M d i)
    exact (measurable_pi_apply i).comp
      (measurable_pi_apply d : Measurable (fun M : Fin D → Fin k → ℝ => M d))
  have ha : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) => p.1 d i) :=
    hm.comp measurable_fst
  have hb : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) => splitZ p.2 d) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin D => ℝ) d).measurable.comp
      cg_splitZ_continuous.measurable).comp measurable_snd)
  exact ha.mul hb

theorem cg_joint_labelRatio {k D : ℕ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2))
    (h : Vec (k+D) → Bool) (hh : Measurable h) (η : ℝ) :
    Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × (Vec (k+D) × Bool) =>
      cgLabelRatio h η (hiddenErr e p.1) p.2) := by
  have H : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × (Vec (k+D) × Bool) =>
      hiddenErr e p.1 p.2.1) := (cg_joint_hiddenErr (D := D) he).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold cgLabelRatio
  apply Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
    (hh.comp (measurable_fst.comp measurable_snd)))
  · exact (measurable_const.sub H).div_const _
  · exact H.div_const _

set_option maxHeartbeats 1500000 in
theorem cg_mixture_probability {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (P : U → Measure X) [∀ u, IsProbabilityMeasure (P u)]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B)
    (hP : ∀ᵐ u ∂ν, P u = Q.withDensity (fun x => ENNReal.ofReal (g (u,x)))) (n : ℕ) :
    IsProbabilityMeasure (ν.bind (fun u => Measure.pi (fun _ : Fin n => P u))) := by
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let d (u : U) := Qn.withDensity (fun x => ENNReal.ofReal (cgSampleDensity g n u x))
  have hd : Measurable d := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [d, withDensity_apply _ hS]
    exact (ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)).lintegral_prod_right'
  have heq : (fun u => Measure.pi (fun _ : Fin n => P u)) =ᵐ[ν] d := by
    filter_upwards [hP] with u hu
    exact cg_pi_withDensity_real Q (P u) (fun x => g (u,x))
      (hm.comp (measurable_const.prodMk measurable_id)) hB (fun x => hb (u,x)) hu
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (hd.aemeasurable.congr heq.symm)]
  calc
    _ = ∫⁻ _ : U, (1 : ℝ≥0∞) ∂ν := by simp
    _ = _ := by simp

theorem cg_kernel_measurable_ae {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (P : U → Measure X) (g : U × X → ℝ) (hm : Measurable g)
    (hg : ∀ z, 0 ≤ g z)
    (hP : ∀ᵐ u ∂ν, P u = Q.withDensity (fun x => ENNReal.ofReal (g (u,x)))) :
    AEMeasurable (fun z : U × U => likKernel Q (P z.1) (P z.2)) (ν.prod ν) := by
  let G (z : (U × U) × X) := g (z.1.1,z.2)*g (z.1.2,z.2)
  have hG : Measurable G :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  apply (hG.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable.aemeasurable.congr
  have ha : ∀ᵐ z : U × U ∂(ν.prod ν), P z.1 = Q.withDensity
      (fun x => ENNReal.ofReal (g (z.1,x))) := Measure.quasiMeasurePreserving_fst.ae hP
  have hb : ∀ᵐ z : U × U ∂(ν.prod ν), P z.2 = Q.withDensity
      (fun x => ENNReal.ofReal (g (z.2,x))) := Measure.quasiMeasurePreserving_snd.ae hP
  filter_upwards [ha,hb] with z h1 h2
  unfold likKernel
  rw [h1,h2]
  apply integral_congr_ae
  have H (u : U) : Measurable (fun x => ENNReal.ofReal (g (u,x))) :=
    (ENNReal.measurable_ofReal.comp hm).comp (measurable_const.prodMk measurable_id)
  filter_upwards [Measure.rnDeriv_withDensity Q (H z.1), Measure.rnDeriv_withDensity Q (H z.2)]
    with x h1 h2
  change _ = _ * _
  rw [h1,h2,ENNReal.toReal_ofReal (hg _),ENNReal.toReal_ofReal (hg _)]

set_option maxHeartbeats 700000 in
theorem cg_eq_B_5_first_two {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (PV : Matrix (Fin D) (Fin k) ℝ → ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : ∀ V ∈ stiefel D k,
      IsLabelLaw (PV V : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) (n : ℕ) :
    let Pn := frameMixture (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
      (fun V => (PV V : Measure (Vec (k + D) × Bool))) n
    let Qn := Measure.pi (fun _ : Fin n => (Q : Measure (Vec (k + D) × Bool)))
    1 + chiSq Pn Qn = ∫ p, likKernel (Q : Measure (Vec (k + D) × Bool))
        (PV p.1 : Measure (Vec (k + D) × Bool)) (PV p.2 : Measure (Vec (k + D) × Bool)) ^ n
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) ∧
    MarkovChainCLT.tvDist Pn Qn ≤ (1 / 2) * Real.sqrt (chiSq Pn Qn) ∧
    AEMeasurable (fun a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
      likKernel (Q : Measure (Vec (k+D) × Bool)) (PV a.1 : Measure (Vec (k+D) × Bool)) (PV a.2 : Measure (Vec (k+D) × Bool)))
      ((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) := by
  intro Pn Qn
  let U := Matrix (Fin D) (Fin k) ℝ
  let X := Vec (k + D) × Bool
  let q : Measure X := Q
  let v : Measure U := ν
  let p (u : U) : Measure X := PV u
  letI : IsProbabilityMeasure q := Q.prop
  letI : IsProbabilityMeasure v := ν.prop
  letI (u : U) : IsProbabilityMeasure (p u) := (PV u).prop
  let h (x : Vec (k+D)) := f (splitU x)
  let g (z : U × X) := cgLabelRatio h η (hiddenErr e z.1) z.2
  let B : ℝ := 1/η + 1/(1-η)
  have heta : η < 1 := by linarith
  have hh : Measurable h := hf.comp cg_splitU_continuous.measurable
  have hm : Measurable g := cg_joint_labelRatio he h hh η
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have herr (u : U) (x : Vec (k+D)) : 0 ≤ hiddenErr e u x ∧ hiddenErr e u x ≤ 1 :=
    (heE (splitU x)).2.1 _
  have hb (z : U × X) : 0 ≤ g z ∧ g z ≤ B :=
    ⟨cg_labelRatio_nonneg hη0 heta (herr z.1) z.2,cg_labelRatio_le hη0 heta (herr z.1) z.2⟩
  have hs : ∀ᵐ u ∂v, u ∈ stiefel D k := ae_iff.mpr hν.1
  have hden (u : U) (hu : u ∈ stiefel D k) :
      p u = q.withDensity (fun x => ENNReal.ofReal (g (u,x))) :=
    cg_labelLaw_withDensity q (p u) h hh hη0 heta (hiddenErr e u)
      (cg_hiddenErr_measurable he u) (herr u) hQ (hPV u hu)
  have hae : ∀ᵐ u ∂v, p u = q.withDensity (fun x => ENNReal.ofReal (g (u,x))) :=
    hs.mono hden
  letI : IsProbabilityMeasure Pn := cg_mixture_probability v q p g hm hB hb hae n
  letI : IsProbabilityMeasure Qn := by dsimp [Qn]; infer_instance
  have hPn : Pn = Qn.withDensity (cgMixtureDensity v g n) :=
    cg_sample_mixture_eq v q g hm hB hb hae n
  refine ⟨?_, cg_tv_le_half_sqrt_chi Qn Pn (cgMixtureDensity_measurable v g hm n)
    (pow_nonneg hB _) (cgMixtureDensity_bound v g hB hb n) hPn,
      cg_kernel_measurable_ae v q p g hm (fun z => (hb z).1) hae⟩
  calc
    _ = ∫ a, (∫ x, g (a.1,x)*g (a.2,x) ∂q)^n ∂(v.prod v) :=
      cg_mixture_chi_real v q g hm hB hb n Pn hPn
    _ = _ := by
      apply integral_congr_ae
      have hleft : ∀ᵐ a : U × U ∂(v.prod v), a.1 ∈ stiefel D k :=
        Measure.quasiMeasurePreserving_fst.ae hs
      have hright : ∀ᵐ a : U × U ∂(v.prod v), a.2 ∈ stiefel D k :=
        Measure.quasiMeasurePreserving_snd.ae hs
      filter_upwards [hleft,hright] with a ha hb
      congr 1
      unfold likKernel
      apply integral_congr_ae
      have h1 := cg_labelLaw_rnDeriv q (p a.1) h hh hη0 heta (hiddenErr e a.1)
        (cg_hiddenErr_measurable he a.1) (herr a.1) hQ (hPV _ ha)
      have h2 := cg_labelLaw_rnDeriv q (p a.2) h hh hη0 heta (hiddenErr e a.2)
        (cg_hiddenErr_measurable he a.2) (herr a.2) hQ (hPV _ hb)
      filter_upwards [h1,h2] with x hx hy
      exact (congrArg₂ (· * ·) hx hy).symm

end CondGeoVerif
end CGSource21

-- CGFrameMoments
section CGSource22

open Set MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ENNReal NNReal

namespace CondGeoVerif

private noncomputable def cgRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    StrongDual ℝ (Vec n) :=
  innerSL ℝ (WithLp.toLp 2 (M i))

private theorem cgRow_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (x : Vec n) : cgRow M i x = matVec M x i := by
  rw [cgRow, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [matVec, Matrix.mulVec, dotProduct, mul_comm]

private theorem cgRow_integrable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Integrable (fun x : Vec n => (matVec M x i)^2) (gauss n) := by
  simp_rw [← cgRow_apply]
  have h : MemLp (cgRow M i) 2 (gauss n) :=
    (IsGaussian.memLp_two_id (μ := gauss n)).continuousLinearMap_comp (cgRow M i)
  exact h.integrable_sq

private theorem cgRow_square {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∫ x, (matVec M x i)^2 ∂(gauss n)) = ∑ j, M i j ^ 2 := by
  simp_rw [← cgRow_apply]
  have h := variance_dual_stdGaussian (cgRow M i)
  rw [variance_eq_integral (cgRow M i).continuous.aemeasurable, integral_strongDual_stdGaussian] at h
  simpa only [sub_zero, cgRow, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq] using h

theorem cg_matVec_integrable_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun x => ‖matVec M x‖ ^ 2) (gauss n) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ (fun i _ => cgRow_integrable M i)

theorem cg_matVec_mean_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (∫ x, ‖matVec M x‖ ^ 2 ∂(gauss n)) = frob M ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => cgRow_integrable M i)]
  simp_rw [cgRow_square]
  rw [frob, Real.sq_sqrt (by positivity)]

theorem cg_frob_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frob Mᵀ = frob M := by
  unfold frob
  congr 1
  simpa [Matrix.transpose_apply] using
    (Finset.sum_comm (f := fun (i : Fin n) (j : Fin m) => M j i ^ 2))

theorem cg_matVec_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) :
    matVec M x - matVec N x = matVec (M - N) x := by
  unfold matVec
  rw [Matrix.sub_mulVec]
  rfl

theorem cg_frame_tail {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) {r : ℝ≥0}
    (hr : 0 < r) :
    gauss d {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ≤
      ENNReal.ofReal (frob (W - W') ^ 2 / (r : ℝ) ^ 2) := by
  let M := (W - W')ᵀ
  let g : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖matVec M x‖ ^ 2)
  have hg : Measurable g := by
    exact (ENNReal.continuous_ofReal.measurable.comp
      ((cg_matVec_continuous M).norm.pow 2).measurable)
  have hpos : 0 < (r : ℝ) ^ 2 := by positivity
  have ht : {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ⊆
      {x | ENNReal.ofReal ((r : ℝ)^2) ≤ g x} := by
    intro x hx
    change (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x) at hx
    rw [edist_dist, dist_eq_norm, cg_matVec_sub, ← Matrix.transpose_sub] at hx
    change (r : ℝ≥0∞) < ENNReal.ofReal ‖matVec M x‖ at hx
    have hh : (r : ℝ) < ‖matVec M x‖ := by
      by_contra! h
      have hh' := ENNReal.ofReal_le_ofReal h
      exact hx.not_ge (by simpa using hh')
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ r.2 hh.le 2)
  refine (measure_mono ht).trans ?_
  refine (meas_ge_le_lintegral_div hg.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans_eq ?_
  change ((∫⁻ x, ENNReal.ofReal (‖matVec M x‖ ^ 2) ∂(gauss d)) /
      ENNReal.ofReal ((r : ℝ) ^ 2)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (cg_matVec_integrable_norm_sq M)
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖matVec M x‖),
      cg_matVec_mean_norm_sq, cg_frob_transpose, ENNReal.ofReal_div_of_pos hpos]

end CondGeoVerif

end CGSource22

-- CGVolumetricNet
section CGSource23

open MeasureTheory Set Metric
open scoped ENNReal

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A finite collection of r-separated centers in a bounded ball has a
dimension-proportional logarithmic size bound, by disjoint smaller balls. -/
theorem cg_card_separated_ball (s : Finset E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y) :
    (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let d := Module.finrank ℝ E
  let c : ℝ≥0∞ := (volume : Measure E) (ball 0 1)
  have hc : 0 < c := measure_ball_pos volume _ (by norm_num)
  have hc' : c ≠ ∞ := measure_ball_ne_top
  have hb (x : E) {a : ℝ} (ha : 0 < a) :
      (volume : Measure E) (ball x a) = ENNReal.ofReal (a ^ d) * c :=
    Measure.addHaar_ball_of_pos volume x ha
  have hd : Set.PairwiseDisjoint (↑s : Set E) (fun x => ball x r) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [hsep x hx y hy hxy]
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball (0 : E) (R+r) := by
    intro y hy
    simp only [mem_iUnion, mem_ball] at hy ⊢
    obtain ⟨x, hx, hdist⟩ := hy
    have H := dist_triangle y x (0 : E)
    simp only [dist_zero_right] at H ⊢
    linarith [hs x hx, (show dist y (0 : E) = ‖y‖ from dist_zero_right y)]
  have heq : (volume : Measure E) (⋃ x ∈ s, ball x r) =
      (s.card : ℝ≥0∞) * (ENNReal.ofReal (r ^ d) * c) := by
    rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)]
    simp_rw [hb _ hr]
    simp
  have hle := measure_mono (μ := (volume : Measure E)) hsub
  rw [heq, hb 0 (by linarith)] at hle
  have ht := ENNReal.toReal_mono (b := ENNReal.ofReal ((R+r)^d) * c)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc') hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ r^d by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (R+r)^d by positivity)] at ht
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc'
  have hu : (s.card : ℝ) * r^d ≤ (R+r)^d := by
    rw [← mul_assoc] at ht
    exact le_of_mul_le_mul_right ht hcR
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr d)).mpr hu

/-- An internal finite net of a bounded set, with a volumetric size bound. -/
theorem cg_internal_net_of_bounded {A : Set E} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ 2*r) ∧
      (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  classical
  let Ok (s : Finset E) : Prop := (↑s : Set E) ⊆ A ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r ≤ dist x y
  let B : ℝ := ((R+r)/r) ^ Module.finrank ℝ E
  let P (n : ℕ) := ∃ s : Finset E, Ok s ∧ s.card = n
  have hsize {s : Finset E} (hs : Ok s) : (s.card : ℝ) ≤ B :=
    cg_card_separated_ball s hR hr (fun x hx => hA x (hs.1 hx)) hs.2
  have hsizeNat {s : Finset E} (hs : Ok s) : s.card ≤ ⌈B⌉₊ := by
    exact_mod_cast (hsize hs).trans (Nat.le_ceil B)
  have hzero : P 0 := ⟨∅, by simp [Ok], by simp⟩
  let N := Nat.findGreatest P ⌈B⌉₊
  obtain ⟨s, hs, hcard⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s, hs.1, ?_, hsize hs⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun H => (by linarith [h x H, dist_self x] : False)
  let t := insert x s
  have ht : Ok t := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hh : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      exact hh.elim (fun h => h ▸ hx) (fun hn => hs.1 hn)
    · intro y hy z hz hyz
      have hay : y = x ∨ y ∈ s := Finset.mem_insert.mp hy
      have haz : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      rcases hay with hyx | hys
      · rcases haz with hzx | hzs
        · exact (hyz (hyx.trans hzx.symm)).elim
        · rw [hyx]; exact (h z hzs).le
      · rcases haz with hzx | hzs
        · rw [hzx, dist_comm]; exact (h y hys).le
        · exact hs.2 y hys z hzs hyz
  have htc : t.card = N + 1 := by rw [show t = insert x s from rfl, Finset.card_insert_of_notMem hxs, hcard]
  have hmax := Nat.le_findGreatest (hsizeNat ht) (show P t.card from ⟨t, ht, rfl⟩)
  change t.card ≤ N at hmax
  omega

end

end CGSource23

-- CGFrameNet
section CGSource24

open Set Metric ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

private noncomputable def cgVecMat {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin k) :=
  WithLp.toLp 2 (fun p => W p.1 p.2)

private theorem cg_vecMat_norm {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    ‖cgVecMat W‖ = frob W := by
  rw [EuclideanSpace.norm_eq, frob]
  congr 1
  simpa only [cgVecMat, Finset.univ_product_univ, Finset.sum_product,
    Real.norm_eq_abs, sq_abs] using
    (Finset.sum_product (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin k)))
      (f := fun p : Fin d × Fin k => W p.1 p.2 ^ 2))

private theorem cg_vecMat_dist {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) :
    dist (cgVecMat W) (cgVecMat W') = frob (W-W') := by
  rw [dist_eq_norm, ← cg_vecMat_norm]
  rfl

theorem cg_stiefel_frob {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : frob W = Real.sqrt k := by
  have hh : Wᵀ * W = 1 := hW
  have hcol (j : Fin k) : ∑ i : Fin d, W i j ^ 2 = 1 := by
    have H := congrFun (congrFun hh j) j
    simp [Matrix.mul_apply, Matrix.transpose_apply, pow_two] at H ⊢
    exact H
  unfold frob
  congr 1
  rw [Finset.sum_comm]
  simp [hcol]

/-- At fixed feature count, the logarithm of the number of frame candidates
grows at most linearly with ambient dimension. -/
theorem cg_stiefel_finite_net (d k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Net : Finset (Matrix (Fin d) (Fin k) ℝ), (↑Net : Set _) ⊆ stiefel d k ∧
      (∀ W ∈ stiefel d k, ∃ V ∈ Net, frob (W-V) ≤ ρ) ∧
      (Net.card : ℝ) ≤ ((Real.sqrt k + ρ/2)/(ρ/2)) ^ (d*k) := by
  classical
  let A := cgVecMat '' stiefel d k
  have hA (z : EuclideanSpace ℝ (Fin d × Fin k)) (hz : z ∈ A) :
      ‖z‖ ≤ Real.sqrt k := by
    rcases hz with ⟨W, hW, rfl⟩
    rw [cg_vecMat_norm, cg_stiefel_frob hW]
  obtain ⟨S, hS, hnet, hc⟩ := cg_internal_net_of_bounded
    (A := A) (Real.sqrt_nonneg k) (show 0 < ρ/2 by linarith) hA
  let decode (z : EuclideanSpace ℝ (Fin d × Fin k)) : Matrix (Fin d) (Fin k) ℝ :=
    fun i j => z (i,j)
  have he (z : EuclideanSpace ℝ (Fin d × Fin k)) : cgVecMat (decode z) = z := by
    ext p; rfl
  have hd (W : Matrix (Fin d) (Fin k) ℝ) : decode (cgVecMat W) = W := by
    ext i j; rfl
  refine ⟨S.image decode, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨W, hW, rfl⟩ := hS hz
    simpa [hd] using hW
  · intro W hW
    obtain ⟨z, hz, hzdist⟩ := hnet (cgVecMat W) ⟨W,hW,rfl⟩
    refine ⟨decode z, Finset.mem_image.mpr ⟨z,hz,rfl⟩, ?_⟩
    rw [← cg_vecMat_dist, he]
    linarith
  · have hcard := (show ((S.image decode).card : ℝ) ≤ (S.card : ℝ) by exact_mod_cast Finset.card_image_le)
    refine hcard.trans ?_
    simpa [finrank_euclideanSpace] using hc

end CondGeoVerif

end CGSource24

-- CGHaarGaussian
section CGSource25

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace CondGeoVerif

theorem cg_gauss_norm_sq_integrable (D : ℕ) :
    Integrable (fun z : Vec D => ‖z‖ ^ 2) (gauss D) := by
  simpa [matVec] using cg_matVec_integrable_norm_sq (1 : Matrix (Fin D) (Fin D) ℝ)

theorem cg_gauss_norm_sq_mean (D : ℕ) :
    (∫ z : Vec D, ‖z‖ ^ 2 ∂(gauss D)) = D := by
  have H := cg_matVec_mean_norm_sq (1 : Matrix (Fin D) (Fin D) ℝ)
  have hc : (1 : Matrix (Fin D) (Fin D) ℝ) ∈ ProjLikeRetr.Stiefel.stiefel D D := by
    change (1 : Matrix (Fin D) (Fin D) ℝ)ᵀ * 1 = 1
    simp
  simpa [matVec,cg_stiefel_frob hc,Real.sq_sqrt] using H

theorem cg_unit_inner_gaussian {D : ℕ} (u : Vec D) (hu : ‖u‖ = 1) :
    (gauss D).map (fun z => ⟪u,z⟫) = gaussianReal 0 1 := by
  let L : StrongDual ℝ (Vec D) := innerSL ℝ u
  change (stdGaussian (Vec D)).map L = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  dsimp [L]
  simp [innerSL_apply_norm,hu]

/-- Jensen for the positive exponential in lower-integral form, even when the
right-hand side is infinite. -/
theorem cg_exp_jensen_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  let G (x : X) := Real.exp (f x)
  by_cases hh : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) = ⊤
  · rw [show (fun x => ENNReal.ofReal (Real.exp (f x))) =
      (fun x => ENNReal.ofReal (G x)) from rfl,hh]
    exact le_top
  · have hm : Measurable G := Real.continuous_exp.measurable.comp hf
    have hG : Integrable G μ := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm G).mpr (by
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, G] at *
      exact lt_top_iff_ne_top.mpr hh)⟩
    have H := convexOn_exp.map_integral_le (μ := μ) Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun x => mem_univ (f x)) hi hG
    change ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂μ
    rw [← ofReal_integral_eq_lintegral_ofReal hG (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal H

set_option maxHeartbeats 800000 in
theorem cg_gaussian_exp_square {a : ℝ} (ha : a < 1/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*x^2)) ∂(gaussianReal 0 1)) =
      ENNReal.ofReal ((1-2*a)^ (-(1/2 : ℝ))) := by
  let b := 1/2-a
  have hb : 0 < b := sub_pos.mpr ha
  have hc : 0 < 1-2*a := by linarith
  let C := (Real.sqrt (2*Real.pi))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcalc (x : ℝ) :
      gaussianPDFReal 0 1 x * Real.exp (a*x^2) = C * Real.exp (-b*x^2) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero, C]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [b]
    ring
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  simp only [Pi.mul_apply, gaussianPDF]
  simp_rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),hcalc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).const_mul C)
        (Filter.Eventually.of_forall fun x => mul_nonneg hC (Real.exp_pos _).le),
      integral_const_mul, integral_gaussian]
  congr 1
  dsimp [C]
  rw [mul_comm, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  have he : (Real.pi / b) / (2 * Real.pi) = (1-2*a)⁻¹ := by
    field_simp [Real.pi_pos.ne',hb.ne',hc.ne']
    dsimp [b]
    ring
  rw [he, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hc.le]

end CondGeoVerif

end CGSource25

-- CGHaarRotation
section CGSource26

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace CondGeoVerif

theorem cg_unit_rotation {D : ℕ} (u v : Vec D) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ∃ R : Vec D ≃ₗᵢ[ℝ] Vec D, R u = v := by
  by_cases hn : u+v = 0
  · exact ⟨LinearIsometryEquiv.neg ℝ, (neg_eq_of_add_eq_zero_right hn)⟩
  let R := (ℝ ∙ (u+v)).reflection
  have hh : 2 * ⟪u+v,u⟫ = ‖u+v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_comm v u]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu,hv]
    ring
  have hn' : 0 < ‖u+v‖^2 := pow_pos (norm_pos_iff.mpr hn) 2
  have hs : 2 * (⟪u+v,u⟫ / ‖u+v‖^2) = 1 := by
    rw [← mul_div_assoc,hh,div_self hn'.ne']
  refine ⟨R,?_⟩
  dsimp only [R]
  rw [Submodule.reflection_singleton_apply]
  have hTwo (x : Vec D) : (2:ℕ) • x = (2:ℝ) • x := by simp [two_nsmul,two_smul]
  rw [hTwo, smul_smul, RCLike.ofReal_real_eq_id, id_eq, hs, one_smul]
  abel

theorem cg_matrix_rotation {D : ℕ} (R : Vec D ≃ₗᵢ[ℝ] Vec D) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin D) ℝ, ∀ z, matVec O z = R z := by
  let O : Matrix (Fin D) (Fin D) ℝ := Matrix.toEuclideanLin.symm R.toLinearEquiv.toLinearMap
  have hL : O.toEuclideanLin = R.toLinearEquiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hm (x : Vec D) : matVec O x = R x := by
    calc
      _ = O.toEuclideanLin x := (Matrix.toEuclideanLin_apply O x).symm
      _ = _ := by rw [hL]; rfl
  refine ⟨O,?_,hm⟩
  rw [Matrix.mem_orthogonalGroup_iff']
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  change matVec (Oᵀ*O) z = matVec (1 : Matrix (Fin D) (Fin D) ℝ) z
  rw [← cg_matVec_mul]
  have h1 : matVec (1 : Matrix (Fin D) (Fin D) ℝ) z = z := by simp [matVec]
  rw [h1]
  apply ext_inner_left ℝ
  intro x
  rw [← cg_matVec_adjoint O x (matVec O z), hm,hm,R.inner_map_map]

noncomputable def cgFrameColumn {D k : ℕ} (V : Matrix (Fin D) (Fin k) ℝ) (j : Fin k) : Vec D :=
  WithLp.toLp 2 (fun i => V i j)

theorem cg_frameColumn_measurable {D k : ℕ} (j : Fin k) :
    Measurable (fun V : Matrix (Fin D) (Fin k) ℝ => cgFrameColumn V j) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr (fun i => (measurable_pi_apply j).comp (measurable_pi_apply i)))

theorem cg_frameColumn_norm {D k : ℕ} {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) (j : Fin k) : ‖cgFrameColumn V j‖ = 1 := by
  have H : Vᵀ*V = 1 := hV
  have H' := congrFun (congrFun H j) j
  have hs : ‖cgFrameColumn V j‖^2 = (1:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [cgFrameColumn,Matrix.mul_apply,pow_two] using H'
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs

theorem cg_frameColumn_invariant {D k : ℕ} (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw ν) (j : Fin k) (R : Vec D ≃ₗᵢ[ℝ] Vec D) :
    (ν.map (fun W => cgFrameColumn W j)).map R = ν.map (fun W => cgFrameColumn W j) := by
  obtain ⟨O,hO,hEq⟩ := cg_matrix_rotation R
  let L (W : Matrix (Fin D) (Fin k) ℝ) := O*W
  have hL : Measurable L := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro l
    change Measurable (fun W : Matrix (Fin D) (Fin k) ℝ => ∑ p, O i p * W p l)
    exact Finset.measurable_sum _ fun p _ =>
      measurable_const.mul ((measurable_pi_apply l : Measurable (fun y : Fin k → ℝ => y l)).comp
        (measurable_pi_apply p : Measurable (fun W : Fin D → Fin k → ℝ => W p)))
  rw [Measure.map_map R.continuous.measurable (cg_frameColumn_measurable j)]
  have he : (R ∘ (fun W => cgFrameColumn W j)) = (fun W => cgFrameColumn W j) ∘ L := by
    funext W
    change R (cgFrameColumn W j) = cgFrameColumn (O*W) j
    rw [← hEq]
    rfl
  rw [he, ← Measure.map_map (cg_frameColumn_measurable j) hL, hν.2 O hO]

end CondGeoVerif

end CGSource26

-- CGHaarScalarExp
section CGSource27

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option maxHeartbeats 900000

namespace CondGeoVerif

theorem cg_radial_exp {D : ℕ} (ν : Measure (Vec D))
    (hν : ∀ R : Vec D ≃ₗᵢ[ℝ] Vec D, ν.map R = ν)
    (u : Vec D) (hu : ‖u‖ = 1) (a : ℝ) (z : Vec D) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖z‖^2 * ⟪u,x⟫^2)) ∂ν) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * ⟪z,x⟫^2)) ∂ν := by
  by_cases hz : z = 0
  · simp [hz]
  let v := ‖z‖⁻¹ • z
  have hn : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  obtain ⟨R,hR⟩ := cg_unit_rotation u v hu hv
  have hscale : z = ‖z‖ • R u := by
    rw [hR]
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  let T (x : Vec D) := ENNReal.ofReal (Real.exp (a * ⟪z,x⟫^2))
  have hT : Measurable T := by dsimp [T]; fun_prop
  have he (x : Vec D) : ENNReal.ofReal (Real.exp (a*‖z‖^2*⟪u,x⟫^2)) = T (R x) := by
    dsimp [T]
    have hi : ⟪z,R x⟫ = ‖z‖ * ⟪u,x⟫ := by
      conv_lhs => rw [hscale,real_inner_smul_left,R.inner_map_map]
    rw [hi]
    congr 2
    ring
  simp_rw [he]
  change (∫⁻ x, T (R x) ∂ν) = ∫⁻ x, T x ∂ν
  rw [← lintegral_map hT R.continuous.measurable,hν]

/-- On a rotationally invariant unit sphere, a squared linear projection has
a Gaussian upper bound on its positive exponential moment. -/
theorem cg_spherical_exp {D : ℕ} (hD : 0 < D) (ν : Measure (Vec D))
    [IsProbabilityMeasure ν] (hν : ∀ R : Vec D ≃ₗᵢ[ℝ] Vec D, ν.map R = ν)
    (hSphere : ∀ᵐ x ∂ν, ‖x‖ = 1) (u : Vec D) (hu : ‖u‖ = 1)
    (t : ℝ) (ht : t < (D : ℝ)/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * ⟪u,x⟫^2)) ∂ν) ≤
      ENNReal.ofReal ((1 - 2*t/(D : ℝ)) ^ (-(1/2:ℝ))) := by
  let a := t/(D : ℝ)
  let μ := gauss D
  let f (x z : Vec D) := ENNReal.ofReal (Real.exp (a*‖z‖^2*⟪u,x⟫^2))
  let g (z x : Vec D) := ENNReal.ofReal (Real.exp (a*⟪z,x⟫^2))
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have ha : a < 1/2 := (div_lt_iff₀ hD').mpr (by linarith)
  have he (x : Vec D) : ENNReal.ofReal (Real.exp (t*⟪u,x⟫^2)) ≤ ∫⁻ z, f x z ∂μ := by
    let j (z : Vec D) := (a*⟪u,x⟫^2) * ‖z‖^2
    have hm : Measurable j := by dsimp [j]; fun_prop
    have hi : Integrable j μ := (cg_gauss_norm_sq_integrable D).const_mul _
    have hj : (∫ z, j z ∂μ) = t*⟪u,x⟫^2 := by
      unfold j μ
      rw [integral_const_mul, cg_gauss_norm_sq_mean]
      dsimp [a]
      field_simp
    have H := cg_exp_jensen_lintegral hm hi
    rw [hj] at H
    exact H.trans_eq (lintegral_congr (fun z => by dsimp [j,f]; congr 2; ring))
  have hf : Measurable (Function.uncurry f) := by dsimp [f, Function.uncurry]; fun_prop
  have hg : Measurable (Function.uncurry g) := by dsimp [g, Function.uncurry]; fun_prop
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, f x z ∂μ ∂ν := lintegral_mono he
    _ = ∫⁻ z, ∫⁻ x, f x z ∂ν ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ z, ∫⁻ x, g z x ∂ν ∂μ := lintegral_congr (fun z => cg_radial_exp ν hν u hu a z)
    _ = ∫⁻ x, ∫⁻ z, g z x ∂μ ∂ν := lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ _ : Vec D, ENNReal.ofReal ((1-2*a)^ (-(1/2:ℝ))) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hSphere] with x hx
      have hh : Measurable (fun z : Vec D => ⟪x,z⟫) := by fun_prop
      have hF : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (a*z^2))) := by fun_prop
      dsimp only [g,μ]
      simp_rw [real_inner_comm x]
      rw [← lintegral_map hF hh, cg_unit_inner_gaussian x hx, cg_gaussian_exp_square ha]
    _ = _ := by
      simp only [lintegral_const, measure_univ, mul_one]
      congr 2
      dsimp [a]
      ring

end CondGeoVerif

end CGSource27

-- CGHaarAverage
section CGSource28

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option maxHeartbeats 850000

namespace CondGeoVerif

theorem cg_frame_entry_inner {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) (i j : Fin k) :
    (Vᵀ*W) i j = ⟪cgFrameColumn V i,cgFrameColumn W j⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [cgFrameColumn,Matrix.mul_apply,dotProduct,mul_comm]

theorem cg_frameColumn_sphere {D k : ℕ} (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw ν) (j : Fin k) :
    ∀ᵐ x ∂(ν.map (fun W => cgFrameColumn W j)), ‖x‖ = 1 := by
  apply ae_iff.mpr
  have hS : MeasurableSet {a : Vec D | ¬‖a‖ = 1} :=
    (measurableSet_eq_fun continuous_norm.measurable measurable_const).compl
  rw [Measure.map_apply (cg_frameColumn_measurable j) hS]
  refine measure_mono_null ?_ hν.1
  intro W hW hw
  exact hW (cg_frameColumn_norm hw j)

theorem cg_stiefel_entry_exp {D k : ℕ} (hD : 0 < D)
    (ν : Measure (Matrix (Fin D) (Fin k) ℝ)) [IsProbabilityMeasure ν]
    (hν : IsRotInvStiefelLaw ν) (i j : Fin k) (t : ℝ) (ht : t < (D : ℝ)/2) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (t*((p.1ᵀ*p.2) i j)^2)) ∂(ν.prod ν)) ≤
      ENNReal.ofReal ((1 - 2*t/(D:ℝ))^(-(1/2:ℝ))) := by
  let M := ν.map (fun W => cgFrameColumn W j)
  letI : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map (cg_frameColumn_measurable j).aemeasurable
  let B : ℝ≥0∞ := ENNReal.ofReal ((1-2*t/(D:ℝ))^(-(1/2:ℝ)))
  let f (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    ENNReal.ofReal (Real.exp (t*⟪cgFrameColumn p.1 i,cgFrameColumn p.2 j⟫^2))
  have hmI : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
      ⟪cgFrameColumn p.1 i,cgFrameColumn p.2 j⟫) :=
    continuous_inner.measurable.comp (((cg_frameColumn_measurable i).comp measurable_fst).prodMk
      ((cg_frameColumn_measurable j).comp measurable_snd))
  have hm : Measurable f :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hmI.pow_const 2)))
  have htS : ∀ᵐ V ∂ν, V ∈ stiefel D k := ae_iff.mpr hν.1
  have H (V : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) :
      (∫⁻ W, f (V,W) ∂ν) ≤ B := by
    let u := cgFrameColumn V i
    have hu : ‖u‖=1 := cg_frameColumn_norm hV i
    have hm' : Measurable (fun x : Vec D => ENNReal.ofReal (Real.exp (t*⟪u,x⟫^2))) := by fun_prop
    have H := cg_spherical_exp hD M (cg_frameColumn_invariant ν hν j)
      (cg_frameColumn_sphere ν hν j) u hu t ht
    rw [← lintegral_map hm' (cg_frameColumn_measurable j)]
    exact H
  simp_rw [cg_frame_entry_inner]
  change ∫⁻ p, f p ∂(ν.prod ν) ≤ B
  rw [lintegral_prod _ hm.aemeasurable]
  have hbound : ∀ᵐ V ∂ν, (∫⁻ W, f (V,W) ∂ν) ≤ (fun _ => B) V :=
    htS.mono (fun V hV => H V hV)
  exact (lintegral_mono_ae hbound).trans_eq (by simp)

theorem cg_finite_exp_sum_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {N : ℝ} (hN : 0 < N) (hc : (Fintype.card I : ℝ) = N) {B : ℝ≥0∞}
    (hE : ∀ i, (∫⁻ x, ENNReal.ofReal (Real.exp (N * X i x)) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, X i x)) ∂μ) ≤ B := by
  let c := 1/N
  have hcp : 0 ≤ c := by dsimp [c]; positivity
  have hcN : c*N=1 := by dsimp[c]; field_simp
  have hweight : (∑ _ : I, c) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,mul_comm,hcN]
  have hpoint (x : Ω) : Real.exp (∑ i, X i x) ≤ ∑ i, c * Real.exp (N*X i x) := by
    have H := convexOn_exp.map_sum_le (t := (Finset.univ : Finset I))
      (w := fun _ => c) (p := fun i => N * X i x) (fun _ _ => hcp) hweight (fun _ _ => mem_univ _)
    simp only [smul_eq_mul] at H
    simpa only [← mul_assoc,hcN,one_mul] using H
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (∑ i, c * Real.exp (N*X i x)) ∂μ :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hpoint x))
    _ = ∑ i, ENNReal.ofReal c * (∫⁻ x, ENNReal.ofReal (Real.exp (N * X i x)) ∂μ) := by
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hcp (Real.exp_pos _).le),
        ENNReal.ofReal_mul hcp]
      have hm (i : I) : Measurable (fun x => ENNReal.ofReal (Real.exp (N * X i x))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hX i)))
      have hm' (i : I) : Measurable (fun x => ENNReal.ofReal c * ENNReal.ofReal (Real.exp (N * X i x))) :=
        measurable_const.mul (hm i)
      rw [lintegral_finsetSum (Finset.univ : Finset I) (fun i _ => hm' i)]
      exact Finset.sum_congr rfl (fun i _ => lintegral_const_mul _ (hm i))
    _ ≤ ∑ _ : I, ENNReal.ofReal c * B :=
      Finset.sum_le_sum (fun i _ => by gcongr; exact hE i)
    _ = B := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),hc,mul_comm N c,hcN,ENNReal.ofReal_one,one_mul]

end CondGeoVerif

end CGSource28

-- CGExactHaar
section CGSource29

open MeasureTheory
open scoped ENNReal Matrix RealInnerProductSpace

namespace CondGeoVerif

/-- **Lemma B.4 (Haar-frame overlap moments)** (Chen, *The Conditional Geometry of Statistical
Verification*, manuscript, October 2026, sha256 07a66d18…, §B.4, p.26 = PDF p.29). Let `V, W` be
independent uniform elements of the Stiefel manifold of orthonormal `k`-frames in `ℝᴰ`. For
`0 ≤ t < D/(2k²)`, `E exp{t‖VᵀW‖_F²} ≤ (1 − 2tk²/D)^{−1/2}`. The proof is valid for `k = 1`.

**Formalization Note** The uniform law is any rotation-invariant probability measure carried by
the Stiefel set (`IsRotInvStiefelLaw`), which is the Haar law; independence is the product
`ν ⊗ ν`. The expectation is a lower Lebesgue integral of the nonnegative integrand, so no
integrability is presupposed. -/
theorem lemma_B_4 {D k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D)
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t < D / (2 * k ^ 2)) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (t * frob (p.1ᵀ * p.2) ^ 2))
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
      ≤ ENNReal.ofReal ((1 - 2 * t * k ^ 2 / D) ^ (-(1 / 2 : ℝ))) := by
  let Q : Measure (Matrix (Fin D) (Fin k) ℝ) := ν
  let L : Measure (Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) := Q.prod Q
  let N := (k:ℝ)^2
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by omega
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have ht' : t*N < D/2 := by
    have H := (lt_div_iff₀ (show 0 < 2*(k:ℝ)^2 by positivity)).mp ht
    dsimp [N]
    linarith
  let B : ℝ≥0∞ := ENNReal.ofReal ((1 - 2*t*N/(D:ℝ))^(-(1/2:ℝ)))
  let x (i : Fin k × Fin k) (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    t * ((p.1ᵀ*p.2) i.1 i.2)^2
  have hxm (i : Fin k × Fin k) : Measurable (x i) := by
    dsimp [x]
    simp_rw [cg_frame_entry_inner]
    have hm (j : Fin k) : Measurable (fun V : Matrix (Fin D) (Fin k) ℝ => cgFrameColumn V j) :=
      cg_frameColumn_measurable j
    have h : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
        cgFrameColumn p.1 i.1) := (hm i.1).comp measurable_fst
    have h' : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
        cgFrameColumn p.2 i.2) := (hm i.2).comp measurable_snd
    exact measurable_const.mul ((continuous_inner.measurable.comp (h.prodMk h')).pow_const _)
  have hpt (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :
      t * frob (p.1ᵀ*p.2)^2 = ∑ i : Fin k × Fin k, x i p := by
    unfold frob
    rw [Real.sq_sqrt (by positivity)]
    simp [x, ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
  have hE (i : Fin k × Fin k) :
      (∫⁻ p, ENNReal.ofReal (Real.exp (N * x i p)) ∂L) ≤ B := by
    have H := cg_stiefel_entry_exp hD Q hν i.1 i.2 (t*N) ht'
    unfold L
    change (∫⁻ p, ENNReal.ofReal (Real.exp (N * (t*((p.1ᵀ*p.2) i.1 i.2)^2))) ∂(Q.prod Q)) ≤ B
    simpa [B, mul_assoc, mul_comm N t, mul_left_comm] using H
  have hc : (Fintype.card (Fin k × Fin k) : ℝ) = N := by simp [N,pow_two]
  have h := cg_finite_exp_sum_bound L x hxm hN hc hE
  change (∫⁻ p, ENNReal.ofReal (Real.exp (t * frob (p.1ᵀ*p.2)^2)) ∂L) ≤ _
  simp_rw [hpt]
  simpa [B,N,mul_assoc] using h

end CondGeoVerif


end CGSource29

-- CGChaosLink
section CGSource30

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

/-- Only the linear and quadratic gap degrees are needed by the likelihood kernel. -/
def cgLowChaosEstimate : Prop :=
  ∀ {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ), IsContraction R →
    ∀ j : Fin 2, ∀ b : Vec k → ℝ, MemLp b 2 (gauss k) →
      (∀ q : MvPolynomial (Fin k) ℝ, q.totalDegree < (j : ℕ)+1 →
        ∫ z, b z * MvPolynomial.eval (fun i => z i) q ∂(gauss k) = 0) →
      |∫ p, b p.1 * b p.2 ∂(corrPair R)| ≤
        opNorm R ^ ((j : ℕ)+1) * (∫ z, b z^2 ∂(gauss k))

theorem cg_opNorm_nonneg {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ opNorm R := by
  let L : Vec k →L[ℝ] Vec k := R.toEuclideanLin.toContinuousLinearMap
  have H (x : Vec k) : L x = matVec R x := Matrix.toEuclideanLin_apply R x
  let I := {v : Vec k // ‖v‖ ≤ 1}
  have hb : BddAbove (Set.range fun v : I => ‖matVec R v.val‖) := by
    refine ⟨‖L‖, ?_⟩
    rintro _ ⟨v,rfl⟩
    change ‖matVec R v.val‖ ≤ ‖L‖
    rw [← H]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) v.2)
  let v : I := ⟨0, by simp⟩
  exact (norm_nonneg (matVec R v.val)).trans (le_ciSup hb v)

theorem cg_hidden_section_integrable {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (j : Fin 2) {e : Vec k → Vec k → ℝ} (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2))
    (heE : ∀ u, e u ∈ errorAllocs j η k) (V W : Matrix (Fin D) (Fin k) ℝ) :
    Integrable (fun u => ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D)) (gauss k) := by
  let G (p : Vec k × Vec D) :=
    normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)
  have hG : Measurable G :=
    ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
      ((cg_matVec_continuous Vᵀ).measurable.comp measurable_snd))).mul
      ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
        ((cg_matVec_continuous Wᵀ).measurable.comp measurable_snd)))
  let C := 1 / Real.sqrt (η*(1-η))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGi : Integrable G ((gauss k).prod (gauss D)) := by
    apply Integrable.of_bound hG.aestronglyMeasurable (C*C)
    filter_upwards [] with p
    change |normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)| ≤ _
    rw [abs_mul]
    exact mul_le_mul (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _)
      (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _) (abs_nonneg _) hC
  exact hGi.integral_prod_left

theorem cg_hidden_section_corr {k D : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    (j : Fin 2) (u : Vec k) (he : e u ∈ errorAllocs j η k)
    (V W : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) :
    (∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z) ∂(gauss D)) =
      ∫ p, normAlloc η e u p.1 * normAlloc η e u p.2 ∂(corrPair (Vᵀ * W)) := by
  have hvm : Measurable (fun z => (matVec Vᵀ z,matVec Wᵀ z)) :=
    (cg_matVec_continuous Vᵀ).measurable.prodMk (cg_matVec_continuous Wᵀ).measurable
  have hB : Measurable (normAlloc η e u) := (he.1.sub_const _).div_const _
  have hM : Measurable (fun p : Vec k × Vec k => normAlloc η e u p.1 * normAlloc η e u p.2) :=
    (hB.comp measurable_fst).mul (hB.comp measurable_snd)
  rw [← integral_map hvm.aemeasurable hM.aestronglyMeasurable, cg_frame_pair_map V W hV hW]

theorem cg_kernel_contraction_of_lowChaos (hChaos : cgLowChaosEstimate)
    {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (V W : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) :
    |∫ u, ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D) ∂(gauss k)| ≤ opNorm (Vᵀ*W)^((j : ℕ)+1) := by
  let R := Vᵀ * W
  let B := opNorm R ^ ((j : ℕ)+1)
  have hR : IsContraction R := cg_frame_cross_contraction V W hV hW
  have hB : 0 ≤ B := pow_nonneg (cg_opNorm_nonneg R) _
  let M (u : Vec k) := ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z) ∂(gauss D)
  have hMi : Integrable M (gauss k) := cg_hidden_section_integrable hη0 hη1 j he heE V W
  have hpt (u : Vec k) : |M u| ≤ B := by
    unfold M
    rw [cg_hidden_section_corr j u (heE u) V W hV hW]
    have H := hChaos R hR j _ (cg_normalized_memLp_two hη0 hη1 j (heE u))
      (cg_normalized_low_orthogonality hη0 hη1 j (heE u))
    exact H.trans ((mul_le_mul_of_nonneg_left (cg_normalized_alloc_second_le_one hη0 hη1 j (heE u))
      hB).trans_eq (mul_one B))
  change |∫ u, M u ∂(gauss k)| ≤ B
  have hh : ∀ᵐ u ∂(gauss k), ‖M u‖ ≤ B := Filter.Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs]; exact hpt u)
  have H := norm_integral_le_of_norm_le_const hh
  simpa [Real.norm_eq_abs] using H

end CondGeoVerif

end CGSource30

-- CGOverlapBounds
section CGSource31

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_opNorm_le_frob {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) :
    opNorm R ≤ frob R := by
  unfold opNorm
  letI : Nonempty {v : Vec n // ‖v‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  apply ciSup_le
  intro ⟨v,hv⟩
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hvs : (∑ j, v j^2) ≤ 1 := by
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hv2
  have hsum : ∑ i, (matVec R v i)^2 ≤ ∑ i, ∑ j, R i j^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    change (∑ j, R i j * v j)^2 ≤ _
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_of_le_one_right (by positivity) hvs)
  have hm : ‖matVec R v‖^2 ≤ ∑ i, ∑ j, R i j^2 := by
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hsum
  exact Real.le_sqrt_of_sq_le hm

theorem cg_exp_small (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  apply (le_div_iff₀ (by linarith)).mpr
  have h := mul_le_mul_of_nonneg_left ((show 1-x ≤ Real.exp (-x) by linarith [Real.add_one_le_exp (-x)])) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  exact h

theorem cg_haar_rpow_small (a : ℝ) (ha : a ≤ 1/50) :
    (1-a) ^ (-(1/2 : ℝ)) ≤ 50/49 := by
  have h : 0 < 1-a := by linarith
  rw [Real.rpow_neg h.le, ← Real.sqrt_eq_rpow]
  have hs : (49/50 : ℝ) ≤ Real.sqrt (1-a) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  rw [inv_eq_one_div]
  calc
    _ ≤ 1 / (49/50 : ℝ) := one_div_le_one_div_of_le (by norm_num) hs
    _ = _ := by norm_num

theorem cg_power_le_exp (K r : ℝ) (n : ℕ) (hK : 0 ≤ K) (hr : K ≤ 1+r) :
    K^n ≤ Real.exp (n*r) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hK (hr.trans (by linarith [Real.add_one_le_exp r])) n

theorem cg_linear_power_le_exp (K r : ℝ) (n : ℕ) (hK : 0 ≤ K) (hr : K ≤ 1+r) :
    K^n ≤ Real.exp (1/100 : ℝ) * Real.exp ((25*(n:ℝ)^2) * r^2) := by
  rw [← Real.exp_add]
  exact (cg_power_le_exp K r n hK hr).trans (Real.exp_le_exp.mpr (by
    nlinarith [sq_nonneg (5*(n:ℝ)*r-1/10)]))

set_option maxHeartbeats 850000 in
theorem cg_haar_overlap_power_bound {D k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D)
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
    (K : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ → ℝ)
    (j : Fin 2) (n : ℕ) (hn0 : j = 0 → (n : ℝ) ≤ Real.sqrt D / (100*k))
    (hn1 : j = 1 → (n : ℝ) ≤ D / (100*k^2))
    (hK : ∀ᵐ p ∂((ν : Measure _).prod (ν : Measure _)),
      0 ≤ K p ∧ |K p - 1| ≤ opNorm (p.1ᵀ * p.2)^((j:ℕ)+1))
    (hm : AEMeasurable K ((ν : Measure _).prod (ν : Measure _))) :
    (∫ p, (K p)^n ∂((ν : Measure _).prod (ν : Measure _))) < 10/9 := by
  let L : Measure (Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    (ν : Measure _).prod (ν : Measure _)
  let r (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) := frob (p.1ᵀ*p.2)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hD' : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hub (t : ℝ) (ht0 : 0 ≤ t) (ht : 2*t*(k:ℝ)^2/(D:ℝ) ≤ 1/50) :
      (∫⁻ p, ENNReal.ofReal (Real.exp (t*(r p)^2)) ∂L) ≤ ENNReal.ofReal (50/49) := by
    have H := (div_le_iff₀ hD').mp ht
    have ht' : t < (D:ℝ)/(2*(k:ℝ)^2) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    exact (lemma_B_4 hk hkD ν hν t ht0 ht').trans
      (ENNReal.ofReal_le_ofReal (cg_haar_rpow_small _ ht))
  have hkReal : ∀ᵐ p ∂L, 0 ≤ K p ∧ K p ≤ 1+(r p)^((j:ℕ)+1) := by
    filter_upwards [hK] with p hp
    have ho := pow_le_pow_left₀ (cg_opNorm_nonneg _) (cg_opNorm_le_frob (p.1ᵀ*p.2)) ((j:ℕ)+1)
    exact ⟨hp.1,by linarith [(le_abs_self (K p-1)).trans (hp.2.trans ho)]⟩
  have Hreal : (∫ p, K p ^ n ∂L) = (∫⁻ p, ENNReal.ofReal (K p ^ n) ∂L).toReal := by
    have hF : AEMeasurable (fun p => ENNReal.ofReal (K p ^ n)) L :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hm.pow_const n)
    exact (integral_congr_ae (hkReal.mono fun p hp =>
      (ENNReal.toReal_ofReal (pow_nonneg hp.1 n)).symm)).trans
        (integral_toReal hF (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)))
  change (∫ p, K p ^ n ∂L) < _
  rw [Hreal]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with hj | hj
  · have H := (le_div_iff₀ (by positivity : 0 < 100*(k:ℝ))).mp (hn0 hj)
    have H' := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)*(100*k) by positivity) H 2
    rw [Real.sq_sqrt hD'.le] at H'
    let t : ℝ := 25*(n:ℝ)^2
    have HT : 2*t*(k:ℝ)^2/(D:ℝ) ≤ 1/50 := (div_le_iff₀ hD').mpr (by dsimp [t]; nlinarith)
    have hb := hub t (by dsimp [t]; positivity) HT
    have hb' : (∫⁻ p, ENNReal.ofReal (Real.exp (1/100 : ℝ) * Real.exp (t*(r p)^2)) ∂L)
        ≤ ENNReal.ofReal ((100/99)*(50/49)) := by
      simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 100/99)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by
        convert cg_exp_small (1/100) (by norm_num) using 1 <;> norm_num)) hb
    have hf := (lintegral_mono_ae (μ := L) (hkReal.mono (fun p hp =>
      ENNReal.ofReal_le_ofReal (cg_linear_power_le_exp (K p) (r p) n hp.1
        (by simpa [hj] using hp.2))))).trans hb'
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    exact htr.trans_lt (by norm_num)
  · have H := (le_div_iff₀ (by positivity : 0 < 100*(k:ℝ)^2)).mp (hn1 hj)
    have HT : 2*(n:ℝ)*(k:ℝ)^2/(D:ℝ) ≤ 1/50 := (div_le_iff₀ hD').mpr (by nlinarith)
    have hb := hub n (by positivity) HT
    have hf := (lintegral_mono_ae (μ := L) (hkReal.mono (fun p hp =>
      ENNReal.ofReal_le_ofReal (cg_power_le_exp (K p) ((r p)^2) n hp.1
        (by simpa [hj] using hp.2))))).trans hb
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    exact htr.trans_lt (by norm_num)

end CondGeoVerif

end CGSource31

-- CGExactKernelReduction
section CGSource32

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix ENNReal

namespace CondGeoVerif

/-- **The likelihood kernel bound (B.4), with the identities (B.3)** (Chen, *The Conditional
Geometry of Statistical Verification*, manuscript, October 2026, sha256 07a66d18…, §B.3, p.26 =
PDF p.29). Let `e` be a jointly measurable allocation with `e(u, ·) ∈ E_j` for every `u`, `Q` the
random-noise anchor and `P_V`, `P_W` the alternatives of two residual frames `V, W ∈ ℝ^{D×k}`.
With `r₀ = af(U)`, `a = 1 − 2η`, `r_V = f(U)(1 − 2e(U, VᵀZ))` and `∆_V = r_V − r₀`, the
one-observation likelihood cross-moment satisfies
`K(V, W) := E_Q[(dP_V/dQ)(dP_W/dQ)] = 1 + E∆_V(X)∆_W(X)/(1 − a²)
= 1 + E_U E_Z[b_U(VᵀZ)b_U(WᵀZ)]`, `b_u(g) = (e(u, g) − η)/√(η(1 − η))` (B.3), and with `s = j + 1`
and `R = VᵀW`, `|K(V, W) − 1| ≤ ‖VᵀW‖_op^{j+1}` (B.4). Also `K(V, W) ≥ 0`.

**Formalization Note** Labels are `Bool`; the paper's `±1` regressions are transcribed with
`sgn`. `E∆_V∆_W` is an expectation over `X ∼ N(0, I_d)`, `d = k + D`. The laws are given through
their characterizing property `IsLabelLaw`; densities are Radon–Nikodym derivatives. -/
theorem cg_eq_B_4_of_lowChaos (hChaos : cgLowChaosEstimate) {k D : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (V W : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (PV PW : ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : IsLabelLaw (PV : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (hPW : IsLabelLaw (PW : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e W)) :
    let a : ℝ := 1 - 2 * η
    let Δ : Matrix (Fin D) (Fin k) ℝ → Vec (k + D) → ℝ := fun V' x =>
      sgn (f (splitU x)) * (1 - 2 * hiddenErr e V' x) - a * sgn (f (splitU x))
    let K : ℝ := likKernel (Q : Measure (Vec (k + D) × Bool)) (PV : Measure (Vec (k + D) × Bool))
      (PW : Measure (Vec (k + D) × Bool))
    K = 1 + (∫ x, Δ V x * Δ W x ∂(gauss (k + D))) / (1 - a ^ 2) ∧
    K = 1 + ∫ u, ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D) ∂(gauss k) ∧
    |K - 1| ≤ opNorm (Vᵀ * W) ^ ((j : ℕ) + 1) ∧
    0 ≤ K := by
  intro a Δ K
  obtain ⟨h1,h2,h0⟩ := cg_hidden_kernel_equalities hη0 (by linarith) f hf j e he heE Q PV PW hQ V W hPV hPW
  refine ⟨h1,h2,?_,h0⟩
  have H := cg_kernel_contraction_of_lowChaos hChaos hη0 (by linarith) j e he heE V W hV hW
  dsimp only [K]
  rw [h2]
  simpa only [add_sub_cancel_left] using H

end CondGeoVerif


end CGSource32

-- CGExactIndistinguishability
section CGSource33

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix ENNReal

namespace CondGeoVerif

set_option maxHeartbeats 1200000 in
theorem cg_eq_B_5_of_lowChaos (hChaos : cgLowChaosEstimate)
    {k D : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (PV : Matrix (Fin D) (Fin k) ℝ → ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : ∀ V ∈ stiefel D k,
      IsLabelLaw (PV V : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) (n : ℕ)
    (hn0 : j = 0 → (n : ℝ) ≤ Real.sqrt D / (100 * k))
    (hn1 : j = 1 → (n : ℝ) ≤ D / (100 * k ^ 2)) :
    let Pn := frameMixture (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
      (fun V => (PV V : Measure (Vec (k + D) × Bool))) n
    let Qn := Measure.pi (fun _ : Fin n => (Q : Measure (Vec (k + D) × Bool)))
    1 + chiSq Pn Qn = ∫ p, likKernel (Q : Measure (Vec (k + D) × Bool))
        (PV p.1 : Measure (Vec (k + D) × Bool)) (PV p.2 : Measure (Vec (k + D) × Bool)) ^ n
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) ∧
    MarkovChainCLT.tvDist Pn Qn ≤ (1 / 2) * Real.sqrt (chiSq Pn Qn) ∧
    (1 / 2) * Real.sqrt (chiSq Pn Qn) < 1 / 6 := by
  intro Pn Qn
  obtain ⟨heq,htv,hm⟩ := cg_eq_B_5_first_two hη0 hη1 f hf j e he heE Q hQ PV hPV ν hν n
  let L : Measure (Matrix (Fin D) (Fin k) ℝ) := ν
  let K (a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    likKernel (Q : Measure (Vec (k+D) × Bool)) (PV a.1 : Measure (Vec (k+D) × Bool)) (PV a.2 : Measure (Vec (k+D) × Bool))
  letI : IsProbabilityMeasure L := ν.prop
  have hs : ∀ᵐ u ∂L, u ∈ stiefel D k := ae_iff.mpr hν.1
  have hleft : ∀ᵐ a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ ∂(L.prod L),
      a.1 ∈ stiefel D k := Measure.quasiMeasurePreserving_fst.ae hs
  have hright : ∀ᵐ a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ ∂(L.prod L),
      a.2 ∈ stiefel D k := Measure.quasiMeasurePreserving_snd.ae hs
  have hK : ∀ᵐ a ∂(L.prod L), 0 ≤ K a ∧ |K a - 1| ≤ opNorm (a.1ᵀ*a.2)^((j:ℕ)+1) := by
    filter_upwards [hleft,hright] with a ha hb
    have H := cg_eq_B_4_of_lowChaos hChaos hk hη0 hη1 f hf j e he heE Q hQ
      a.1 a.2 ha hb (PV a.1) (PV a.2) (hPV _ ha) (hPV _ hb)
    exact ⟨H.2.2.2,H.2.2.1⟩
  have hbound := cg_haar_overlap_power_bound hk hkD ν hν K j n hn0 hn1 hK hm
  change 1 + chiSq Pn Qn = (∫ a, K a^n ∂(L.prod L)) at heq
  have hc : chiSq Pn Qn < 1/9 := by linarith
  refine ⟨heq,htv,?_⟩
  have hh : Real.sqrt (chiSq Pn Qn) < 1/3 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/3)).mpr (by norm_num; linarith)
  linarith

end CondGeoVerif
end CGSource33

-- CGProtocolTV
section CGSource34

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_tv_event_le {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set X} (hA : MeasurableSet A) :
    |(P A).toReal-(Q A).toReal| ≤ MarkovChainCLT.tvDist P Q := by
  unfold MarkovChainCLT.tvDist
  apply le_csSup
  · use 1
    rintro r ⟨S,hS,rfl⟩
    have hP := ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top (prob_le_one (μ := P) (s := S))
    have hQ := ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top (prob_le_one (μ := Q) (s := S))
    simp only [ENNReal.toReal_one] at hP hQ
    exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := P S)],by linarith [ENNReal.toReal_nonneg (a := Q S)]⟩
  · exact ⟨A,hA,rfl⟩

set_option maxHeartbeats 850000 in
theorem cg_tv_event_prod_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) (C : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure C]
    {A : Set (X × Y)} (hA : MeasurableSet A) :
    |((P.prod C) A).toReal-((Q.prod C) A).toReal| ≤ MarkovChainCLT.tvDist P Q := by
  let S (y : Y) := (fun x : X => (x,y)) ⁻¹' A
  have hs (y : Y) : MeasurableSet (S y) := hA.preimage (measurable_id.prodMk measurable_const)
  have HI (M : Measure X) [IsProbabilityMeasure M] :
      ((M.prod C) A).toReal = ∫ y, (M (S y)).toReal ∂C := by
    have hMe : Measurable (fun y => M (S y)) := measurable_measure_prodMk_right hA
    have hN (y : Y) : M (S y) < ⊤ := measure_lt_top _ _
    rw [integral_toReal hMe.aemeasurable (Filter.Eventually.of_forall hN)]
    congr 1
    rw [Measure.prod_apply_symm hA]
  have hi (M : Measure X) [IsProbabilityMeasure M] :
      Integrable (fun y => (M (S y)).toReal) C := by
    have hMe : Measurable (fun y => M (S y)) := measurable_measure_prodMk_right hA
    apply Integrable.of_bound (ENNReal.measurable_toReal.comp hMe).aestronglyMeasurable 1
    filter_upwards [] with y
    change ‖(M (S y)).toReal‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top (prob_le_one (μ := M) (s := S y))
  rw [HI P,HI Q,← integral_sub (hi P) (hi Q)]
  change |∫ y, (P (S y)).toReal-(Q (S y)).toReal ∂C| ≤ _
  rw [← Real.norm_eq_abs]
  have H := norm_integral_le_of_norm_le_const (μ := C) (Filter.Eventually.of_forall (fun y => by
    change ‖(P (S y)).toReal-(Q (S y)).toReal‖ ≤ _
    rw [Real.norm_eq_abs]
    exact cg_tv_event_le P Q (hs y)))
  rw [show C.real univ = 1 by simp [Measure.real], mul_one] at H
  exact H

end CondGeoVerif
end CGSource34

-- CGProtocolMeasurable
section CGSource35

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

abbrev cgProtocolRuns {d : ℕ} (V : IVerifier d) := (Fin V.m → Vec d × Bool) × V.Ω

set_option maxHeartbeats 850000 in
theorem cg_protocol_answers_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2))
    (n : ℕ) (hn : n ≤ V.R) :
    Measurable (fun p : U × cgProtocolRuns V =>
      answersUpTo V (hon p.1) p.2.1 p.2.2 n hn) := by
  induction n with
  | zero =>
    exact measurable_pi_iff.mpr (fun i => Fin.elim0 i)
  | succ n ih =>
    let T := U × cgProtocolRuns V
    let prev (p : T) := answersUpTo V (hon p.1) p.2.1 p.2.2 n (Nat.le_of_succ_le hn)
    have hprev : Measurable prev := ih _
    let i : Fin V.R := ⟨n,hn⟩
    let qry (p : T) (j : Fin (n+1)) :=
      V.query ⟨j,lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hn⟩ p.2.1 p.2.2
        (fun l => prev p ⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩)
    have hq : Measurable qry := by
      apply measurable_pi_iff.mpr
      intro j
      let J : Fin V.R := ⟨j,lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hn⟩
      have hh : Measurable (fun p : T => fun l : Fin (J:ℕ) =>
          prev p ⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩) := by
        apply measurable_pi_iff.mpr
        intro l
        exact (measurable_pi_apply (⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩ : Fin n) :
          Measurable (fun v : Fin n → V.As => v ⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩)).comp hprev
      exact (V.query_meas J).comp (measurable_snd.prodMk hh)
    let z (p : T) := hon p.1 i (qry p)
    have hz : Measurable z := (hHon i).comp (measurable_fst.prodMk hq)
    apply measurable_pi_iff.mpr
    intro l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · change Measurable (fun p : T => Fin.snoc (α := fun _ => V.As) (prev p) (z p) (Fin.last n))
      simpa only [Fin.snoc_last] using hz
    · change Measurable (fun p : T => Fin.snoc (α := fun _ => V.As) (prev p) (z p) (Fin.castSucc j))
      have H : Measurable (fun p : T => prev p j) := (measurable_pi_apply j).comp hprev
      simpa only [Fin.snoc_castSucc]

noncomputable def cg_protocol_pred {d : ℕ} (V : IVerifier d) {U : Type}
    (hon : U → Strategy V) (run : U × cgProtocolRuns V) : Vec d → Bool :=
  V.pred run.2.1 run.2.2 (answersUpTo V (hon run.1) run.2.1 run.2.2 V.R le_rfl)

noncomputable def cg_protocol_accept {d : ℕ} (V : IVerifier d) {U : Type}
    (hon : U → Strategy V) (run : U × cgProtocolRuns V) : Bool :=
  V.accept run.2.1 run.2.2 (answersUpTo V (hon run.1) run.2.1 run.2.2 V.R le_rfl)

theorem cg_protocol_accept_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2)) :
    Measurable (cg_protocol_accept V hon) :=
  V.accept_meas.comp (measurable_snd.prodMk (cg_protocol_answers_measurable V hon hHon V.R le_rfl))

theorem cg_protocol_pred_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2)) :
    Measurable (fun p : (U × cgProtocolRuns V) × Vec d => cg_protocol_pred V hon p.1 p.2) :=
  V.pred_meas.comp (((measurable_snd.prodMk
    (cg_protocol_answers_measurable V hon hHon V.R le_rfl)).comp measurable_fst).prodMk measurable_snd)

theorem cg_predictor_risk_measurable {d : ℕ} {U : Type} [MeasurableSpace U]
    (P : Measure (Vec d × Bool)) [SFinite P] (h : U → Vec d → Bool)
    (hh : Measurable (fun p : U × Vec d => h p.1 p.2)) :
    Measurable (fun u => risk P (h u)) := by
  let S : Set (U × (Vec d × Bool)) := {p | h p.1 p.2.1 ≠ p.2.2}
  have hS : MeasurableSet S := (measurableSet_eq_fun
    (hh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)).compl
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hS)

theorem cg_outcome_eq_of_accept {d : ℕ} (V : IVerifier d) {U : Type} (hon : U → Strategy V)
    (run : U × cgProtocolRuns V) (h : cg_protocol_accept V hon run = true) :
    outcome V (hon run.1) run.2.1 run.2.2 = some (cg_protocol_pred V hon run) := by
  unfold cg_protocol_accept at h
  simp [outcome,h,cg_protocol_pred]

theorem cg_accept_pred_of_outcome {d : ℕ} (V : IVerifier d) {U : Type} (hon : U → Strategy V)
    (run : U × cgProtocolRuns V) (p : Vec d → Bool)
    (h : outcome V (hon run.1) run.2.1 run.2.2 = some p) :
    cg_protocol_accept V hon run = true ∧ cg_protocol_pred V hon run = p := by
  unfold outcome at h
  split at h
  · exact ⟨by assumption,Option.some.inj h⟩
  · simp at h

end CondGeoVerif
end CGSource35

-- CGProtocolHoldout
section CGSource36

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CondGeoVerif

theorem cg_protocol_split_samples {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (m n : ℕ) :
    MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => X)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => X) finSumFinEquiv.symm))
      (Measure.pi (fun _ : Fin (m+n) => P))
      ((Measure.pi (fun _ : Fin m => P)).prod (Measure.pi (fun _ : Fin n => P))) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => P)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => P) finSumFinEquiv.symm)

noncomputable def cg_holdoutMean {X : Type*} {n : ℕ} (f : X → ℝ) (s : Fin n → X) : ℝ :=
  (∑ i, f (s i)) / n

set_option maxHeartbeats 850000 in
theorem cg_protocol_holdout_upper {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f)
    (h01 : ∀ x, f x ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    (Measure.pi (fun _ : Fin n => P)).real {s | e ≤ cg_holdoutMean f s - ∫ x, f x ∂P} ≤
      Real.exp (-2*(n:ℝ)*e^2) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let a := ∫ x, f x ∂P
  let Z (i : Fin n) (s : Fin n → X) := f (s i)-a
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hi : iIndepFun Z Q :=
    iIndepFun_pi (fun i => (hf.sub_const a).aemeasurable)
  have hsub (i : Fin n) : HasSubgaussianMGF (Z i) (1/4) Q := by
    have H := hasSubgaussianMGF_of_mem_Icc
      ((hf.comp (measurable_pi_apply i)).aemeasurable : AEMeasurable (fun s : Fin n → X => f (s i)) Q)
      (Filter.Eventually.of_forall (fun s => h01 (s i)))
    have hm : MeasurePreserving (fun s : Fin n → X => s i) Q P :=
      measurePreserving_eval (μ := fun _ : Fin n => P) i
    have Hm := integral_map hm.measurable.aemeasurable
      (μ := Q) (f := f) (hf.aestronglyMeasurable)
    rw [hm.map_eq] at Hm
    have hmean : (∫ s : Fin n → X, f (s i) ∂Q) = a := Hm.symm
    simp only [Function.comp_apply] at H
    rw [hmean] at H
    norm_num at H
    exact H
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi (s := Finset.univ)
    (fun i _ => hsub i) (show 0 ≤ (n:ℝ)*e by positivity)
  have hs : {s : Fin n → X | e ≤ cg_holdoutMean f s - a} =
      {s | (n:ℝ)*e ≤ ∑ i, Z i s} := by
    ext s
    simp only [mem_setOf_eq,cg_holdoutMean,Z,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    constructor
    · intro hx
      have hh := (le_div_iff₀ hnR).mp (by linarith : e+a ≤ (∑ i, f (s i))/n)
      nlinarith
    · intro hx
      have hh : (e+a)*(n:ℝ) ≤ ∑ i, f (s i) := by nlinarith
      have hh' := (le_div_iff₀ hnR).mpr hh
      linarith
  change Q.real {s | e ≤ cg_holdoutMean f s - a} ≤ _
  rw [hs]
  refine H.trans_eq ?_
  congr 1
  simp only [NNReal.coe_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  push_cast
  field_simp [hnR.ne']
  <;> ring

theorem cg_protocol_holdout_lower {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f)
    (h01 : ∀ x, f x ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    (Measure.pi (fun _ : Fin n => P)).real {s | e ≤ (∫ x, f x ∂P) - cg_holdoutMean f s} ≤
      Real.exp (-2*(n:ℝ)*e^2) := by
  let g (x : X) := 1-f x
  have hg : Measurable g := measurable_const.sub hf
  have hgr (x : X) : g x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := h01 x
    exact ⟨sub_nonneg.mpr hu,sub_le_self 1 hl⟩
  have hi : (∫ x, g x ∂P) = 1 - ∫ x, f x ∂P := by
    unfold g
    rw [integral_sub (integrable_const _) (Integrable.of_mem_Icc 0 1 hf.aemeasurable
      (Filter.Eventually.of_forall h01))]
    simp
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm (s : Fin n → X) : cg_holdoutMean g s = 1-cg_holdoutMean f s := by
    unfold cg_holdoutMean g
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hnR]
    <;> ring
  have H := cg_protocol_holdout_upper P g hg hgr hn he
  simpa only [hm,hi,sub_sub_sub_cancel_left] using H

noncomputable def cg_protocol_loss {d : ℕ} (h : Vec d → Bool) (x : Vec d × Bool) : ℝ :=
  if h x.1 ≠ x.2 then 1 else 0

theorem cg_protocol_loss_measurable {d : ℕ} {h : Vec d → Bool} (hh : Measurable h) :
    Measurable (cg_protocol_loss h) := by
  unfold cg_protocol_loss
  exact Measurable.ite (measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd).compl
    measurable_const measurable_const

theorem cg_protocol_loss_bounded {d : ℕ} (h : Vec d → Bool) (x : Vec d × Bool) :
    cg_protocol_loss h x ∈ Icc (0:ℝ) 1 := by
  unfold cg_protocol_loss
  split <;> norm_num

theorem cg_protocol_loss_risk {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) (hm : Measurable h) :
    (∫ x, cg_protocol_loss h x ∂P) = risk P h := by
  let A : Set (Vec d × Bool) := {x | h x.1 ≠ x.2}
  have hA : MeasurableSet A := (measurableSet_eq_fun (hm.comp measurable_fst) measurable_snd).compl
  have H : cg_protocol_loss h = A.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases H : h x.1 ≠ x.2 <;> simp [H,cg_protocol_loss,A,Set.indicator]
  rw [H,integral_indicator hA, setIntegral_const]
  simp [risk,A,Measure.real]

theorem cg_holdout_size_arithmetic (g : ℝ) (hg : 0 < g) :
    let ell : ℕ := ⌈128*Real.log 24 / g^2⌉₊
    0 < ell ∧ Real.exp (-2*(ell:ℝ)*(g/4)^2) ≤ 1/24 := by
  intro ell
  have hg2 : 0 < g^2 := sq_pos_of_pos hg
  have hlog : 0 < Real.log 24 := Real.log_pos (by norm_num)
  have hl : 128*Real.log 24/g^2 ≤ (ell:ℝ) := Nat.le_ceil _
  have hx : 128*Real.log 24 ≤ (ell:ℝ)*g^2 := (div_le_iff₀ hg2).mp hl
  have he : (0:ℝ) < ell := lt_of_lt_of_le (by positivity) hl
  refine ⟨by exact_mod_cast he,?_⟩
  have H := Real.exp_le_exp.mpr (show -2*(ell:ℝ)*(g/4)^2 ≤ -Real.log 24 by nlinarith)
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<24)] at H
  simpa only [one_div] using H

end CondGeoVerif

end CGSource36

-- CGSampleMeanCovariance
section CGSource37

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace CondGeoVerif

theorem cg_protocol_sample_mean_L2 {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (n : ℕ) {f : X → ℝ} (hf : MemLp f 2 P) :
    MemLp (cg_holdoutMean f (n:=n)) 2 (Measure.pi (fun _ : Fin n => P)) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  have hj (i : Fin n) : MemLp (fun s : Fin n → X => f (s i)) 2 Q := by
    have H := measurePreserving_eval (fun _ : Fin n => P) i
    exact hf.comp_measurePreserving H
  have H : MemLp (fun s : Fin n → X => ∑ i, f (s i)) 2 Q :=
    by
      convert (memLp_finset_sum' Finset.univ (fun i _ => hj i)) using 1
      funext s
      simp only [Finset.sum_apply]
  change MemLp (cg_holdoutMean f (n:=n)) 2 Q
  convert H.const_mul ((n:ℝ)⁻¹) using 1
  funext s
  change (∑ i, f (s i))/(n:ℝ) = (n:ℝ)⁻¹ * (∑ i, f (s i))
  rw [div_eq_mul_inv,mul_comm]

theorem cg_protocol_sample_mean_covariance {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 P) (hg₂ : MemLp g 2 P) :
    cov[cg_holdoutMean f (n:=n), cg_holdoutMean g (n:=n); Measure.pi (fun _ : Fin n => P)] =
      cov[f, g; P] / (n:ℝ) := by
  classical
  let Q := Measure.pi (fun _ : Fin n => P)
  let F (i : Fin n) (s : Fin n → X) := f (s i)
  let G (i : Fin n) (s : Fin n → X) := g (s i)
  have hF (i : Fin n) : MemLp (F i) 2 Q := hf₂.comp_measurePreserving (measurePreserving_eval _ i)
  have hG (i : Fin n) : MemLp (G i) 2 Q := hg₂.comp_measurePreserving (measurePreserving_eval _ i)
  have hInd : iIndepFun (fun (i : Fin n) (s : Fin n → X) => s i) Q :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hpair (i j : Fin n) : cov[F i, G j; Q] = if i=j then cov[f,g;P] else 0 := by
    by_cases h : i=j
    · subst j
      rw [if_pos rfl]
      have hp := measurePreserving_eval (fun _ : Fin n => P) i
      have K := covariance_map_fun (μ := Q) (X := f) (Y := g) hf.aestronglyMeasurable hg.aestronglyMeasurable
        hp.measurable.aemeasurable
      rw [hp.map_eq] at K
      exact K.symm
    · rw [if_neg h]
      exact ((hInd.indepFun h).comp hf hg).covariance_eq_zero (hF i) (hG j)
  change cov[fun s => (∑ i, F i s)/(n:ℝ), fun s => (∑ i, G i s)/(n:ℝ); Q] = _
  rw [covariance_fun_div_left,covariance_fun_div_right,covariance_fun_sum_fun_sum hF hG]
  simp_rw [hpair]
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [Finset.sum_ite_eq']
  field_simp

end CondGeoVerif
end CGSource37

-- CGSplitProductMoment
section CGSource38

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace CondGeoVerif

theorem cg_protocol_split_product_variance {X I : Type*} [MeasurableSpace X] [Fintype I]
    (P : Measure X) [IsProbabilityMeasure P] (v : I → X → ℝ) (hv : ∀ i, Measurable (v i))
    (h2 : ∀ i, MemLp (v i) 2 P) :
    let S (x : X × X) := ∑ i, v i x.1 * v i x.2
    MemLp S 2 (P.prod P) ∧
    (∫ x, S x ∂(P.prod P)) = ∑ i, (∫ x, v i x ∂P)^2 ∧
    Var[S; P.prod P] =
      (∑ i, ∑ j, (∫ x, v i x * v j x ∂P)^2) - (∑ i, (∫ x, v i x ∂P)^2)^2 := by
  intro S
  let c (i j : I) (x : X) := v i x * v j x
  have hc (i j) : Integrable (c i j) P := (h2 i).integrable_mul (h2 j)
  have HI (i j) : Integrable (fun x : X × X => c i j x.1 * c i j x.2) (P.prod P) :=
    (hc i j).mul_prod (hc i j)
  have hS (x) : S x ^ 2 = ∑ i, ∑ j, c i j x.1 * c i j x.2 := by
    unfold S
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [c]
    ring
  have hSI : Integrable (fun x => S x ^ 2) (P.prod P) := by
    simp_rw [hS]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => HI i j))
  have hSm : Measurable S := Finset.measurable_sum _ (fun i _ =>
    ((hv i).comp measurable_fst).mul ((hv i).comp measurable_snd))
  have hLp : MemLp S 2 (P.prod P) := (memLp_two_iff_integrable_sq hSm.aestronglyMeasurable).mpr hSI
  have hvI (i) : Integrable (v i) P := (h2 i).integrable (by norm_num)
  have hμ : (∫ x, S x ∂(P.prod P)) = ∑ i, (∫ x, v i x ∂P)^2 := by
    unfold S
    rw [integral_finset_sum _ (fun i _ => (hvI i).mul_prod (hvI i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_prod_mul,pow_two]
  refine ⟨hLp,hμ,?_⟩
  rw [variance_eq_sub hLp,hμ]
  congr 1
  change (∫ x, S x ^ 2 ∂(P.prod P)) = _
  simp_rw [hS]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => HI i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => HI i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_prod_mul,pow_two]

end CondGeoVerif
end CGSource38

-- CGWeightedGaussianMoment
section CGSource39

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_weighted_gauss_dual {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (hP : GaussMarginal P)
    (w : Vec d × Bool → ℝ) (hw : Measurable w) (hwb : ∀ x, |w x| ≤ 1) (L : StrongDual ℝ (Vec d)) :
    MemLp (fun x => w x * L x.1) 2 P ∧
    (∫ x, (w x * L x.1)^2 ∂P) ≤ ‖L‖^2 ∧
    Var[fun x => w x * L x.1; P] ≤ ‖L‖^2 := by
  let f (x : Vec d × Bool) := w x * L x.1
  let g (x : Vec d × Bool) := L x.1
  have hL : MemLp L 2 (gauss d) := IsGaussian.memLp_dual _ L 2 (by finiteness)
  have hL' : MemLp L 2 (P.map Prod.fst) := hP.symm ▸ hL
  have hg : MemLp g 2 P := hL'.comp_of_map measurable_fst.aemeasurable
  have fm : Measurable f := hw.mul (L.continuous.measurable.comp measurable_fst)
  have hfg (x : Vec d × Bool) : ‖f x‖ ≤ ‖g x‖ := by
    change ‖w x * L x.1‖ ≤ ‖L x.1‖
    rw [norm_mul, Real.norm_eq_abs (w x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hwb x)
  have hf : MemLp f 2 P := hg.of_le fm.aestronglyMeasurable (Filter.Eventually.of_forall hfg)
  have hs : (∫ x, g x ^ 2 ∂P) = ‖L‖^2 := by
    change (∫ x, L x.1 ^ 2 ∂P) = _
    have H := variance_dual_stdGaussian L
    rw [variance_eq_integral L.continuous.aemeasurable,integral_strongDual_stdGaussian] at H
    exact (integral_map (f := fun x => L x^2) measurable_fst.aemeasurable
      ((L.continuous.measurable.pow_const 2).aestronglyMeasurable)).symm.trans (by
        rw [hP]
        simpa using H)
  have hsq : (∫ x, f x ^ 2 ∂P) ≤ ‖L‖^2 := by
    rw [← hs]
    apply integral_mono hf.integrable_sq hg.integrable_sq
    intro x
    have H := pow_le_pow_left₀ (norm_nonneg (f x)) (hfg x) 2
    simpa [Real.norm_eq_abs] using H
  refine ⟨hf,hsq,?_⟩
  rw [variance_eq_sub hf]
  exact (sub_le_self _ (sq_nonneg _)).trans hsq

end CondGeoVerif
end CGSource39

-- CGSplitGaussianTest
section CGSource40

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace CondGeoVerif

theorem cg_protocol_sample_mean_integral {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {f : X → ℝ}
    (hf : MemLp f 2 P) :
    (∫ s, cg_holdoutMean f s ∂(Measure.pi (fun _ : Fin n => P))) = ∫ x, f x ∂P := by
  let Q := Measure.pi (fun _ : Fin n => P)
  have hi (i : Fin n) : Integrable (fun s : Fin n → X => f (s i)) Q :=
    (hf.comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)
  have hv (i : Fin n) : (∫ s : Fin n → X, f (s i) ∂Q) = ∫ x, f x ∂P := by
    have H := measurePreserving_eval (fun _ : Fin n => P) i
    have h := integral_map (f := f) H.measurable.aemeasurable (by rw [H.map_eq]; exact hf.aestronglyMeasurable)
    rw [H.map_eq] at h
    exact h.symm
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold cg_holdoutMean
  change (∫ s, (∑ i, f (s i))/(n:ℝ) ∂Q) = _
  rw [integral_div,integral_finset_sum _ (fun i _ => hi i)]
  simp_rw [hv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hnR

set_option maxHeartbeats 850000 in
theorem cg_protocol_split_sample_bound {X I : Type*} [MeasurableSpace X] [Fintype I]
    (P : Measure X) [IsProbabilityMeasure P] (v : I → X → ℝ) (hv : ∀ i, Measurable (v i))
    (h2 : ∀ i, MemLp (v i) 2 P)
    {n : ℕ} (hn : 0 < n)
    (hC : let μ i := ∫ x, v i x ∂P
      (∑ i, ∑ j, μ i * μ j * cov[v i, v j; P]) ≤ ∑ i, (μ i)^2)
    (hF : (∑ i, ∑ j, (cov[v i,v j;P])^2) ≤ (Fintype.card I : ℝ)) :
    let Q := Measure.pi (fun _ : Fin n => P)
    let S (x : (Fin n → X) × (Fin n → X)) :=
      ∑ i, cg_holdoutMean (v i) x.1 * cg_holdoutMean (v i) x.2
    MemLp S 2 (Q.prod Q) ∧
    (∫ x, S x ∂(Q.prod Q)) = ∑ i, (∫ x, v i x ∂P)^2 ∧
    Var[S; Q.prod Q] ≤
      (2/(n:ℝ))*(∑ i, (∫ x, v i x ∂P)^2) + (Fintype.card I : ℝ)/(n:ℝ)^2 := by
  intro Q S
  let a (i : I) := cg_holdoutMean (v i) (n:=n)
  have ha (i : I) : Measurable (a i) :=
    (Finset.measurable_sum _ (fun j _ => (hv i).comp (measurable_pi_apply j))).div_const _
  have ha₂ (i : I) : MemLp (a i) 2 Q := cg_protocol_sample_mean_L2 P n (h2 i)
  have hi (i : I) : (∫ s, a i s ∂Q) = ∫ x, v i x ∂P := cg_protocol_sample_mean_integral P hn (h2 i)
  obtain ⟨hl,hm,hvar⟩ := cg_protocol_split_product_variance Q a ha ha₂
  have hii (i j : I) : (∫ s, a i s * a j s ∂Q) =
      (∫ x, v i x ∂P)*(∫ x, v j x ∂P) + (n:ℝ)⁻¹ * cov[v i,v j;P] := by
    have H := covariance_eq_sub (ha₂ i) (ha₂ j)
    change cov[a i,a j;Q] = _ at H
    rw [cg_protocol_sample_mean_covariance P hn (hv i) (hv j) (h2 i) (h2 j),hi,hi] at H
    unfold a at H
    change _ = (∫ s, cg_holdoutMean (v i) s * cg_holdoutMean (v j) s ∂Q) - _ at H
    unfold a
    simp only [div_eq_mul_inv] at H
    linarith
  refine ⟨hl,by simpa only [hi] using hm,?_⟩
  change Var[S; Q.prod Q] = _ at hvar
  rw [hvar]
  simp_rw [hi,hii]
  have H := cg_protocol_split_moment_variance_bound (fun i => ∫ x, v i x ∂P)
    (fun i j => cov[v i,v j;P]) ((n:ℝ)⁻¹) (by positivity) hC hF
  simpa only [div_eq_mul_inv,inv_pow,mul_comm (Fintype.card I : ℝ) _] using H

theorem cg_protocol_split_test_cost {X I : Type*} [MeasurableSpace X] [Fintype I]
    (P : Measure X) [IsProbabilityMeasure P] (v : I → X → ℝ) (hv : ∀ i, Measurable (v i))
    (h2 : ∀ i, MemLp (v i) 2 P)
    {n : ℕ} (hn : 0 < n) (hI : 1 ≤ Fintype.card I)
    (hμ : (∑ i, (∫ x, v i x ∂P)^2) ≤ 1)
    (hC : let μ i := ∫ x, v i x ∂P
      (∑ i, ∑ j, μ i * μ j * cov[v i, v j; P]) ≤ ∑ i, (μ i)^2)
    (hF : (∑ i, ∑ j, (cov[v i,v j;P])^2) ≤ (Fintype.card I : ℝ))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hnB : 64*Real.sqrt (Fintype.card I : ℝ)/t^2 ≤ (n:ℝ)) :
    let Q := Measure.pi (fun _ : Fin n => P)
    (Q.prod Q) {x | t ≤ |(∑ i, cg_holdoutMean (v i) x.1 * cg_holdoutMean (v i) x.2) -
                          ∑ i, (∫ y, v i y ∂P)^2|} ≤ ENNReal.ofReal (1/8) := by
  intro Q
  obtain ⟨hl,hm,hvar⟩ := cg_protocol_split_sample_bound P v hv h2 hn hC hF
  have H := meas_ge_le_variance_div_sq hl ht0
  rw [hm] at H
  exact H.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos ht0)).mpr (by
    have H := (cg_protocol_split_moment_sqrt_budget hI ht0 ht1 hnB).2
    have M := mul_le_mul_of_nonneg_left hμ (show 0 ≤ 2/(n:ℝ) by positivity)
    linarith)))


end CondGeoVerif

end CGSource40

-- CGCovarianceFromSecond
section CGSource41

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_covariance_CS {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {f g : X → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (cov[f,g;P])^2 ≤ Var[f;P] * Var[g;P] := by
  let a (x : X) := f x - ∫ y,f y ∂P
  let b (x : X) := g x - ∫ y,g y ∂P
  have ha : MemLp a 2 P := hf.sub (memLp_const _)
  have hb : MemLp b 2 P := hg.sub (memLp_const _)
  have Hv := integral_mul_norm_le_Lp_mul_Lq (μ := P) (f := a) (g := b) Real.HolderConjugate.two_two
    (by simpa using ha) (by simpa using hb)
  have hC : |cov[f,g;P]| ≤ Real.sqrt (Var[f;P]) * Real.sqrt (Var[g;P]) := by
    rw [variance_eq_integral hf.aemeasurable,variance_eq_integral hg.aemeasurable]
    change |∫ x, a x*b x ∂P| ≤ Real.sqrt (∫ x,a x^2 ∂P) * Real.sqrt (∫ x,b x^2 ∂P)
    calc
      _ ≤ ∫ x, ‖a x‖ * ‖b x‖ ∂P := by
        simpa only [Real.norm_eq_abs,abs_mul] using
          (norm_integral_le_integral_norm (f := fun x => a x*b x) (μ := P))
      _ ≤ _ := by
        simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,← Real.sqrt_eq_rpow] using Hv
  have H := pow_le_pow_left₀ (abs_nonneg _) hC 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (variance_nonneg f P),Real.sq_sqrt (variance_nonneg g P)] at H
  exact H

set_option maxHeartbeats 850000 in
theorem cg_protocol_covariance_from_second {X I : Type*} [MeasurableSpace X] [Fintype I]
    (P : Measure X) [IsProbabilityMeasure P] (v : I → X → ℝ)
    (h2 : ∀ i, MemLp (v i) 2 P)
    (hsec : ∀ u : I → ℝ, (∫ x, (∑ i, u i * v i x)^2 ∂P) ≤ ∑ i, (u i)^2) :
    let μ i := ∫ x,v i x ∂P
    (∑ i, (μ i)^2) ≤ 1 ∧
    (∑ i, ∑ j, μ i*μ j*cov[v i,v j;P]) ≤ ∑ i, (μ i)^2 ∧
    (∑ i, ∑ j, (cov[v i,v j;P])^2) ≤ (Fintype.card I : ℝ) := by
  classical
  intro μ
  let C (i j : I) := cov[v i,v j;P]
  let S (u : I → ℝ) (x : X) := ∑ i,u i*v i x
  have hm (u : I → ℝ) : MemLp (S u) 2 P := by
    have H := memLp_finset_sum' Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset I)) => (h2 i).const_mul (u i))
    convert H using 1
    funext x
    simp [S,Finset.sum_apply]
  have hw (u : I → ℝ) : (∫ x,S u x ∂P) = ∑ i, u i*μ i := by
    unfold S
    rw [integral_finset_sum _ (fun i _ => ((h2 i).const_mul (u i)).integrable (by norm_num))]
    simp_rw [integral_const_mul]
    rfl
  have hm0 : (∑ i, (μ i)^2) ≤ 1 := by
    let a := ∑ i, (μ i)^2
    have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h := variance_nonneg (X := S μ) (μ := P)
    rw [variance_eq_sub (hm μ),hw] at h
    have H := hsec μ
    have hs : (∑ i, μ i*μ i) = a := by
      unfold a
      simp only [pow_two]
    rw [hs] at h
    change (0:ℝ) ≤ (∫ x, (S μ x)^2 ∂P) - a^2 at h
    change a ≤ 1
    rcases eq_or_lt_of_le ha with he|hl
    · linarith
    · apply (le_of_mul_le_mul_right _ hl)
      change (∫ x, (S μ x)^2 ∂P) ≤ a at H
      nlinarith only [h,H]
  have hquad (u : I → ℝ) : ∑ i, ∑ j, u i*u j*C i j = Var[S u;P] := by
    rw [← covariance_self (hm u).aemeasurable]
    unfold S
    rw [covariance_fun_sum_fun_sum (fun i => (h2 i).const_mul (u i))
      (fun i => (h2 i).const_mul (u i))]
    simp_rw [covariance_const_mul_left,covariance_const_mul_right,C,mul_assoc]
  have hqu (u : I → ℝ) : ∑ i, ∑ j, u i*u j*C i j ≤ ∑ i, (u i)^2 := by
    rw [hquad,variance_eq_sub (hm u)]
    exact (sub_le_self _ (sq_nonneg _)).trans (hsec u)
  have hdiag (j : I) : 0 ≤ C j j ∧ C j j ≤ 1 := by
    have H := covariance_self (h2 j).aemeasurable
    change C j j = _ at H
    constructor
    · rw [H]
      exact variance_nonneg _ _
    let u (i : I) : ℝ := if i=j then 1 else 0
    simpa [u,Finset.sum_ite_eq'] using hqu u
  have hCS (u : I → ℝ) (j : I) : (∑ i,u i*C i j)^2 ≤ C j j*(∑ i,∑ l,u i*u l*C i l) := by
    have HC : cov[S u,v j;P] = ∑ i,u i*C i j := by
      unfold S
      rw [covariance_fun_sum_left (fun i => (h2 i).const_mul (u i)) (h2 j)]
      simp_rw [covariance_const_mul_left,C]
    rw [← HC,hquad,show C j j = Var[v j;P] from covariance_self (h2 j).aemeasurable,mul_comm]
    exact cg_protocol_covariance_CS P (hm u) (h2 j)
  exact ⟨hm0,hqu μ,cg_protocol_covariance_frob C hdiag hqu hCS⟩

end CondGeoVerif
end CGSource41

-- CGIIDCoordinateMoments
section CGSource42

open MeasureTheory ProbabilityTheory Set

namespace CondGeoVerif

theorem cg_protocol_iid_eval_integral {I X : Type*} [Fintype I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (i : I) (f : X → ℝ) (hf : Measurable f) :
    (∫ w : I → X, f (w i) ∂Measure.pi (fun _ => P)) = ∫ x,f x ∂P := by
  let v (w : I → X) := w i
  have E := measurePreserving_eval (fun _ : I => P) i
  have he : (Measure.pi (fun _ : I => P)).map v = P := E.map_eq
  exact (integral_map E.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (congrArg (fun μ : Measure X => ∫ x,f x ∂μ) he)

theorem cg_protocol_iid_eval_indep {I X : Type*} [Fintype I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] :
    iIndepFun (fun (i : I) (w : I → X) => w i) (Measure.pi (fun _ : I => P)) :=
  iIndepFun_pi (X := fun _ : I => (id : X → X)) (fun _ => aemeasurable_id)

theorem cg_protocol_iid_pair_map {I X : Type*} [Fintype I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {i j : I} (h : i ≠ j) :
    (Measure.pi (fun _ : I => P)).map (fun w : I → X => (w i,w j)) = P.prod P := by
  have H := (cg_protocol_iid_eval_indep (I:=I) P).indepFun h
  have hi := measurePreserving_eval (fun _ : I => P) i
  have hj := measurePreserving_eval (fun _ : I => P) j
  exact (H.map_prod_eq_prod_map_map hi.measurable.aemeasurable hj.measurable.aemeasurable).trans
    (congrArg₂ Measure.prod hi.map_eq hj.map_eq)

theorem cg_protocol_iid_singleton_factor {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (i : I) (T : Finset I) (hi : i ∉ T)
    (a : X → ℝ) (g : (T → X) → ℝ) (ha : Measurable a) (hg : Measurable g) :
    (∫ w : I → X, a (w i) * g (fun j : T => w j) ∂Measure.pi (fun _ : I => P)) =
    (∫ x,a x ∂P) * ∫ w : I → X,g (fun j : T => w j) ∂Measure.pi (fun _ : I => P) := by
  let S : Finset I := {i}
  have d : Disjoint S T := Finset.disjoint_singleton_left.mpr hi
  have h := (cg_protocol_iid_eval_indep (I:=I) P).indepFun_finset S T d
    (fun j => measurable_pi_apply j)
  let a' (z : S → X) := a (z ⟨i,Finset.mem_singleton_self i⟩)
  have ha' : Measurable a' := ha.comp (measurable_pi_apply _)
  have H := (h.comp ha' hg).integral_fun_mul_eq_mul_integral
    (ha.comp (measurable_pi_apply i)).aestronglyMeasurable
    (hg.comp (measurable_pi_lambda _ (fun j : T => measurable_pi_apply j.val))).aestronglyMeasurable
  change (∫ w : I → X, a (w i) * g (fun j : T => w j) ∂Measure.pi (fun _ : I => P)) = _ at H
  change (∫ w : I → X, a (w i) * g (fun j : T => w j) ∂Measure.pi (fun _ : I => P)) =
    (∫ w : I → X, a (w i) ∂Measure.pi (fun _ : I => P)) *
      ∫ w : I → X, g (fun j : T => w j) ∂Measure.pi (fun _ : I => P) at H
  rw [H,cg_protocol_iid_eval_integral P i a ha]

theorem cg_protocol_iid_quad_singleton_zero {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (i j k l : I) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (a b c d : X → ℝ) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (hmean : (∫ x,a x ∂P) = 0) :
    (∫ w : I → X, a (w i) * b (w j) * (c (w k) * d (w l)) ∂Measure.pi (fun _ : I => P)) = 0 := by
  let T : Finset I := {j,k,l}
  have hi : i ∉ T := by simp [T,hij,hik,hil]
  let jt : T := ⟨j,by simp [T]⟩
  let kt : T := ⟨k,by simp [T]⟩
  let lt : T := ⟨l,by simp [T]⟩
  let g (w : T → X) := b (w jt) * (c (w kt) * d (w lt))
  have hg : Measurable g := (hb.comp (measurable_pi_apply jt)).mul
    ((hc.comp (measurable_pi_apply kt)).mul (hd.comp (measurable_pi_apply lt)))
  have H := cg_protocol_iid_singleton_factor P i T hi a g ha hg
  rw [hmean,zero_mul] at H
  simp only [mul_assoc]
  exact H

end CondGeoVerif

end CGSource42

-- CGUStatisticAlgebra
section CGSource43

open Finset

namespace CondGeoVerif

theorem cg_protocol_distinct_pair_singleton {I : Type*} {i j k l : I} (hij : i ≠ j)
    (hne : (i,j) ≠ (k,l)) (hswap : (i,j) ≠ (l,k)) :
    (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l) := by
  classical
  by_contra H
  push_neg at H
  obtain ⟨Hi,Hj⟩ := H
  have H1 : i = k ∨ i = l := by by_cases h : i=k; exact Or.inl h; exact Or.inr (Hi h)
  have H2 : j = k ∨ j = l := by by_cases h : j=k; exact Or.inl h; exact Or.inr (Hj h)
  rcases H1 with H1|H1 <;> rcases H2 with H2|H2
  · exact hij (H1.trans H2.symm)
  · exact hne (Prod.ext H1 H2)
  · exact hswap (Prod.ext H1 H2)
  · exact hij (H1.trans H2.symm)

theorem cg_protocol_offdiag_pair_sum {I : Type*} [Fintype I] [DecidableEq I]
    (p : I × I) (hp : p.1 ≠ p.2) (c : ℝ) :
    (∑ q ∈ (Finset.univ : Finset I).offDiag, if q = p ∨ q = p.swap then c else 0) = 2*c := by
  have hps : p ≠ p.swap := fun e => hp (congrArg Prod.fst e)
  have E (q : I × I) : (if q = p ∨ q = p.swap then c else 0) =
      (if q = p then c else 0) + (if q = p.swap then c else 0) := by
    by_cases hq : q = p
    · subst q
      simp [hps]
    · by_cases hr : q = p.swap
      · rw [if_pos (Or.inr hr),if_neg hq,if_pos hr,zero_add]
      · rw [if_neg (not_or.mpr ⟨hq,hr⟩),if_neg hq,if_neg hr,zero_add]
  simp_rw [E,Finset.sum_add_distrib]
  have h1 : p ∈ (Finset.univ : Finset I).offDiag := by simp [hp]
  have h2 : p.swap ∈ (Finset.univ : Finset I).offDiag := by simp [Ne.symm hp]
  simp [Finset.sum_ite_eq',h1,h2,two_mul]

theorem cg_protocol_offdiag_card_fin {n : ℕ} (h : 1 ≤ n) :
    ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) = n*((n : ℝ)-1) := by
  rw [Finset.offDiag_card]
  simp only [Finset.card_univ,Fintype.card_fin]
  have hn : n ≤ n*n := by
    exact le_mul_of_one_le_right (Nat.zero_le n) h
  rw [Nat.cast_sub hn,Nat.cast_mul]
  ring

theorem cg_protocol_offdiag_as_ite {I : Type*} [Fintype I] [DecidableEq I] (f : I × I → ℝ) :
    (∑ p ∈ (Finset.univ : Finset I).offDiag, f p) =
      ∑ i,∑ j, if i=j then 0 else f (i,j) := by
  have E : (Finset.univ : Finset I).offDiag =
      (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2) := by ext; simp
  rw [E,Finset.sum_filter,Fintype.sum_prod_type]
  simp [ite_not]

theorem cg_protocol_offdiag_fst_sum {n : ℕ} (h : 1 ≤ n) (f : Fin n → ℝ) :
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1) = ((n:ℝ)-1) * ∑ i,f i := by
  rw [cg_protocol_offdiag_as_ite]
  have E (i : Fin n) : (∑ j : Fin n, if i=j then 0 else f i) = ((n:ℝ)-1)*f i := by
    rw [show (∑ j : Fin n, if i=j then 0 else f i) =
      ∑ j : Fin n, if j ≠ i then f i else 0 by apply Finset.sum_congr rfl; intro j _; by_cases e : i=j <;> simp [e,Ne.symm]]
    rw [← Finset.sum_filter,Finset.filter_ne',Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (by simp)]
    simp [Nat.cast_sub h]
  simp_rw [E]
  rw [Finset.mul_sum]

theorem cg_protocol_offdiag_snd_sum {n : ℕ} (h : 1 ≤ n) (f : Fin n → ℝ) :
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.2) = ((n:ℝ)-1) * ∑ i,f i := by
  rw [cg_protocol_offdiag_as_ite,Finset.sum_comm]
  have H (j i : Fin n) : (if i=j then 0 else f j) = if j=i then 0 else f j := by
    by_cases h : i=j
    · simp [h]
    · simp [h,Ne.symm h]
  simp_rw [H]
  rw [← cg_protocol_offdiag_as_ite (fun p => f p.1),cg_protocol_offdiag_fst_sum h]

end CondGeoVerif

end CGSource43

-- CGUStatisticKernels
section CGSource44

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace CondGeoVerif

noncomputable abbrev cgIID {I X : Type*} [Fintype I] [MeasurableSpace X] (P : Measure X) : Measure (I → X) :=
  Measure.pi (fun _ : I => P)

noncomputable def cgPairKernel {I X A : Type*} [Fintype A] (v : A → X → ℝ)
    (p : I × I) (w : I → X) : ℝ :=
  ∑ a, v a (w p.1) * v a (w p.2)

theorem cg_protocol_iid_pullback_memLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} (hφ : Measurable φ)
    (hlaw : μ.map φ = ν) {f : Y → ℝ} (hf : Measurable f) (hLp : MemLp f 2 ν) :
    MemLp (fun x => f (φ x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq (hf.comp hφ).aestronglyMeasurable).2
  have H : Integrable (fun y => f y ^ 2) (μ.map φ) := hlaw.symm ▸ hLp.integrable_sq
  exact H.comp_measurable hφ

theorem cg_protocol_iid_pair_mul_memLp {I X : Type*} [Fintype I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {i j : I} (hij : i ≠ j)
    (v w : X → ℝ) (hv : Measurable v) (hw : Measurable w)
    (h2v : MemLp v 2 P) (h2w : MemLp w 2 P) :
    MemLp (fun z : I → X => v (z i) * w (z j)) 2 (cgIID P) := by
  let F (z : X × X) := v z.1 * w z.2
  have hF : Measurable F := (hv.comp measurable_fst).mul (hw.comp measurable_snd)
  have hF2 : MemLp F 2 (P.prod P) := by
    refine (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 ?_
    have H := h2v.integrable_sq.mul_prod h2w.integrable_sq
    simpa [F,mul_pow] using H
  exact cg_protocol_iid_pullback_memLp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    (cg_protocol_iid_pair_map P hij) hF hF2

theorem cg_protocol_iid_pair_moments {I X A : Type*} [Fintype I] [MeasurableSpace X] [Fintype A]
    (P : Measure X) [IsProbabilityMeasure P] (v : A → X → ℝ)
    (hv : ∀ a, Measurable (v a)) (h2 : ∀ a, MemLp (v a) 2 P)
    (hcenter : ∀ a, (∫ x,v a x ∂P) = 0)
    (p : I × I) (hp : p.1 ≠ p.2) :
    MemLp (cgPairKernel v p) 2 (cgIID P) ∧
    (∫ w,cgPairKernel v p w ∂cgIID P) = 0 ∧
    (∫ w,(cgPairKernel v p w)^2 ∂cgIID P) =
      ∑ a,∑ b,(∫ x,v a x*v b x ∂P)^2 := by
  let T (w : I → X) := (w p.1,w p.2)
  let F (x : X × X) := ∑ a,v a x.1*v a x.2
  have hT : Measurable T := (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)
  have hTL : (cgIID P).map T = P.prod P := cg_protocol_iid_pair_map P hp
  have hF : Measurable F := Finset.measurable_sum _ fun a _ =>
    ((hv a).comp measurable_fst).mul ((hv a).comp measurable_snd)
  have H := cg_protocol_split_product_variance P v hv h2
  change MemLp F 2 (P.prod P) ∧ (∫ x,F x ∂(P.prod P)) = _ ∧ Var[F; P.prod P] = _ at H
  obtain ⟨hlp,hm,hvar⟩ := H
  simp only [hcenter,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,sub_zero] at hm hvar
  have hsecond : (∫ x,F x^2 ∂(P.prod P)) = ∑ a,∑ b,(∫ x,v a x*v b x ∂P)^2 := by
    rw [← variance_of_integral_eq_zero hF.aemeasurable hm]
    exact hvar
  refine ⟨cg_protocol_iid_pullback_memLp hT hTL hF hlp,?_,?_⟩
  · change (∫ w,F (T w) ∂cgIID P) = 0
    rw [← integral_map hT.aemeasurable hF.aestronglyMeasurable,hTL,hm]
  · change (∫ w,F (T w)^2 ∂cgIID P) = _
    rw [← integral_map (f:=fun x => F x ^ 2) hT.aemeasurable
      (hF.pow_const 2).aestronglyMeasurable,hTL,hsecond]

theorem cg_protocol_pair_kernel_swap {I X A : Type*} [Fintype A] (v : A → X → ℝ)
    (p : I × I) (w : I → X) : cgPairKernel v p.swap w = cgPairKernel v p w := by
  unfold cgPairKernel
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem cg_protocol_iid_pair_cross_disjoint_singleton {I X A : Type*} [Fintype I]
    [DecidableEq I] [MeasurableSpace X] [Fintype A] (P : Measure X) [IsProbabilityMeasure P]
    (v : A → X → ℝ) (hv : ∀ a, Measurable (v a)) (h2 : ∀ a, MemLp (v a) 2 P)
    (hcenter : ∀ a, (∫ x,v a x ∂P) = 0) (p q : I × I)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (h1 : p.1 ≠ q.1) (h2' : p.1 ≠ q.2) :
    (∫ w,cgPairKernel v p w * cgPairKernel v q w ∂cgIID P) = 0 := by
  have Hp (a : A) := cg_protocol_iid_pair_mul_memLp P hp (v a) (v a) (hv a) (hv a) (h2 a) (h2 a)
  have Hq (a : A) := cg_protocol_iid_pair_mul_memLp P hq (v a) (v a) (hv a) (hv a) (h2 a) (h2 a)
  have H (a b : A) := (Hp a).integrable_mul (Hq b)
  unfold cgPairKernel
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  have HS := integral_finset_sum Finset.univ (fun a _ => integrable_finset_sum Finset.univ
    (fun b _ => H a b))
  change (∫ w, ∑ a, ∑ b, (v a (w p.1) * v a (w p.2)) * (v b (w q.1) * v b (w q.2)) ∂cgIID P) = _ at HS
  rw [HS]
  apply Finset.sum_eq_zero
  intro a _
  have HT := integral_finset_sum Finset.univ (fun b _ => H a b)
  change (∫ w, ∑ b, (v a (w p.1) * v a (w p.2)) * (v b (w q.1) * v b (w q.2)) ∂cgIID P) = _ at HT
  change (∫ w, ∑ b, (v a (w p.1) * v a (w p.2)) * (v b (w q.1) * v b (w q.2)) ∂cgIID P) = 0
  rw [HT]
  apply Finset.sum_eq_zero
  intro b _
  exact cg_protocol_iid_quad_singleton_zero P p.1 p.2 q.1 q.2 hp h1 h2'
    (v a) (v a) (v b) (v b) (hv a) (hv a) (hv b) (hv b) (hcenter a)

theorem cg_protocol_iid_pair_cross {I X A : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] [Fintype A] (P : Measure X) [IsProbabilityMeasure P]
    (v : A → X → ℝ) (hv : ∀ a, Measurable (v a)) (h2 : ∀ a, MemLp (v a) 2 P)
    (hcenter : ∀ a, (∫ x,v a x ∂P) = 0) (p q : I × I)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    (∫ w,cgPairKernel v p w * cgPairKernel v q w ∂cgIID P) =
    if q=p ∨ q=p.swap then ∑ a,∑ b,(∫ x,v a x * v b x ∂P)^2 else 0 := by
  by_cases h : q=p ∨ q=p.swap
  · rw [if_pos h]
    rcases h with heq|heq
    · subst q
      simp_rw [← pow_two]
      exact (cg_protocol_iid_pair_moments P v hv h2 hcenter p hp).2.2
    · subst q
      simp_rw [cg_protocol_pair_kernel_swap,← pow_two]
      exact (cg_protocol_iid_pair_moments P v hv h2 hcenter p hp).2.2
  · rw [if_neg h]
    have hn : p ≠ q := fun H => h (Or.inl H.symm)
    have hs : p ≠ q.swap := by
      intro H
      exact h (Or.inr (by simpa using (congrArg Prod.swap H).symm))
    rcases p with ⟨i,j⟩
    rcases q with ⟨k,l⟩
    rcases cg_protocol_distinct_pair_singleton hp hn hs with H|H
    · exact cg_protocol_iid_pair_cross_disjoint_singleton P v hv h2 hcenter (i,j) (k,l) hp hq H.1 H.2
    · have R := cg_protocol_iid_pair_cross_disjoint_singleton P v hv h2 hcenter ((i,j).swap) (k,l)
        (Ne.symm hp) hq H.1 H.2
      simpa only [cg_protocol_pair_kernel_swap] using R

end CondGeoVerif

end CGSource44

-- CGUStatisticAssemble
section CGSource45

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace CondGeoVerif

theorem cg_protocol_integral_prod_sums {Ω I J : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset I) (t : Finset J) (a : I → Ω → ℝ) (b : J → Ω → ℝ)
    (ha : ∀ i ∈ s, MemLp (a i) 2 μ) (hb : ∀ j ∈ t, MemLp (b j) 2 μ) :
    (∫ x,(∑ i ∈ s,a i x)*(∑ j ∈ t,b j x) ∂μ) =
      ∑ i ∈ s,∑ j ∈ t,∫ x,a i x * b j x ∂μ := by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  have h (i : I) (hi : i ∈ s) (j : J) (hj : j ∈ t) :
      Integrable (fun x => a i x*b j x) μ := (ha i hi).integrable_mul (hb j hj)
  rw [integral_finset_sum s (fun i hi => integrable_finset_sum t (h i hi))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finset_sum t (h i hi)]

theorem cg_protocol_iid_linear_cross {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (l : X → ℝ) (hl : Measurable l)
    (hzero : (∫ x,l x ∂P) = 0) (i j : I) :
    (∫ w : I → X,l (w i)*l (w j) ∂cgIID P) = if i=j then (∫ x,l x^2 ∂P) else 0 := by
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    simp_rw [← pow_two]
    exact cg_protocol_iid_eval_integral P i (fun x => l x ^ 2) (hl.pow_const 2)
  · rw [if_neg h]
    have H := ((cg_protocol_iid_eval_indep (I:=I) P).indepFun h).comp hl hl
    have H' := H.integral_fun_mul_eq_mul_integral
      (hl.comp (measurable_pi_apply i)).aestronglyMeasurable
      (hl.comp (measurable_pi_apply j)).aestronglyMeasurable
    change (∫ w : I → X,l (w i)*l (w j) ∂cgIID P) =
      (∫ w : I → X,l (w i) ∂cgIID P) * ∫ w : I → X,l (w j) ∂cgIID P at H'
    rw [H',cg_protocol_iid_eval_integral P i l hl,hzero,zero_mul]

theorem cg_protocol_iid_pair_linear_cross_of_distinct {I X A : Type*} [Fintype I]
    [DecidableEq I] [MeasurableSpace X] [Fintype A]
    (P : Measure X) [IsProbabilityMeasure P] (v : A → X → ℝ)
    (hv : ∀ a, Measurable (v a)) (h2 : ∀ a, MemLp (v a) 2 P)
    (hcenter : ∀ a, (∫ x,v a x ∂P) = 0) (l : X → ℝ) (hl : Measurable l)
    (h2l : MemLp l 2 P) (i : I) (p : I × I) (hp : p.1 ≠ p.2) (hi : p.1 ≠ i) :
    (∫ w : I → X,l (w i) * cgPairKernel v p w ∂cgIID P) = 0 := by
  have H := measurePreserving_eval (fun _ : I => P) i
  have Hℓ := cg_protocol_iid_pullback_memLp H.measurable H.map_eq hl h2l
  have KV (a : A) := cg_protocol_iid_pair_mul_memLp P hp (v a) (v a) (hv a) (hv a) (h2 a) (h2 a)
  unfold cgPairKernel
  simp_rw [Finset.mul_sum]
  have HI := integral_finset_sum Finset.univ (fun a _ => Hℓ.integrable_mul (KV a))
  change (∫ w : I → X,∑ a,l (w i)*(v a (w p.1)*v a (w p.2)) ∂cgIID P) = _ at HI
  rw [HI]
  apply Finset.sum_eq_zero
  intro a _
  have E (w : I → X) : l (w i)*(v a (w p.1)*v a (w p.2)) =
      v a (w p.1)*v a (w p.2)*(l (w i)*(fun _ : X => (1:ℝ)) (w i)) := by simp; ring
  change (∫ w : I → X,l (w i)*(v a (w p.1)*v a (w p.2)) ∂cgIID P) = 0
  simp_rw [E]
  exact cg_protocol_iid_quad_singleton_zero P p.1 p.2 i i hp hi hi (v a) (v a) l
    (fun _ => 1) (hv a) (hv a) hl measurable_const (hcenter a)

theorem cg_protocol_iid_pair_linear_cross {I X A : Type*} [Fintype I]
    [DecidableEq I] [MeasurableSpace X] [Fintype A]
    (P : Measure X) [IsProbabilityMeasure P] (v : A → X → ℝ)
    (hv : ∀ a, Measurable (v a)) (h2 : ∀ a, MemLp (v a) 2 P)
    (hcenter : ∀ a, (∫ x,v a x ∂P) = 0) (l : X → ℝ) (hl : Measurable l)
    (h2l : MemLp l 2 P) (i : I) (p : I × I) (hp : p.1 ≠ p.2) :
    (∫ w : I → X,l (w i) * cgPairKernel v p w ∂cgIID P) = 0 := by
  by_cases hi : p.1=i
  · have H := cg_protocol_iid_pair_linear_cross_of_distinct P v hv h2 hcenter l hl h2l i
      p.swap (Ne.symm hp) (by simpa [hi] using (Ne.symm hp))
    simpa only [cg_protocol_pair_kernel_swap] using H
  · exact cg_protocol_iid_pair_linear_cross_of_distinct P v hv h2 hcenter l hl h2l i p hp hi

noncomputable def cgOffDiagKernelSum {I X A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v : A → X → ℝ) (w : I → X) :=
  ∑ p ∈ (Finset.univ : Finset I).offDiag,cgPairKernel v p w

theorem cg_protocol_iid_centered_stat_moments {X A : Type*} [MeasurableSpace X] [Fintype A]
    (P : Measure X) [IsProbabilityMeasure P] (v : A → X → ℝ)
    (hv : ∀ a, Measurable (v a)) (h2 : ∀ a, MemLp (v a) 2 P)
    (hcenter : ∀ a, (∫ x,v a x ∂P) = 0) (l : X → ℝ) (hl : Measurable l)
    (h2l : MemLp l 2 P) (hl0 : (∫ x,l x ∂P) = 0) (n : ℕ) (hn : 1 ≤ n) :
    let a (w : Fin n → X) := ∑ i,l (w i)
    let b (w : Fin n → X) := cgOffDiagKernelSum v w
    MemLp a 2 (cgIID P) ∧ MemLp b 2 (cgIID P) ∧
    (∫ w,a w ∂cgIID P) = 0 ∧ (∫ w,b w ∂cgIID P) = 0 ∧
    (∫ w,(a w)^2 ∂cgIID P) = (n:ℝ)*(∫ x,(l x)^2 ∂P) ∧
    (∫ w,a w*b w ∂cgIID P) = 0 ∧
    (∫ w,(b w)^2 ∂cgIID P) =
      2*(n:ℝ)*((n:ℝ)-1)*(∑ a,∑ b,(∫ x,v a x*v b x ∂P)^2) := by
  intro a b
  let S := (Finset.univ : Finset (Fin n)).offDiag
  have hA (i : Fin n) : MemLp (fun w : Fin n → X => l (w i)) 2 (cgIID P) := by
    have H := measurePreserving_eval (fun _ : Fin n => P) i
    exact cg_protocol_iid_pullback_memLp H.measurable H.map_eq hl h2l
  have hP (p : Fin n × Fin n) (hp : p ∈ S) : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  have hB (p : Fin n × Fin n) (hp : p ∈ S) :=
    cg_protocol_iid_pair_moments P v hv h2 hcenter p (hP p hp)
  have AL : MemLp a 2 (cgIID P) := by
    unfold a
    have H := memLp_finset_sum' (Finset.univ : Finset (Fin n)) (fun i _ => hA i)
    convert H using 1
    funext w
    simp [Finset.sum_apply]
  have BL : MemLp b 2 (cgIID P) := by
    unfold b cgOffDiagKernelSum
    have H := memLp_finset_sum' S (fun p hp => (hB p hp).1)
    convert H using 1
    funext w
    simp [Finset.sum_apply,S]
  refine ⟨AL,BL,?_,?_,?_,?_,?_⟩
  · change (∫ w : Fin n → X, ∑ i,l (w i) ∂cgIID P) = 0
    rw [integral_finset_sum _ (fun i _ => (hA i).integrable (by norm_num))]
    simp_rw [cg_protocol_iid_eval_integral P _ l hl,hl0,Finset.sum_const_zero]
  · change (∫ w : Fin n → X,∑ p ∈ S,cgPairKernel v p w ∂cgIID P) = 0
    rw [integral_finset_sum _ (fun p hp => (hB p hp).1.integrable (by norm_num))]
    exact Finset.sum_eq_zero (fun p hp => (hB p hp).2.1)
  · have E (w : Fin n → X) : a w ^ 2 = a w * a w := pow_two _
    simp_rw [E]
    change (∫ w,(∑ i : Fin n,l (w i))*(∑ j : Fin n,l (w j)) ∂cgIID P) = _
    rw [cg_protocol_integral_prod_sums _ _ _ _ _ (fun i _ => hA i) (fun j _ => hA j)]
    simp_rw [cg_protocol_iid_linear_cross P l hl hl0]
    simp [Finset.sum_ite_eq, nsmul_eq_mul]
  · change (∫ w,(∑ i : Fin n,l (w i))*(∑ p ∈ S,cgPairKernel v p w) ∂cgIID P) = _
    rw [cg_protocol_integral_prod_sums _ _ _ _ _ (fun i _ => hA i) (fun p hp => (hB p hp).1)]
    exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun p hp =>
      cg_protocol_iid_pair_linear_cross P v hv h2 hcenter l hl h2l i p (hP p hp)))
  · have E0 (w : Fin n → X) : b w ^ 2 = b w * b w := pow_two _
    simp_rw [E0]
    change (∫ w,(∑ p ∈ S,cgPairKernel v p w)*(∑ q ∈ S,cgPairKernel v q w) ∂cgIID P) = _
    rw [cg_protocol_integral_prod_sums _ _ _ _ _ (fun p hp => (hB p hp).1) (fun p hp => (hB p hp).1)]
    let c := ∑ a,∑ b,(∫ x,v a x*v b x ∂P)^2
    have E (p : Fin n × Fin n) (hp : p ∈ S) :
        (∑ q ∈ S,∫ w,cgPairKernel v p w * cgPairKernel v q w ∂cgIID P) = 2*c := by
      exact (Finset.sum_congr rfl (fun q hq =>
        cg_protocol_iid_pair_cross P v hv h2 hcenter p q (hP p hp) (hP q hq))).trans
        (cg_protocol_offdiag_pair_sum p (hP p hp) c)
    rw [Finset.sum_congr rfl E,Finset.sum_const,nsmul_eq_mul,cg_protocol_offdiag_card_fin hn]
    change (n:ℝ)*((n:ℝ)-1)*(2*c) = 2*(n:ℝ)*((n:ℝ)-1)*c
    ring

end CondGeoVerif

end CGSource45

-- CGUStatisticExactMoments
section CGSource46

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace CondGeoVerif

noncomputable def cgUStatistic {X A : Type*} [Fintype A] (v : A → X → ℝ)
    (n : ℕ) (w : Fin n → X) : ℝ :=
  (1 / ((n:ℝ)*((n:ℝ)-1))) * cgOffDiagKernelSum v w

theorem cg_protocol_kernel_center_split {I X A : Type*} [Fintype A] (v : A → X → ℝ)
    (m : A → ℝ) (p : I × I) (w : I → X) :
    cgPairKernel v p w =
      (∑ a,(m a)^2) + (∑ a,m a*(v a (w p.1)-m a)) +
        (∑ a,m a*(v a (w p.2)-m a)) +
          cgPairKernel (fun a x => v a x-m a) p w := by
  unfold cgPairKernel
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem cg_protocol_ustat_center_split {X A : Type*} [Fintype A] (v : A → X → ℝ)
    (m : A → ℝ) {n : ℕ} (hn : 2 ≤ n) (w : Fin n → X) :
    cgUStatistic v n w = (∑ a,(m a)^2) +
      (2/(n:ℝ))*(∑ i,∑ a,m a*(v a (w i)-m a)) +
      (1/((n:ℝ)*((n:ℝ)-1)))*cgOffDiagKernelSum (fun a x => v a x-m a) w := by
  let S := (Finset.univ : Finset (Fin n)).offDiag
  let b := ∑ a,(m a)^2
  let l (x : X) := ∑ a,m a*(v a x-m a)
  let c := cgOffDiagKernelSum (fun a x => v a x-m a) w
  have E :
      cgOffDiagKernelSum v w = (n:ℝ)*((n:ℝ)-1)*b +
        ((n:ℝ)-1)*(∑ i, l (w i)) + ((n:ℝ)-1)*(∑ i, l (w i)) + c := by
    have H (p : Fin n × Fin n) : cgPairKernel v p w =
      b+l (w p.1)+l (w p.2)+cgPairKernel (fun a x => v a x-m a) p w :=
        cg_protocol_kernel_center_split v m p w
    change (∑ p ∈ S,cgPairKernel v p w) = _
    rw [Finset.sum_congr rfl (fun p _ => H p)]
    simp_rw [Finset.sum_add_distrib]
    have hn' : 1 ≤ n := by omega
    have Hf := cg_protocol_offdiag_fst_sum hn' (fun i => l (w i))
    have Hg := cg_protocol_offdiag_snd_sum hn' (fun i => l (w i))
    change (∑ p ∈ S,l (w p.1)) = _ at Hf
    change (∑ p ∈ S,l (w p.2)) = _ at Hg
    rw [Finset.sum_const,nsmul_eq_mul,cg_protocol_offdiag_card_fin hn',Hf,Hg]
    rfl
  unfold cgUStatistic
  rw [E]
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR' : (n:ℝ)-1 ≠ 0 := by
    have H : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  change (1/((n:ℝ)*((n:ℝ)-1)))*_ =
    b+(2/(n:ℝ))*(∑ i,l (w i))+(1/((n:ℝ)*((n:ℝ)-1)))*c
  field_simp [hnR,hnR'] <;> ring

theorem cg_protocol_scaled_centered_pair_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfg : (∫ x,f x * g x ∂μ) = 0) (a b : ℝ) :
    (∫ x,(a*f x+b*g x)^2 ∂μ) =
      a^2*(∫ x,(f x)^2 ∂μ)+b^2*(∫ x,(g x)^2 ∂μ) := by
  have E (x : Ω) : (a*f x+b*g x)^2 =
    (a^2*(f x)^2+(2*a*b)*(f x*g x))+b^2*(g x)^2 := by ring
  simp_rw [E]
  have h1 := hf.integrable_sq.const_mul (a^2)
  have h2 := (hf.integrable_mul hg).const_mul (2*a*b)
  have h3 := hg.integrable_sq.const_mul (b^2)
  have HH := integral_add (h1.add h2) h3
  change (∫ x,(a^2*(f x)^2+(2*a*b)*(f x*g x))+b^2*(g x)^2 ∂μ) =
    (∫ x,a^2*(f x)^2+(2*a*b)*(f x*g x) ∂μ)+(∫ x,b^2*(g x)^2 ∂μ) at HH
  rw [HH]
  have H := integral_add h1 h2
  change (∫ x,a^2*(f x)^2+(2*a*b)*(f x*g x) ∂μ) =
    (∫ x,a^2*(f x)^2 ∂μ)+(∫ x,(2*a*b)*(f x*g x) ∂μ) at H
  rw [H]
  simp_rw [integral_const_mul]
  rw [hfg,mul_zero,add_zero]

set_option maxHeartbeats 1200000 in
theorem cg_protocol_ustat_exact_moments {X A : Type*} [MeasurableSpace X] [Fintype A]
    (P : Measure X) [IsProbabilityMeasure P] (v : A → X → ℝ)
    (hv : ∀ a, Measurable (v a)) (h2 : ∀ a, MemLp (v a) 2 P)
    (n : ℕ) (hn : 2 ≤ n) :
    let m (a : A) := ∫ x,v a x ∂P
    let C (a b : A) := ∫ x,(v a x-m a)*(v b x-m b) ∂P
    let U := cgUStatistic v n
    MemLp U 2 (cgIID P) ∧
    (∫ w,U w ∂cgIID P) = (∑ a,(m a)^2) ∧
    (∫ w,(U w-(∑ a,(m a)^2))^2 ∂cgIID P) =
      4*(∑ a,∑ b,m a*m b*C a b)/n +
        2*(∑ a,∑ b,(C a b)^2)/((n:ℝ)*((n:ℝ)-1)) := by
  intro m C U
  let Z (a : A) (x : X) := v a x-m a
  let l (x : X) := ∑ a,m a*Z a x
  let a (w : Fin n → X) := ∑ i,l (w i)
  let b (w : Fin n → X) := cgOffDiagKernelSum Z w
  let cA : ℝ := 2/(n:ℝ)
  let cB : ℝ := 1/((n:ℝ)*((n:ℝ)-1))
  let M := ∑ a,(m a)^2
  have hZ (a : A) : Measurable (Z a) := (hv a).sub_const (m a)
  have hZ2 (a : A) : MemLp (Z a) 2 P := (h2 a).sub (memLp_const (m a))
  have hZ0 (a : A) : (∫ x,Z a x ∂P) = 0 := by
    unfold Z
    rw [integral_sub ((h2 a).integrable (by norm_num)) (integrable_const (m a))]
    simp [m]
  have hJ (a : A) : MemLp (fun x => m a * Z a x) 2 P := (hZ2 a).const_mul (m a)
  have hl : Measurable l := Finset.measurable_sum _ fun a _ => (hZ a).const_mul (m a)
  have hl2 : MemLp l 2 P := by
    have H := memLp_finset_sum' (Finset.univ : Finset A) (fun a _ => hJ a)
    convert H using 1
    funext x
    simp [l,Finset.sum_apply]
  have hl0 : (∫ x,l x ∂P) = 0 := by
    unfold l
    rw [integral_finset_sum _ (fun a _ => (hJ a).integrable (by norm_num))]
    simp_rw [integral_const_mul,hZ0,mul_zero,Finset.sum_const_zero]
  have hl_sq :
      (∫ x,(l x)^2 ∂P) = ∑ a,∑ b,m a*m b*C a b := by
    have Hl (x : X) : (l x)^2 = l x*l x := pow_two _
    simp_rw [Hl]
    unfold l
    rw [cg_protocol_integral_prod_sums _ _ _ _ _ (fun a _ => hJ a) (fun a _ => hJ a)]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    change m a*Z a x*(m b*Z b x) = m a*m b*(Z a x*Z b x)
    ring
  obtain ⟨ha,hb,ha0,hb0,ha2,hab,hb2⟩ :=
    cg_protocol_iid_centered_stat_moments P Z hZ hZ2 hZ0 l hl hl2 hl0 n (by omega)
  change MemLp a 2 (cgIID P) at ha
  change MemLp b 2 (cgIID P) at hb
  have E (w : Fin n → X) : U w = M+cA*a w+cB*b w := cg_protocol_ustat_center_split v m hn w
  refine ⟨?_,?_,?_⟩
  · have K : U = fun w => M+cA*a w+cB*b w := funext E
    rw [K]
    exact ((memLp_const M).add (ha.const_mul cA)).add (hb.const_mul cB)
  · change (∫ w,U w ∂cgIID P) = M
    simp_rw [E]
    have HIa := (ha.const_mul cA).integrable (by norm_num)
    have HIb := (hb.const_mul cB).integrable (by norm_num)
    have HI := integral_add ((integrable_const M).add HIa) HIb
    change (∫ w,M+cA*a w+cB*b w ∂cgIID P) = (∫ w,M+cA*a w ∂cgIID P) +
      ∫ w,cB*b w ∂cgIID P at HI
    rw [HI]
    have H := integral_add (integrable_const M) HIa
    change (∫ w,M+cA*a w ∂cgIID P) = (∫ _ : Fin n → X,M ∂cgIID P) +
      ∫ w,cA*a w ∂cgIID P at H
    rw [H]
    change (∫ w,a w ∂cgIID P) = 0 at ha0
    change (∫ w,b w ∂cgIID P) = 0 at hb0
    rw [integral_const_mul,integral_const_mul,ha0,hb0]
    simp
  · change (∫ w,(U w-M)^2 ∂cgIID P) = _
    have H (w : Fin n → X) : U w-M = cA*a w+cB*b w := by rw [E]; ring
    simp_rw [H]
    rw [cg_protocol_scaled_centered_pair_sq _ a b ha hb hab,ha2,hb2,hl_sq]
    have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnR' : (n:ℝ)-1 ≠ 0 := by
      have H : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    unfold cA cB
    change (2/(n:ℝ))^2*((n:ℝ)*(∑ a,∑ b,m a*m b*C a b)) +
        (1/((n:ℝ)*((n:ℝ)-1)))^2*(2*(n:ℝ)*((n:ℝ)-1)*(∑ a,∑ b,(C a b)^2)) = _
    field_simp [hnR,hnR'] <;> ring

end CondGeoVerif

end CGSource46

-- CGUStatisticCovBound
section CGSource47

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_inner_center_sq {X A : Type*} [MeasurableSpace X] [Fintype A]
    (P : Measure X) [IsProbabilityMeasure P] (v : A → X → ℝ)
    (h2 : ∀ a, MemLp (v a) 2 P) (u : A → ℝ) :
    (∫ x,(∑ a,u a*v a x)^2 ∂P) =
      ∑ a,∑ b,u a*u b*(∫ x,v a x*v b x ∂P) := by
  have E (x : X) : (∑ a,u a*v a x)^2 = (∑ a,u a*v a x)*(∑ a,u a*v a x) := pow_two _
  simp_rw [E]
  rw [cg_protocol_integral_prod_sums _ _ _ _ _
    (fun a _ => (h2 a).const_mul (u a)) (fun a _ => (h2 a).const_mul (u a))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

set_option maxHeartbeats 950000 in
theorem cg_protocol_centered_cov_frob_bound {X A : Type*} [MeasurableSpace X] [Fintype A]
    (P : Measure X) [IsProbabilityMeasure P] {B : ℝ} (v : A → X → ℝ)
    (h2 : ∀ a, MemLp (v a) 2 P) (hc : ∀ a, (∫ x,v a x ∂P) = 0)
    (hQ : ∀ u : A → ℝ, (∫ x,(∑ a,u a*v a x)^2 ∂P) ≤ B^2 * ∑ a,(u a)^2) :
    (∑ a,∑ b,(∫ x,v a x*v b x ∂P)^2) ≤ (Fintype.card A : ℝ) * B^4 := by
  classical
  let C (a b : A) := ∫ x,v a x*v b x ∂P
  let F (u : A → ℝ) (x : X) := ∑ a,u a*v a x
  have Lj (j : A) : C j j ≤ B^2 := by
    have H := hQ (fun a => if a=j then 1 else 0)
    simpa [C,pow_two,Finset.sum_ite_eq'] using H
  have hnn (j : A) : 0 ≤ C j j := integral_nonneg (fun _ => mul_self_nonneg _)
  have f2 (u : A → ℝ) : MemLp (F u) 2 P := by
    have H := memLp_finset_sum' (Finset.univ : Finset A) (fun a _ => (h2 a).const_mul (u a))
    convert H using 1
    funext x
    simp [F,Finset.sum_apply]
  have f0 (u : A → ℝ) : (∫ x,F u x ∂P) = 0 := by
    unfold F
    rw [integral_finset_sum _ (fun a _ => ((h2 a).const_mul (u a)).integrable (by norm_num))]
    simp_rw [integral_const_mul,hc,mul_zero,Finset.sum_const_zero]
  have H (j : A) : (∑ a,(C a j)^2) ≤ B^4 := by
    let u (a : A) := C a j
    let s := ∑ a,(C a j)^2
    have hs0 : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have Hc : cov[F u,v j;P] = s := by
      unfold covariance
      simp only [f0,hc,sub_zero]
      unfold F
      simp_rw [Finset.sum_mul]
      have hI (a : A) := ((h2 a).const_mul (u a)).integrable_mul (h2 j)
      have HS := integral_finset_sum Finset.univ (fun a _ => hI a)
      change (∫ x,∑ a,u a*v a x*v j x ∂P) = _ at HS
      rw [HS]
      unfold s
      apply Finset.sum_congr rfl
      intro a _
      change (∫ x,u a*v a x*v j x ∂P) = (C a j)^2
      have E (x : X) : u a*v a x*v j x = u a*(v a x*v j x) := mul_assoc _ _ _
      simp_rw [E]
      rw [integral_const_mul]
      simp [C,u,pow_two]
    have K := cg_protocol_covariance_CS P (f2 u) (h2 j)
    rw [Hc,variance_of_integral_eq_zero (f2 u).aemeasurable (f0 u),
      variance_of_integral_eq_zero (h2 j).aemeasurable (hc j)] at K
    have A : (∫ x,(F u x)^2 ∂P) ≤ B^2*s := hQ u
    have Hjj : (∫ x,(v j x)^2 ∂P) = C j j := by simp [C,pow_two]
    rw [Hjj] at K
    have H1 := K.trans (mul_le_mul_of_nonneg_right A (hnn j))
    have H2 := H1.trans (mul_le_mul_of_nonneg_left (Lj j) (show 0 ≤ B^2*s by positivity))
    change s ≤ B^4
    rcases eq_or_lt_of_le hs0 with hh|hh
    · rw [← hh]
      positivity
    · apply (le_of_mul_le_mul_right _ hh)
      nlinarith only [H2]
  change (∑ a,∑ b,(C a b)^2) ≤ _
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => H j)).trans_eq (by simp)

end CondGeoVerif

end CGSource47

-- CGUStatisticTail
section CGSource48

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace CondGeoVerif

theorem cg_protocol_ustat_variance_budget {B t d n m q f : ℝ}
    (ht : 0 < t) (hd : 1 ≤ d) (hn : 2 ≤ n) (hm : 0 ≤ m)
    (hQ : q ≤ B^2*m) (hF : f ≤ d*B^4)
    (hbudget : 512*B^2*Real.sqrt d/t^2 ≤ n) :
    4*q/n+2*f/(n*(n-1)) ≤ 4*(m*t^2/512) + 4*(t^2/512)^2 := by
  have n0 : 0 < n := by linarith
  have n1 : 0 < n-1 := by linarith
  have d0 : 0 ≤ d := by linarith
  have hs : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd
  have H := (div_le_iff₀ (sq_pos_of_pos ht)).mp hbudget
  have H' : B^2*Real.sqrt d/n ≤ t^2/512 := by
    apply (div_le_iff₀ n0).mpr
    linarith only [H]
  have HB : B^2/n ≤ t^2/512 := by
    apply le_trans ?_ H'
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left hs (sq_nonneg B)) n0.le
  have HQ : 4*q/n ≤ 4*(m*t^2/512) := by
    calc
      _ ≤ 4*(B^2*m)/n := div_le_div_of_nonneg_right (by linarith only [hQ]) n0.le
      _ = 4*m*(B^2/n) := by ring
      _ ≤ 4*m*(t^2/512) := mul_le_mul_of_nonneg_left HB (by positivity)
      _ = _ := by ring
  have hs2 := pow_le_pow_left₀ (show 0 ≤ B^2*Real.sqrt d/n by positivity) H' 2
  have hs3 : d*B^4/n^2 ≤ (t^2/512)^2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt d0] at hs2
    have H4 : (B^2)^2 = B^4 := by ring
    rw [H4,mul_comm (B^4) d] at hs2
    exact hs2
  have HD : n^2/2 ≤ n*(n-1) := by
    have H := mul_le_mul_of_nonneg_left (show n/2 ≤ n-1 by linarith) n0.le
    nlinarith only [H]
  have HF : 2*f/(n*(n-1)) ≤ 4*(t^2/512)^2 := by
    calc
      _ ≤ 2*(d*B^4)/(n*(n-1)) :=
        div_le_div_of_nonneg_right (by linarith only [hF]) (by positivity)
      _ ≤ 2*(d*B^4)/(n^2/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) HD
      _ = 4*(d*B^4/n^2) := by ring
      _ ≤ _ := by linarith only [hs3]
  linarith only [HQ,HF]

theorem cg_protocol_norm_test_tail_from_var {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : MemLp U 2 P)
    {t m : ℝ} (ht : 0 < t) (hm0 : 0 ≤ m) (hm : (∫ x,U x ∂P) = m)
    (hvar : Var[U;P] ≤ 4*(m*t^2/512)+4*(t^2/512)^2) :
    (m ≤ t^2 / 16 → P {x | t^2 / 2 < U x} ≤ ENNReal.ofReal (1/16)) ∧
    (t^2 < m → P {x | U x ≤ t^2 / 2} ≤ ENNReal.ofReal (1/16)) := by
  let T := t^2
  have hT : 0 < T := sq_pos_of_pos ht
  change Var[U;P] ≤ 4*(m*T/512)+4*(T/512)^2 at hvar
  change (m ≤ T / 16 → P {x | T / 2 < U x} ≤ _) ∧ (T < m → P {x | U x ≤ T / 2} ≤ _)
  constructor
  · intro hn
    let d := (7/16:ℝ)*T
    have hd : 0 < d := by dsimp [d]; positivity
    have hs : {x | T/2 < U x} ⊆ {x | d ≤ |U x-m|} := by
      intro x hx
      have hh : T/2 < U x := hx
      exact (show d ≤ U x-m by dsimp [d]; linarith).trans (le_abs_self _)
    have H := meas_ge_le_variance_div_sq hU hd
    rw [hm] at H
    have hV : Var[U;P] / d^2 ≤ 1/16 := by
      apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
      have h := mul_le_mul_of_nonneg_right hn hT.le
      change Var[U; P] ≤ (1/16:ℝ)*((7/16:ℝ)*T)^2
      nlinarith only [hvar,h,sq_nonneg T]
    exact (measure_mono hs).trans (H.trans (ENNReal.ofReal_le_ofReal hV))
  · intro hA
    let d := m/2
    have hd : 0 < d := by dsimp [d]; linarith
    have hs : {x | U x ≤ T/2} ⊆ {x | d ≤ |U x-m|} := by
      intro x hx
      have hh : U x ≤ T/2 := hx
      exact (show d ≤ -(U x-m) by dsimp [d]; linarith).trans (neg_le_abs _)
    have H := meas_ge_le_variance_div_sq hU hd
    rw [hm] at H
    have hV : Var[U; P] / d^2 ≤ 1/16 := by
      apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
      have h := mul_le_mul_of_nonneg_left hA.le hm0
      have h' := pow_le_pow_left₀ hT.le hA.le 2
      change Var[U; P] ≤ (1/16:ℝ)*(m/2)^2
      nlinarith only [hvar,h,h',sq_nonneg m]
    exact (measure_mono hs).trans (H.trans (ENNReal.ofReal_le_ofReal hV))

end CondGeoVerif

end CGSource48

-- CGUStatisticEuclidean
section CGSource49

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Matrix

namespace CondGeoVerif

theorem cg_protocol_vec_tar_coords {d : ℕ} (P : Measure (Vec d)) [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) (i : Fin d) : MemLp (fun w : Vec d => w i) 2 P ∧
    (∫ w : Vec d,w i ∂P) = (∫ w : Vec d,w ∂P) i := by
  let L : Vec d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  exact ⟨L.comp_memLp' h2,L.integral_comp_comm (h2.integrable (by norm_num))⟩

theorem cg_protocol_Ustat_inner_eq {d n : ℕ} (W : Fin n → Vec d) :
    cgUStatistic (fun a (w : Vec d) => w a) n W =
      (1/((n:ℝ)*((n:ℝ)-1)))*∑ i,∑ j, if i=j then 0 else ⟪W i,W j⟫ := by
  unfold cgUStatistic cgOffDiagKernelSum
  rw [cg_protocol_offdiag_as_ite]
  simp [cgPairKernel,PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem cg_protocol_cov_sq_trace {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (hs : ∀ a b, C a b = C b a) :
    (C*C).trace = ∑ a,∑ b,(C a b)^2 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← hs a b,pow_two]

set_option maxHeartbeats 850000 in
theorem cg_protocol_norm_vector_cov_controls {d : ℕ} (P : Measure (Vec d))
    [IsProbabilityMeasure P] (h2 : MemLp id 2 P) (B : ℝ)
    (hcov : ∀ v : Vec d,
      (∫ w,⟪v,w-(∫ x, x ∂P)⟫^2 ∂P) ≤ B^2*‖v‖^2) :
    let m := ∫ w : Vec d,w ∂P
    let C : Matrix (Fin d) (Fin d) ℝ := fun a b => ∫ w,(w a-m a)*(w b-m b) ∂P
    (∑ a,∑ b,m a*C a b*m b) ≤ B^2*‖m‖^2 ∧
    (C*C).trace ≤ (d:ℝ)*B^4 := by
  intro m C
  let v (a : Fin d) (w : Vec d) := w a-m a
  have H (a : Fin d) := cg_protocol_vec_tar_coords P h2 a
  have hv (a : Fin d) : MemLp (v a) 2 P := (H a).1.sub (memLp_const (m a))
  have hc (a : Fin d) : (∫ w,v a w ∂P) = 0 := by
    unfold v
    rw [integral_sub ((H a).1.integrable (by norm_num)) (integrable_const (m a))]
    simp only [integral_const,probReal_univ,one_smul]
    exact sub_eq_zero.mpr (H a).2
  have Hinner (u w : Vec d) : ⟪u,w-m⟫ = ∑ a,u a*v a w := by
    simp [v,PiLp.inner_apply,Real.inner_apply,mul_comm]
  have Hq (u : Fin d → ℝ) : (∫ w,(∑ a,u a*v a w)^2 ∂P) ≤ B^2*∑ a,(u a)^2 := by
    let u' : Vec d := WithLp.toLp 2 u
    have H' : (∫ w,⟪u',w-m⟫^2 ∂P) ≤ B^2*‖u'‖^2 := hcov u'
    simp_rw [Hinner] at H'
    rw [EuclideanSpace.real_norm_sq_eq] at H'
    exact H'
  have Hm : (∫ w,(∑ a,m a*v a w)^2 ∂P) = ∑ a,∑ b,m a*m b*C a b :=
    cg_protocol_inner_center_sq P v hv (fun a => m a)
  constructor
  · have H' := hcov m
    rw [show (∫ w : Vec d,w ∂P) = m from rfl] at H'
    simp_rw [Hinner] at H'
    rw [Hm] at H'
    apply le_trans (b:=∑ a,∑ b,m a*m b*C a b) _ H'
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · have hs (a b : Fin d) : C a b = C b a := by
      unfold C
      apply integral_congr_ae
      filter_upwards [] with x
      exact mul_comm _ _
    rw [cg_protocol_cov_sq_trace C hs]
    simpa [C,v] using cg_protocol_centered_cov_frob_bound P v hv hc Hq

end CondGeoVerif

end CGSource49
open MeasureTheory ProbabilityTheory Set CondGeoVerif
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000 in
theorem solution {p : ℕ} (hp : 1 ≤ p) {B t : ℝ} (hB : 0 < B) (ht : 0 < t)
    (ν : ProbabilityMeasure (Vec p)) (h2 : MemLp id 2 (ν : Measure (Vec p)))
    (hcov : ∀ v : Vec p,
      ∫ w, (inner ℝ v (w - ∫ w', w' ∂(ν : Measure (Vec p)))) ^ 2 ∂(ν : Measure (Vec p)) ≤
        B ^ 2 * ‖v‖ ^ 2)
    (n : ℕ) (hn : 2 ≤ n) :
    let μ : Vec p := ∫ w, w ∂(ν : Measure (Vec p))
    let Cov : Matrix (Fin p) (Fin p) ℝ := fun a b => ∫ w, (w a - μ a) * (w b - μ b) ∂(ν : Measure (Vec p))
    let U : (Fin n → Vec p) → ℝ := fun W =>
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ i, ∑ j, if i = j then 0 else inner ℝ (W i) (W j)
    let πn : Measure (Fin n → Vec p) := Measure.pi (fun _ : Fin n => (ν : Measure (Vec p)))
    (∫ W, U W ∂πn = ‖μ‖ ^ 2) ∧
    (∫ W, (U W - ‖μ‖ ^ 2) ^ 2 ∂πn =
      4 * (∑ a, ∑ b, μ a * Cov a b * μ b) / n + 2 * (Cov * Cov).trace / ((n : ℝ) * ((n : ℝ) - 1))) ∧
    (512 * B ^ 2 * Real.sqrt p / t ^ 2 ≤ n →
      (‖μ‖ ≤ t / 4 → πn {W | t ^ 2 / 2 < U W} ≤ ENNReal.ofReal (1 / 16)) ∧
      (t < ‖μ‖ → πn {W | U W ≤ t ^ 2 / 2} ≤ ENNReal.ofReal (1 / 16))) := by
  intro μ Cov U πn
  let P := (ν : Measure (Vec p))
  let v (a : Fin p) (x : Vec p) : ℝ := x a
  have hvc (a : Fin p) := cg_protocol_vec_tar_coords P h2 a
  have hv (a : Fin p) : Measurable (v a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) a).measurable
  obtain ⟨hU0,hm0,hvar0⟩ := cg_protocol_ustat_exact_moments P v hv (fun a => (hvc a).1) n hn
  have hF : cgUStatistic v n = U := by
    funext w
    exact cg_protocol_Ustat_inner_eq w
  rw [hF] at hU0 hm0 hvar0
  have hmean (a : Fin p) : (∫ w,v a w ∂P) = μ a := (hvc a).2
  simp_rw [hmean] at hm0 hvar0
  have hQprod (a b : Fin p) : (∫ w,(v a w-μ a)*(v b w-μ b) ∂P) = Cov a b := rfl
  simp_rw [hQprod] at hvar0
  rw [← EuclideanSpace.real_norm_sq_eq] at hm0 hvar0
  refine ⟨hm0,?_,?_⟩
  · have Hq : (∑ a,∑ b, μ a*μ b*Cov a b) = ∑ a,∑ b,μ a*Cov a b*μ b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    have Hs (a b : Fin p) : Cov a b = Cov b a := by
      unfold Cov
      apply integral_congr_ae
      filter_upwards [] with w
      exact mul_comm _ _
    rw [Hq,← cg_protocol_cov_sq_trace Cov Hs] at hvar0
    exact hvar0
  · intro hnB
    have hC := cg_protocol_norm_vector_cov_controls P h2 B hcov
    have Hs (a b : Fin p) : Cov a b = Cov b a := by
      unfold Cov
      apply integral_congr_ae
      filter_upwards [] with w
      exact mul_comm _ _
    have Hq : (∑ a,∑ b, μ a*μ b*Cov a b) = ∑ a,∑ b,μ a*Cov a b*μ b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [Hq,← cg_protocol_cov_sq_trace Cov Hs] at hvar0
    have hV : Var[U;πn] ≤ 4*(‖μ‖^2*t^2/512)+4*(t^2/512)^2 := by
      have hU : MemLp U 2 πn := hU0
      rw [variance_eq_integral hU.aemeasurable,hm0,hvar0]
      exact cg_protocol_ustat_variance_budget ht (by exact_mod_cast hp)
        (by exact_mod_cast hn) (sq_nonneg ‖μ‖) hC.1 hC.2 hnB
    have H := cg_protocol_norm_test_tail_from_var πn hU0 ht (sq_nonneg ‖μ‖) hm0 hV
    refine ⟨fun h => H.1 ?_,fun h => H.2 ?_⟩
    · have h' := pow_le_pow_left₀ (norm_nonneg μ) h 2
      nlinarith only [h']
    · exact pow_lt_pow_left₀ h ht.le (by decide : 2 ≠ 0)
#print axioms solution
