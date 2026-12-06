-- Prove2me | solution 1 for LeblSCV.Dolbeault.cousin_I_polydisc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:10:16.990696+00:00
-- url     : https://prove2.me/submissions/7ebc5408-d9b4-4e9f-b657-1292130395bf

import Mathlib
import Definitions.hex_f5.hex_dd.Def_LeblSCV_Dolbeault_IsPossiblyUnboundedPolydisc
import Definitions.hex_5c.hex_ec.Def_LeblSCV_Dolbeault_IsCousinISolvable
import Theorems.hex_57.hex_ba.Thm_LeblSCV_Dolbeault_smooth_cousin_I
import Theorems.hex_b2.hex_e4.Thm_LeblSCV_Holomorphic_holomorphic_contDiff_and_wirtinger_holomorphic
import Theorems.hex_e4.hex_52.Thm_LeblSCV_Dolbeault_dolbeault_polydisc
open Set Filter Topology Metric
private lemma hol_of_diff {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U) {h : (Fin n → ℂ) → ℂ} (hd : DifferentiableOn ℂ h U) : LeblSCV.Holomorphic.IsHolomorphicOn h U := by
  classical
  constructor
  · intro p hp; have ct := (hd.differentiableAt (ho.mem_nhds hp)).continuousAt.norm
    let N := {z | ‖h z‖ < ‖h p‖ + 1}; refine ⟨N,ct (Iio_mem_nhds (by linarith)),‖h p‖+1,fun z hz => hz.1.le⟩
  · intro z hz k
    have d : Differentiable ℂ (fun ξ : ℂ => Function.update z k (z k + ξ)) := by
      apply differentiable_pi.mpr; intro j; by_cases eq : j=k <;> simp [Function.update,eq] <;> fun_prop
    apply DifferentiableAt.comp (x := (0:ℂ)) _ (d _); simpa using hd.differentiableAt (ho.mem_nhds hz)

namespace CousinConstruction
section Part0

set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open Complex (I)
namespace HartogsGlue

variable {n : ℕ}
theorem hasDerivAt_update_line (z : Fin n → ℂ) (k : Fin n) (v : ℂ) :
    HasDerivAt (fun t : ℝ => Function.update z k (z k + (t : ℂ) * v)) (Pi.single k v) 0 := by
  rw [hasDerivAt_pi]
  intro j
  by_cases h : j = k
  · subst h
    simp only [Function.update_self, Pi.single_eq_same]
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add (z j)
    simpa using this
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]
    exact hasDerivAt_const _ _

theorem deriv_line_eq (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (k : Fin n) (v : ℂ)
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (Function.update z k (z k + (t : ℂ) * v))) 0 =
      fderiv ℝ f z (Pi.single k v) := by
  have hz : Function.update z k (z k + ((0 : ℝ) : ℂ) * v) = z := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f z) (Function.update z k (z k + ((0 : ℝ) : ℂ) * v)) := by
    rw [hz]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_line z k v)).deriv

/-- `∂f/∂z̄_k` in terms of the real Fréchet derivative. -/
theorem wirtingerBar_eq_fderiv {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (hf : DifferentiableAt ℝ f z) :
    LeblSCV.Shared.wirtingerBar k f z = (1 / 2 : ℂ) *
      (fderiv ℝ f z (Pi.single k 1) + Complex.I * fderiv ℝ f z (Pi.single k Complex.I)) := by
  have h1 := deriv_line_eq f z k 1 hf
  have h2 := deriv_line_eq f z k Complex.I hf
  simp only [mul_one] at h1
  simp only [LeblSCV.Shared.wirtingerBar]
  rw [h1, h2]

theorem single_I_eq (k : Fin n) :
    (Pi.single k Complex.I : Fin n → ℂ) = Complex.I • (Pi.single k 1 : Fin n → ℂ) := by
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

/-- Holomorphic functions satisfy `∂f/∂z̄_k = 0`. -/
theorem wirtingerBar_eq_zero_of_differentiableAt {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (k : Fin n) : LeblSCV.Shared.wirtingerBar k f z = 0 := by
  rw [wirtingerBar_eq_fderiv k (hf.restrictScalars ℝ), hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [single_I_eq k, map_smul, smul_eq_mul]
  linear_combination ((1 / 2 : ℂ) * fderiv ℂ f z (Pi.single k 1)) * Complex.I_sq

/-- G4 (Cauchy-Riemann): real differentiable with all `∂f/∂z̄_k = 0` implies complex differentiable. -/
theorem differentiableAt_of_wirtingerBar_eq_zero {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (h : ∀ k, LeblSCV.Shared.wirtingerBar k f z = 0) :
    DifferentiableAt ℂ f z := by
  set L := fderiv ℝ f z with hL
  have hI : ∀ k, L (Pi.single k Complex.I) = Complex.I * L (Pi.single k 1) := by
    intro k
    have h0 := h k
    rw [wirtingerBar_eq_fderiv k hf] at h0
    have h2 : L (Pi.single k 1) + Complex.I * L (Pi.single k Complex.I) = 0 := by
      rcases mul_eq_zero.1 h0 with h3 | h3
      · norm_num at h3
      · exact h3
    linear_combination (-Complex.I) * h2 + (L (Pi.single k Complex.I)) * Complex.I_sq
  have hsingle : ∀ k (w : ℂ), L (Pi.single k w) = w * L (Pi.single k 1) := by
    intro k w
    have hw : (Pi.single k w : Fin n → ℂ) =
        w.re • (Pi.single k 1 : Fin n → ℂ) + w.im • (Pi.single k Complex.I : Fin n → ℂ) := by
      ext j
      by_cases hj : j = k
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
        exact (Complex.re_add_im w).symm
      · simp [Pi.single_eq_of_ne hj]
    rw [hw, map_add, map_smul, map_smul, hI k, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im w]
    ring
  let L' : (Fin n → ℂ) →L[ℂ] ℂ := ∑ k, (L (Pi.single k 1)) • ContinuousLinearMap.proj k
  have hLL : L'.restrictScalars ℝ = L := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.coe_restrictScalars']
    conv_rhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, Finset.sum_congr rfl fun k _ => hsingle k (v k)]
    simp [L']
    all_goals (refine Finset.sum_congr rfl fun k _ => ?_; ring)
  exact (hasFDerivAt_of_restrictScalars (𝕜 := ℝ) hf.hasFDerivAt hLL).differentiableAt

theorem wirtingerBar_sub {h₁ h₂ : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (h1 : DifferentiableAt ℝ h₁ z) (h2 : DifferentiableAt ℝ h₂ z) :
    LeblSCV.Shared.wirtingerBar k (fun w => h₁ w - h₂ w) z =
      LeblSCV.Shared.wirtingerBar k h₁ z - LeblSCV.Shared.wirtingerBar k h₂ z := by
  have hd : DifferentiableAt ℝ (fun w => h₁ w - h₂ w) z := h1.sub h2
  have hfd : fderiv ℝ (fun w => h₁ w - h₂ w) z = fderiv ℝ h₁ z - fderiv ℝ h₂ z :=
    (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
  rw [wirtingerBar_eq_fderiv k hd, wirtingerBar_eq_fderiv k h1,
    wirtingerBar_eq_fderiv k h2, hfd]
  simp only [sub_apply]
  ring


end HartogsGlue
end Part0
section Part1

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Complex (I)

namespace DolbForms

open LeblSCV.Shared LeblSCV.Dolbeault HartogsGlue

variable {n : ℕ}

/-- Locality of `∂/∂z̄_k`. -/
theorem wb_congr {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n) (h : f =ᶠ[𝓝 z] g) :
    wirtingerBar k f z = wirtingerBar k g z := by
  have hc : ∀ v : ℂ, Tendsto (fun t : ℝ => Function.update z k (z k + (t : ℂ) * v)) (𝓝 0) (𝓝 z) := by
    intro v
    have hcont : Continuous (fun t : ℝ => Function.update z k (z k + (t : ℂ) * v)) := by
      apply continuous_pi
      intro j
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne hj]; exact continuous_const
    simpa using hcont.tendsto 0
  have e1 : (fun t : ℝ => f (Function.update z k (z k + (t : ℂ)))) =ᶠ[𝓝 0]
      (fun t : ℝ => g (Function.update z k (z k + (t : ℂ)))) := by
    filter_upwards [(hc 1).eventually h] with t ht
    simpa using ht
  have e2 : (fun t : ℝ => f (Function.update z k (z k + (t : ℂ) * I))) =ᶠ[𝓝 0]
      (fun t : ℝ => g (Function.update z k (z k + (t : ℂ) * I))) := (hc I).eventually h
  simp only [wirtingerBar]
  rw [e1.deriv_eq, e2.deriv_eq]

theorem wb_zero_of_eventually {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (h : f =ᶠ[𝓝 z] fun _ => 0) : wirtingerBar k f z = 0 := by
  rw [wb_congr k h]; simp [wirtingerBar]

theorem wb_const (k : Fin n) (c : ℂ) (z : Fin n → ℂ) : wirtingerBar k (fun _ => c) z = 0 := by
  simp [wirtingerBar]
theorem wb_add {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerBar k (fun w => f w + g w) z = wirtingerBar k f z + wirtingerBar k g z := by
  have hd : DifferentiableAt ℝ (fun w => f w + g w) z := hf.add hg
  rw [wirtingerBar_eq_fderiv k hd, wirtingerBar_eq_fderiv k hf,
    wirtingerBar_eq_fderiv k hg, fderiv_fun_add hf hg]
  simp only [ContinuousLinearMap.add_apply]
  ring

theorem wb_sub {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerBar k (fun w => f w - g w) z = wirtingerBar k f z - wirtingerBar k g z :=
  wirtingerBar_sub k hf hg

theorem wb_const_mul {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n) (c : ℂ)
    (hf : DifferentiableAt ℝ f z) :
    wirtingerBar k (fun w => c * f w) z = c * wirtingerBar k f z := by
  have hd : DifferentiableAt ℝ (fun w => c * f w) z := hf.const_mul c
  rw [wirtingerBar_eq_fderiv k hd, wirtingerBar_eq_fderiv k hf,
    (hf.hasFDerivAt.const_mul c).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem wb_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (k : Fin n)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    wirtingerBar k (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, wirtingerBar k (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wirtingerBar]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, DifferentiableAt ℝ (F i) z := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsd : DifferentiableAt ℝ (fun w => ∑ i ∈ s, F i w) z := by
      have := DifferentiableAt.fun_sum (u := s) (A := F) hs
      exact this
    simp only [Finset.sum_insert ha]
    rw [wb_add k (hF a (Finset.mem_insert_self a s)) hsd, ih hs]

/-- On an open set where `f` is differentiable, `∂f/∂z̄_k` is given by the Fréchet derivative. -/
theorem wb_eventually_eq {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℝ f U) (k : Fin n) {z : Fin n → ℂ} (hz : z ∈ U) :
    wirtingerBar k f =ᶠ[𝓝 z] fun y => (1 / 2 : ℂ) *
      (fderiv ℝ f y (Pi.single k 1) + I * fderiv ℝ f y (Pi.single k I)) := by
  filter_upwards [hU.mem_nhds hz] with y hy
  exact wirtingerBar_eq_fderiv k (hf.differentiableAt (hU.mem_nhds hy))

theorem wb_contDiffOn {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (k : Fin n) : ContDiffOn ℝ ∞ (wirtingerBar k f) U := by
  have hd : DifferentiableOn ℝ f U := hf.differentiableOn (by simp)
  have hfd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun y => (1 / 2 : ℂ) *
      (fderiv ℝ f y (Pi.single k 1) + I * fderiv ℝ f y (Pi.single k I))) U := by
    apply contDiffOn_const.mul
    exact (hfd.clm_apply contDiffOn_const).add (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const))
  intro z hz
  exact (h2 z hz).congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
    (wb_eventually_eq hU hd k hz)) (wirtingerBar_eq_fderiv k (hd.differentiableAt (hU.mem_nhds hz)))

theorem wb_comm {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (j k : Fin n) {z : Fin n → ℂ} (hz : z ∈ U) :
    wirtingerBar j (wirtingerBar k f) z = wirtingerBar k (wirtingerBar j f) z := by
  have hd : DifferentiableOn ℝ f U := hf.differentiableOn (by simp)
  have hfd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by simp)
  have hfdd : DifferentiableAt ℝ (fun y => fderiv ℝ f y) z :=
    (hfd.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hsymm : IsSymmSndFDerivAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have key : ∀ a : Fin n, ∀ v : Fin n → ℂ,
      wirtingerBar a (fun y => fderiv ℝ f y v) z = (1 / 2 : ℂ) *
        (fderiv ℝ (fderiv ℝ f) z (Pi.single a 1) v +
          I * fderiv ℝ (fderiv ℝ f) z (Pi.single a I) v) := by
    intro a v
    have hdv : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z :=
      hfdd.clm_apply (differentiableAt_const v)
    rw [wirtingerBar_eq_fderiv a hdv, fderiv_clm_apply hfdd (differentiableAt_const v)]
    simp
  have e : ∀ a b : Fin n, wirtingerBar a (wirtingerBar b f) z =
      (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) z (Pi.single a 1) (Pi.single b 1) +
          I * fderiv ℝ (fderiv ℝ f) z (Pi.single a I) (Pi.single b 1)) +
        I * ((1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) z (Pi.single a 1) (Pi.single b I) +
          I * fderiv ℝ (fderiv ℝ f) z (Pi.single a I) (Pi.single b I)))) := by
    intro a b
    rw [wb_congr a (wb_eventually_eq hU hd b hz)]
    have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single b 1)) z :=
      hfdd.clm_apply (differentiableAt_const _)
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single b I)) z :=
      hfdd.clm_apply (differentiableAt_const _)
    have h3 := wb_const_mul (f := fun y => fderiv ℝ f y (Pi.single b 1) +
      I * fderiv ℝ f y (Pi.single b I)) a (1 / 2 : ℂ) (hd1.add (hd2.const_mul I))
    have h4 := wb_add (f := fun y => fderiv ℝ f y (Pi.single b 1))
      (g := fun y => I * fderiv ℝ f y (Pi.single b I)) a hd1 (hd2.const_mul I)
    have h5 := wb_const_mul (f := fun y => fderiv ℝ f y (Pi.single b I)) a I hd2
    rw [h3, h4, h5, key, key]
  rw [e, e, hsymm (Pi.single j 1) (Pi.single k 1), hsymm (Pi.single j I) (Pi.single k 1),
    hsymm (Pi.single j 1) (Pi.single k I), hsymm (Pi.single j I) (Pi.single k I)]
  ring


/-! ### `∂̄` on forms -/

/-- The sign in the definition of `dbar`. -/
noncomputable abbrev sgn (A C : Finset (Fin n)) (k : Fin n) : ℂ :=
  (-1 : ℂ) ^ (A.card + (C.filter (fun j => j < k)).card)

theorem dbar_apply (η : FormCoeffs n) (A C : Finset (Fin n)) (z : Fin n → ℂ) :
    dbar η A C z = ∑ k ∈ C, sgn A C k * wirtingerBar k (η A (C.erase k)) z := rfl

theorem dbar_contDiffOn {U : Set (Fin n → ℂ)} (hU : IsOpen U) {η : FormCoeffs n}
    (hη : ∀ A B, ContDiffOn ℝ ∞ (η A B) U) (A C : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (dbar η A C) U := by
  have : dbar η A C = fun z => ∑ k ∈ C, sgn A C k * wirtingerBar k (η A (C.erase k)) z := rfl
  rw [this]
  exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (wb_contDiffOn hU (hη _ _) k)

theorem dbar_congr {η η' : FormCoeffs n} {z : Fin n → ℂ}
    (h : ∀ A B, η A B =ᶠ[𝓝 z] η' A B) (A C : Finset (Fin n)) : dbar η A C z = dbar η' A C z := by
  simp only [dbar_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [wb_congr k (h _ _)]

theorem dbar_congr_on {η η' : FormCoeffs n} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (h : ∀ A B, ∀ y ∈ U, η A B y = η' A B y) {z : Fin n → ℂ} (hz : z ∈ U) (A C : Finset (Fin n)) :
    dbar η A C z = dbar η' A C z :=
  dbar_congr (fun A B => Filter.eventuallyEq_of_mem (hU.mem_nhds hz) (h A B)) A C

theorem dbar_zero_of_eventually {η : FormCoeffs n} {z : Fin n → ℂ}
    (h : ∀ A B, η A B =ᶠ[𝓝 z] fun _ => 0) (A C : Finset (Fin n)) : dbar η A C z = 0 := by
  simp only [dbar_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [wb_zero_of_eventually k (h _ _), mul_zero]

theorem dbar_sub {η η' : FormCoeffs n} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hη : ∀ A B, ContDiffOn ℝ ∞ (η A B) U) (hη' : ∀ A B, ContDiffOn ℝ ∞ (η' A B) U)
    {z : Fin n → ℂ} (hz : z ∈ U) (A C : Finset (Fin n)) :
    dbar (fun A B y => η A B y - η' A B y) A C z = dbar η A C z - dbar η' A C z := by
  simp only [dbar_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wb_sub k (((hη _ _).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))
    (((hη' _ _).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))]
  ring

theorem dbar_add {η η' : FormCoeffs n} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hη : ∀ A B, ContDiffOn ℝ ∞ (η A B) U) (hη' : ∀ A B, ContDiffOn ℝ ∞ (η' A B) U)
    {z : Fin n → ℂ} (hz : z ∈ U) (A C : Finset (Fin n)) :
    dbar (fun A B y => η A B y + η' A B y) A C z = dbar η A C z + dbar η' A C z := by
  simp only [dbar_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wb_add k (((hη _ _).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))
    (((hη' _ _).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))]
  ring

/-- `∂̄` maps smooth `(p, q)`-forms to smooth `(p, q + 1)`-forms. -/
theorem isSmoothForm_dbar {U : Set (Fin n → ℂ)} (hU : IsOpen U) {p q : ℕ} {om : FormCoeffs n}
    (hω : IsSmoothForm U p q om) : IsSmoothForm U p (q + 1) (dbar om) := by
  refine ⟨dbar_contDiffOn hU hω.1, fun A C hAC z hz => ?_⟩
  simp only [dbar_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hz0 : om A (C.erase k) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hz] with y hy
    apply hω.2 A (C.erase k) _ y hy
    rcases hAC with h | h
    · exact Or.inl h
    · right
      rw [Finset.card_erase_of_mem hk]
      have := Finset.card_pos.2 ⟨k, hk⟩
      omega
  rw [wb_zero_of_eventually k hz0, mul_zero]

theorem filter_erase_lt_of_gt {C : Finset (Fin n)} {j k : Fin n} (hjk : j < k) :
    (C.erase k).filter (fun i => i < j) = C.filter (fun i => i < j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => by subst h; exact absurd (h2.trans hjk) (lt_irrefl _), h1⟩, h2⟩

theorem card_filter_erase_lt {C : Finset (Fin n)} {j k : Fin n} (hj : j ∈ C) (hjk : j < k) :
    ((C.erase j).filter (fun i => i < k)).card + 1 = (C.filter (fun i => i < k)).card := by
  have : (C.erase j).filter (fun i => i < k) = (C.filter (fun i => i < k)).erase j := by
    ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [this, Finset.card_erase_add_one]
  simp [hj, hjk]

theorem sgn_antisymm {A C : Finset (Fin n)} {j k : Fin n} (hj : j ∈ C) (hk : k ∈ C) (hjk : j ≠ k) :
    sgn A C k * sgn A (C.erase k) j = -(sgn A C j * sgn A (C.erase j) k) := by
  have key : ∀ j k : Fin n, j ∈ C → j < k →
      sgn A C k * sgn A (C.erase k) j = -(sgn A C j * sgn A (C.erase j) k) := by
    intro j k hj hjk
    simp only [sgn, ← pow_add]
    rw [filter_erase_lt_of_gt hjk, ← card_filter_erase_lt hj hjk]
    have : A.card + (((C.erase j).filter (fun i => i < k)).card + 1) +
        (A.card + (C.filter (fun i => i < j)).card) =
        (A.card + (C.filter (fun i => i < j)).card +
          (A.card + ((C.erase j).filter (fun i => i < k)).card)) + 1 := by ring
    rw [this, pow_succ]
    ring
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k hj h
  · rw [key k j hk h]; ring

/-- `∂̄ ∘ ∂̄ = 0` on smooth forms. -/
theorem dbar_dbar {U : Set (Fin n → ℂ)} (hU : IsOpen U) {η : FormCoeffs n}
    (hη : ∀ A B, ContDiffOn ℝ ∞ (η A B) U) {z : Fin n → ℂ} (hz : z ∈ U) (A C : Finset (Fin n)) :
    dbar (dbar η) A C z = 0 := by
  have hdiff : ∀ B k, DifferentiableAt ℝ (wirtingerBar k (η A B)) z := fun B k =>
    ((wb_contDiffOn hU (hη A B) k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  set F : Fin n → Fin n → ℂ := fun k j => sgn A C k * sgn A (C.erase k) j *
    wirtingerBar k (wirtingerBar j (η A ((C.erase k).erase j))) z with hF
  have hexp : dbar (dbar η) A C z = ∑ k ∈ C, ∑ j ∈ C.erase k, F k j := by
    simp only [dbar_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := wb_sum (C.erase k) (F := fun j y => sgn A (C.erase k) j *
      wirtingerBar j (η A ((C.erase k).erase j)) y) k
      (fun j _ => (hdiff _ j).const_mul _)
    rw [show dbar η A (C.erase k) = (fun y => ∑ j ∈ C.erase k, sgn A (C.erase k) j *
      wirtingerBar j (η A ((C.erase k).erase j)) y) from rfl]
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wb_const_mul k _ (hdiff _ j), hF]
    ring
  have hanti : ∀ k ∈ C, ∀ j ∈ C.erase k, F k j = -F j k := by
    intro k hk j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hjC : j ∈ C := Finset.mem_of_mem_erase hj
    simp only [hF]
    rw [Finset.erase_right_comm, wb_comm hU (hη A _) k j hz, sgn_antisymm hjC hk hjk]
    ring
  have hswap : ∑ k ∈ C, ∑ j ∈ C.erase k, F k j = ∑ j ∈ C, ∑ k ∈ C.erase j, F k j := by
    apply Finset.sum_comm'
    intro k j
    simp only [Finset.mem_erase]
    tauto
  have hneg : ∑ k ∈ C, ∑ j ∈ C.erase k, F k j = -∑ k ∈ C, ∑ j ∈ C.erase k, F k j := by
    conv_lhs => rw [hswap]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hanti j hj k hk, neg_neg]
  rw [hexp]
  have h2 : (2 : ℂ) * ∑ k ∈ C, ∑ j ∈ C.erase k, F k j = 0 := by
    rw [two_mul]; nth_rewrite 2 [hneg]; ring
  simpa using h2

end DolbForms
end Part1
end CousinConstruction
open LeblSCV.Dolbeault LeblSCV.Shared CousinConstruction.HartogsGlue CousinConstruction.DolbForms Set Filter Topology
open scoped ContDiff
private def scalarForm {n : ℕ} (f : (Fin n → ℂ) → ℂ) : FormCoeffs n := fun A B => if A = ∅ ∧ B = ∅ then f else 0
private lemma scalar_smooth {n : ℕ} {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} (h : ContDiffOn ℝ ∞ f U) : IsSmoothForm U 0 0 (scalarForm f) := by
  constructor
  · intro A B; unfold scalarForm; split <;> first | exact h | exact contDiffOn_const
  · intro A B h z _; unfold scalarForm; split <;> simp_all
private lemma scalar_single {n : ℕ} (f : (Fin n → ℂ) → ℂ) (k : Fin n) (z : Fin n → ℂ) : dbar (scalarForm f) ∅ {k} z = wirtingerBar k f z := by simp [dbar,scalarForm,Finset.filter_singleton]
private lemma cousin_vanish {n : ℕ} (U : Set (Fin n → ℂ)) (van : DolbeaultVanishes U 0 1) : IsCousinISolvable U := by
  classical
  intro I V h data; obtain ⟨⟨ov,cov⟩,dh,coc⟩ := data
  have sub (i : I) : V i ⊆ U := cov ▸ subset_iUnion V i
  have op : IsOpen U := cov ▸ isOpen_iUnion ov
  obtain ⟨f,sf,eq⟩ := smooth_cousin_I U op V ⟨ov,cov⟩ h (fun i j => (LeblSCV.Holomorphic.holomorphic_contDiff_and_wirtinger_holomorphic ((ov i).inter (ov j)) (hol_of_diff ((ov i).inter (ov j)) (dh i j))).1) coc
  let form i := dbar (scalarForm (f i))
  have sm i : IsSmoothForm (V i) 0 1 (form i) := isSmoothForm_dbar (ov i) (scalar_smooth (sf i))
  have df i z (hz : z ∈ V i) := ((sf i).differentiableOn (by simp)).differentiableAt ((ov i).mem_nhds hz)
  have compat i j A B z (hz : z ∈ V i ∩ V j) : form i A B z = form j A B z := by
    by_cases ha : A.card = 0 ∧ B.card = 1
    · obtain ⟨a,b⟩ := ha; obtain rfl := Finset.card_eq_zero.mp a; obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp b
      rw [show form i ∅ {k} z = _ from scalar_single (f i) k z, show form j ∅ {k} z = _ from scalar_single (f j) k z]
      have e : h i j =ᶠ[𝓝 z] fun y => f i y - f j y := Filter.eventuallyEq_of_mem (((ov i).inter (ov j)).mem_nhds hz) (eq i j)
      have t := wb_congr k e; rw [wirtingerBar_sub k (df i z hz.1) (df j z hz.2),wirtingerBar_eq_zero_of_differentiableAt ((dh i j).differentiableAt (((ov i).inter (ov j)).mem_nhds hz)) k] at t; exact sub_eq_zero.mp t.symm
    · push_neg at ha; have bad : A.card ≠ 0 ∨ B.card ≠ 1 := by tauto
      rw [(sm i).2 _ _ bad _ hz.1,(sm j).2 _ _ bad _ hz.2]
  have existsi z (hz : z ∈ U) : ∃ i, z ∈ V i := Set.mem_iUnion.mp (cov.symm ▸ hz)
  let η : FormCoeffs n := fun A B z => if hz : z ∈ U then form (existsi z hz).choose A B z else 0
  have loc i A B z (hz : z ∈ V i) : η A B z = form i A B z := by
    simp only [η,dif_pos (sub i hz)]; exact compat _ _ _ _ _ ⟨(existsi z (sub i hz)).choose_spec,hz⟩
  have ev i A B z (hz : z ∈ V i) : η A B =ᶠ[𝓝 z] form i A B := Filter.eventuallyEq_of_mem ((ov i).mem_nhds hz) (loc i A B)
  have se : IsSmoothForm U 0 1 η := by
    constructor
    · intro A B z hz; obtain ⟨i,hi⟩ := existsi z hz
      exact (((sm i).1 A B).contDiffAt ((ov i).mem_nhds hi)).congr_of_eventuallyEq (ev i A B z hi) |>.contDiffWithinAt
    · intro A B bad z hz; obtain ⟨i,hi⟩ := existsi z hz; rw [loc i A B z hi]; exact (sm i).2 _ _ bad _ hi
  have closed : IsDbarClosed U η := by
    intro A B z hz; obtain ⟨i,hi⟩ := existsi z hz; rw [dbar_congr (fun a b => ev i a b z hi)]; exact dbar_dbar (ov i) (scalar_smooth (sf i)).1 hi A B
  obtain ⟨w,sw,der⟩ := van η se closed
  refine ⟨fun i z => f i z - w ∅ ∅ z,?_,?_⟩
  · intro i z hz; apply DifferentiableAt.differentiableWithinAt
    have dw := ((sw.1 ∅ ∅).differentiableOn (by simp)).differentiableAt (op.mem_nhds (sub i hz))
    apply differentiableAt_of_wirtingerBar_eq_zero ((df i z hz).sub dw); intro k
    have e := der ∅ {k} z (sub i hz); rw [loc i _ _ _ hz] at e; change dbar w ∅ {k} z = dbar (scalarForm (f i)) ∅ {k} z at e; rw [scalar_single] at e; simp [dbar,Finset.filter_singleton] at e
    change wirtingerBar k (fun y => f i y - w ∅ ∅ y) z = 0
    rw [wirtingerBar_sub k (df i z hz) dw,e,sub_self]
  · intro i j z hz; rw [eq i j z hz]; ring

theorem solution  {n : ℕ} (Δ : Set (Fin n → ℂ)) (hΔ : IsPossiblyUnboundedPolydisc Δ) :
    IsCousinISolvable Δ := by
  exact cousin_vanish Δ (dolbeault_polydisc Δ hΔ 0 1 (by decide))
