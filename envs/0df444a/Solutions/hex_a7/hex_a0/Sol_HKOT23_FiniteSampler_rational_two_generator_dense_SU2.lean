-- Prove2me | solution 1 for HKOT23.FiniteSampler.rational_two_generator_dense_SU2
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:05:23.986168+00:00
-- url     : https://prove2.me/submissions/562ec62a-be7c-416a-a623-68d51d8b716e

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix Complex
open scoped ComplexConjugate

namespace HKOT23.FiniteSampler

abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

noncomputable def phaseMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ), 0; 0, conj (z : ℂ)]

noncomputable def rotationMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((z:ℂ).re : ℂ), ((z:ℂ).im : ℂ); -((z:ℂ).im : ℂ), ((z:ℂ).re : ℂ)]

private theorem circle_normSq (z : Circle) : Complex.normSq (z : ℂ) = 1 := by
  rw [← Complex.sq_norm,z.norm_coe,one_pow]

private theorem circle_squared (z : Circle) : (z:ℂ).re^2+(z:ℂ).im^2=1 := by
  convert circle_normSq z using 1
  simp [Complex.normSq_apply,pow_two]

theorem phase_mem (z : Circle) : phaseMatrix z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
  have H (v : ℂ) (h : Complex.normSq v = 1) : v * conj v = 1 := by simp [Complex.mul_conj,h]
  have hv := H (z:ℂ) (circle_normSq z)
  refine ⟨?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseMatrix,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,hv,mul_comm]
  · simp [phaseMatrix,det_fin_two_of,hv,mul_comm]

theorem rotation_mem (z : Circle) : rotationMatrix z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
  have h : ((z:ℂ).re : ℂ)^2+((z:ℂ).im : ℂ)^2=1 := by exact_mod_cast circle_squared z
  have E : (((z:ℂ).re : ℂ)*((z:ℂ).re : ℂ))+(((z:ℂ).im : ℂ)*((z:ℂ).im : ℂ))=1 := by
    simpa [pow_two] using h
  refine ⟨?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotationMatrix,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,E,add_comm,mul_comm]
  · simpa [rotationMatrix,det_fin_two_of,add_comm] using E

noncomputable def phaseHom : Circle →* SU2 where
  toFun z := ⟨phaseMatrix z,phase_mem z⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseMatrix]
  map_mul' z v := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseMatrix,Matrix.mul_apply,Fin.sum_univ_two]

noncomputable def rotationHom : Circle →* SU2 where
  toFun z := ⟨rotationMatrix z,rotation_mem z⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationMatrix]
  map_mul' z v := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotationMatrix,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem phase_continuous : Continuous phaseHom := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [phaseHom,phaseMatrix] <;> fun_prop

theorem rotation_continuous : Continuous rotationHom := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [rotationHom,rotationMatrix] <;> fun_prop

end HKOT23.FiniteSampler

private theorem seed_rotation_density :
    let a := Real.arccos (3/5)
    Real.cos a = 3/5 ∧ Real.sin a = 4/5 ∧
      DenseRange (fun n : ℤ => n • (a : AddCircle (2*Real.pi))) := by
  intro a
  have hc : Real.cos a = 3/5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hlo : 0 ≤ a := Real.arccos_nonneg _
  have hhi : a ≤ Real.pi := Real.arccos_le_pi _
  have hs : Real.sin a = 4/5 := by
    have H := Real.sin_sq_add_cos_sq a
    rw [hc] at H
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi]
  refine ⟨hc,hs,AddCircle.denseRange_zsmul_coe_iff.mpr ?_⟩
  intro hirrat
  obtain ⟨r,hr⟩ := hirrat
  have H : a = ((2*r : ℚ):ℝ)*Real.pi := by
    have h := (eq_div_iff (by positivity : 2*Real.pi ≠ 0)).mp hr
    push_cast
    linarith [h]
  have hbad := niven ⟨2*r,H⟩ ⟨3/5,by norm_num [hc]⟩
  norm_num [hc] at hbad
open Matrix Complex
open scoped ComplexConjugate

private theorem su2_entries (U : specialUnitaryGroup (Fin 2) ℂ) :
    let A := U.val
    A 1 1 = conj (A 0 0) ∧ A 1 0 = -conj (A 0 1) ∧ ‖A 0 0‖^2+‖A 0 1‖^2=1 := by
  intro A
  obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp U.property
  have H : A * A.conjTranspose = 1 := mem_unitaryGroup_iff.mp hu
  have H' : A.adjugate * A = 1 := by
    rw [adjugate_mul,hd,one_smul]
  have Adj : A.conjTranspose = A.adjugate := by
    calc
      _ = 1*A.conjTranspose := (one_mul _).symm
      _ = (A.adjugate*A)*A.conjTranspose := by rw [H']
      _ = A.adjugate := by rw [mul_assoc,H,mul_one]
  rw [adjugate_fin_two] at Adj
  have d₁ := congrFun (congrFun Adj (0 : Fin 2)) (0 : Fin 2)
  have d₂ := congrFun (congrFun Adj (1 : Fin 2)) (0 : Fin 2)
  simp at d₁ d₂
  have HH := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) H
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, star_def,
    Matrix.one_apply_eq, Complex.add_re, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, Complex.one_re] at HH
  exact ⟨d₁.symm, by rw [d₂,neg_neg],HH⟩

private theorem exp_join (s t : ℝ) :
    Complex.exp ((s:ℂ)*I)*Complex.exp ((t:ℂ)*I)=Complex.exp (((s+t:ℝ):ℂ)*I) := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem two_level_euler (U : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β θ : ℝ,
      U.val =
        (!![Complex.exp ((α:ℂ)*I), 0; 0, Complex.exp ((-α:ℝ)*I)] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)] *
        !![Complex.exp ((β:ℂ)*I), 0; 0, Complex.exp ((-β:ℝ)*I)] := by
  obtain ⟨h11,h10,hnorm⟩ := su2_entries U
  let a := U.val 0 0
  let b := U.val 0 1
  let α := (a.arg+b.arg)/2
  let β := (a.arg-b.arg)/2
  let θ := Real.arccos ‖a‖
  have hc : Real.cos θ = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) (by
    change ‖a‖^2+‖b‖^2=1 at hnorm
    nlinarith [norm_nonneg a, sq_nonneg ‖b‖])
  have hs : Real.sin θ = ‖b‖ := by
    have H := Real.sin_sq_add_cos_sq θ
    rw [hc] at H
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg ‖a‖) (Real.arccos_le_pi ‖a‖)
    change ‖a‖^2+‖b‖^2=1 at hnorm
    nlinarith [norm_nonneg b]
  have hαβ : α + β = a.arg := by dsimp [α,β]; ring
  have hαβ' : α + -β = b.arg := by dsimp [α,β]; ring
  have hα'β : -α + β = -b.arg := by linarith
  have hα'β' : -α + -β = -a.arg := by linarith
  have hconj (z : ℂ) : (‖z‖ : ℂ) * Complex.exp ((-z.arg:ℝ)*I) = conj z := by
    have H := congrArg conj (Complex.norm_mul_exp_arg_mul_I z)
    rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      ← neg_mul_eq_mul_neg] at H
    simpa only [Complex.ofReal_neg,neg_mul] using H
  refine ⟨α,β,θ,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,hc,hs]
  · rw [mul_comm (Complex.exp ((α:ℂ)*I)),mul_assoc,exp_join,hαβ]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · rw [← neg_mul,← Complex.ofReal_neg,mul_comm (Complex.exp ((α:ℂ)*I)),mul_assoc,exp_join,hαβ']
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · have H : Complex.exp ((-α:ℝ)*I) * (‖b‖:ℂ) * Complex.exp ((β:ℂ)*I) = conj b := by
      rw [mul_comm (Complex.exp ((-α:ℝ)*I)),mul_assoc,exp_join,hα'β,hconj]
    simpa only [Complex.ofReal_neg,neg_mul] using h10.trans (congrArg Neg.neg H.symm)
  · simp only [← neg_mul, ← Complex.ofReal_neg]
    rw [mul_comm (Complex.exp ((-α:ℝ)*I)),mul_assoc,exp_join,hα'β',hconj]
    exact h11

namespace HKOT23.FiniteSampler

local instance inv_continuous : ContinuousInv SU2 where
  continuous_inv := by
    apply Continuous.subtype_mk
    change Continuous (fun x : SU2 => star x.val)
    exact continuous_star.comp continuous_subtype_val

local instance topo_group : IsTopologicalGroup SU2 := ⟨⟩

private theorem circle_dense_powers (a : ℝ)
    (h : DenseRange (fun n : ℤ => n • (a : AddCircle (2*Real.pi)))) :
    DenseRange (fun n : ℤ => Circle.exp a ^ n) := by
  let c : AddCircle (2*Real.pi) ≃ₜ Circle := AddCircle.homeomorphCircle (by positivity)
  have hc : DenseRange (c : AddCircle (2*Real.pi) → Circle) := c.surjective.denseRange
  have H := hc.comp h c.continuous
  convert H using 1
  funext n
  show _ = c (n • (a : AddCircle (2*Real.pi)))
  rw [show c (n • (a : AddCircle (2*Real.pi))) = AddCircle.toCircle (n • (a : AddCircle (2*Real.pi))) from AddCircle.homeomorphCircle_apply _ _,
    AddCircle.toCircle_zsmul,AddCircle.toCircle_apply_mk,div_self (by positivity : 2*Real.pi ≠ 0),one_mul]

private theorem dense_maps_into_closure (f : Circle →* SU2) (hf : Continuous f)
    (z : Circle) (hz : DenseRange (fun n : ℤ => z^n))
    (G : Subgroup SU2) (hg : f z ∈ G) :
    ∀ v, f v ∈ G.topologicalClosure := by
  intro v
  have H : Set.MapsTo f (Set.range fun n : ℤ => z^n) (G : Set SU2) := by
    rintro _ ⟨n,rfl⟩
    rw [map_zpow]
    exact G.zpow_mem hg n
  exact (H.closure hf) (hz v)

private theorem phase_exp (t : ℝ) :
    (phaseHom (Circle.exp t)).val =
      !![Complex.exp ((t:ℂ)*I), 0; 0, Complex.exp ((-t:ℝ)*I)] := by
  change phaseMatrix (Circle.exp t) = _
  rw [phaseMatrix,Circle.coe_exp]
  simp [← Complex.exp_conj,map_mul,Complex.conj_I,← neg_mul_eq_mul_neg]

private theorem rotation_exp (t : ℝ) :
    (rotationHom (Circle.exp t)).val =
      !![(Real.cos t : ℂ), (Real.sin t : ℂ); -(Real.sin t : ℂ), (Real.cos t : ℂ)] := by
  change rotationMatrix (Circle.exp t) = _
  rw [rotationMatrix,Circle.coe_exp,Complex.exp_mul_I]
  simp

theorem _root_.solution :
    ∃ (R P : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      R.val = !![3/5,4/5;-4/5,3/5] ∧
      P.val = !![3/5+(4/5)*Complex.I,0;0,3/5-(4/5)*Complex.I] ∧
      Dense ((Subgroup.closure ({R,P} : Set SU2) : Subgroup SU2) : Set SU2) := by
  let a := Real.arccos (3/5)
  obtain ⟨hc,hs,hd⟩ := seed_rotation_density
  change Real.cos a = 3/5 at hc
  change Real.sin a = 4/5 at hs
  have hdense := circle_dense_powers a hd
  let R := rotationHom (Circle.exp a)
  let P := phaseHom (Circle.exp a)
  have hR : R.val = !![3/5,4/5;-4/5,3/5] := by
    rw [rotation_exp]
    simp [hc,hs,neg_div]
  have hP : P.val = !![3/5+(4/5)*Complex.I,0;0,3/5-(4/5)*Complex.I] := by
    rw [phase_exp]
    simp only [← Complex.ofReal_neg, Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      Real.sin_neg,Real.cos_neg,hc,hs,sub_eq_add_neg]
    push_cast
    simp [neg_mul]
  refine ⟨R,P,hR,hP,?_⟩
  let G := Subgroup.closure ({R,P} : Set SU2)
  have hrG : R ∈ G := Subgroup.subset_closure (by simp)
  have hpG : P ∈ G := Subgroup.subset_closure (by simp)
  have hr := dense_maps_into_closure rotationHom rotation_continuous _ hdense G hrG
  have hp := dense_maps_into_closure phaseHom phase_continuous _ hdense G hpG
  intro U
  obtain ⟨α,β,θ,hU⟩ := two_level_euler U
  have H : U = phaseHom (Circle.exp α) * rotationHom (Circle.exp θ) * phaseHom (Circle.exp β) := by
    apply Subtype.ext
    change U.val = (phaseHom (Circle.exp α)).val * (rotationHom (Circle.exp θ)).val *
      (phaseHom (Circle.exp β)).val
    rw [phase_exp,rotation_exp,phase_exp]
    exact hU
  change U ∈ (G.topologicalClosure : Set SU2)
  rw [H]
  exact G.topologicalClosure.mul_mem (G.topologicalClosure.mul_mem (hp _) (hr _)) (hp _)

end HKOT23.FiniteSampler
