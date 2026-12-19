-- Prove2me | solution 1 for DerivativeChainPrefixLaws.root_probability_menger_determinant_unordered
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:18:26.320494+00:00
-- url     : https://prove2.me/submissions/56bdcb93-5887-44cd-9f23-8c7f3be6019c

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
import Theorems.hex_ce.hex_03.Thm_DerivativeChainPrefixLaws_centeredMomentMatrix_det_moments
import Theorems.hex_aa.hex_e1.Thm_DerivativeChainPrefixLaws_centeredMomentMatrix_det_pair_sum
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainClusterEscape
end DerivativeChainClusterEscape
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

section
open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChain


theorem rootProbability_nonneg (P : ℂ[X]) (z : ℂ) (w : P.roots.toFinset) :
    0 ≤ rootProbability P z w := by
  exact div_nonneg (P.derivRootWeight_nonneg z w)
    (Finset.sum_nonneg fun v _ => P.derivRootWeight_nonneg z v)

theorem sum_rootProbability {P : ℂ[X]} (hP : 0 < P.degree) (z : ℂ) :
    ∑ w : P.roots.toFinset, rootProbability P z w = 1 := by
  classical
  simp only [rootProbability, ← Finset.sum_div, Finset.sum_coe_sort]
  exact div_self (Polynomial.sum_derivRootWeight_pos hP z).ne'

theorem rootProbability_mean {P : ℂ[X]} {z : ℂ}
    (hP : 0 < P.degree) (hz : P.derivative.eval z = 0) :
    ∑ w : P.roots.toFinset, rootProbability P z w • (w : ℂ) = z := by
  classical
  simp only [rootProbability, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  rw [Finset.sum_coe_sort P.roots.toFinset
    (fun w : ℂ => P.derivRootWeight z w • w)]
  exact (Polynomial.eq_centerMass_of_eval_derivative_eq_zero hP hz).symm

end DerivativeChain



open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChainPrivate


end DerivativeChainPrivate


end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial
namespace DerivativeChainClusterEscape
noncomputable section

theorem root_multiset_sum {M : Type} [AddCommMonoid M] (P : ℂ[X]) (f : ℂ → M) :
    (P.roots.map f).sum = ∑ w ∈ P.roots.toFinset, P.rootMultiplicity w • f w := by
  simpa only [Polynomial.count_roots] using Finset.sum_multiset_map_count P.roots f

theorem inverse_square_normalizer (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0) :
    (∑ w ∈ P.roots.toFinset, P.derivRootWeight x w)=inverseSquareSum P.roots x := by
  rw [inverseSquareSum,root_multiset_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Polynomial.derivRootWeight,if_neg hx,nsmul_eq_mul,norm_sub_rev x w,div_eq_mul_inv]

theorem inverse_square_sum_positive (P : ℂ[X]) (hP : 0 < P.degree) (x : ℂ)
    (hx : P.eval x ≠ 0) : 0 < inverseSquareSum P.roots x := by
  have h := Polynomial.sum_derivRootWeight_pos hP x
  rwa [inverse_square_normalizer P x hx] at h

theorem root_probability_nonstationary (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0)
    (w : P.roots.toFinset) :
    DerivativeChain.rootProbability P x w =
      ((P.rootMultiplicity (w:ℂ):ℝ)/‖(w:ℂ)-x‖^2)/inverseSquareSum P.roots x := by
  rw [DerivativeChain.rootProbability,inverse_square_normalizer P x hx,
    Polynomial.derivRootWeight,if_neg hx,norm_sub_rev x (w:ℂ)]

theorem nonstationary_root_distance_pos (P : ℂ[X]) (x : ℂ) (hx : P.eval x ≠ 0)
    (w : ℂ) (hw : w ∈ P.roots) : 0 < ‖w-x‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hwe : w=x := sub_eq_zero.mp he
  have hroot := (Polynomial.mem_roots'.mp hw).2
  rw [hwe] at hroot
  exact hx hroot

end
end DerivativeChainClusterEscape

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem inverse_square_radial_moment {ι : Type*} [Fintype ι]
    (m w : ι → ℝ) (z : ι → ℂ) (x : ℂ) (S : ℝ) (hS : S ≠ 0)
    (hd : ∀ i,z i-x ≠ 0) (hw : ∀ i,w i=(m i/‖z i-x‖^2)/S) :
    (∑ i,w i*‖z i-x‖^2)=(∑ i,m i)/S := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hr : ‖z i-x‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hd i))
  rw [hw i]
  field_simp [norm_ne_zero_iff.mpr (hd i),hS]

theorem inverse_square_holomorphic_moment {ι : Type*} [Fintype ι]
    (m w : ι → ℝ) (z : ι → ℂ) (x : ℂ) (S : ℝ)
    (hw : ∀ i,w i=(m i/‖z i-x‖^2)/S) :
    (∑ i,(w i:ℂ)*(z i-x)^2)=
      (∑ i,(m i:ℂ)*(z i-x)^2/((‖z i-x‖^2:ℝ):ℂ))/(S:ℂ) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [hw i]
  push_cast
  ring

theorem inverse_square_moment_determinant {ι : Type*} [Fintype ι]
    (m w : ι → ℝ) (z : ι → ℂ) (x : ℂ) (S : ℝ) (hS : 0<S)
    (hd : ∀ i,z i-x ≠ 0) (hw : ∀ i,w i=(m i/‖z i-x‖^2)/S) :
    (centeredMomentMatrix w z x).det=
      ((∑ i,m i)^2-‖∑ i,(m i:ℂ)*(z i-x)^2/((‖z i-x‖^2:ℝ):ℂ)‖^2)/(4*S^2) := by
  rw [centeredMomentMatrix_det_moments,inverse_square_radial_moment m w z x S hS.ne' hd hw,
    inverse_square_holomorphic_moment m w z x S hw,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hS,div_pow]
  field_simp [hS.ne'] <;> ring

theorem inverse_square_pair_determinant {ι : Type*} [Fintype ι]
    (m w : ι → ℝ) (z : ι → ℂ) (x : ℂ) (S : ℝ) (hS : S ≠ 0)
    (hd : ∀ i,z i-x ≠ 0) (hw : ∀ i,w i=(m i/‖z i-x‖^2)/S) :
    (centeredMomentMatrix w z x).det=
      (∑ i,∑ j,m i*m j*((z i-x).re*(z j-x).im-(z i-x).im*(z j-x).re)^2/
        (‖z i-x‖^2*‖z j-x‖^2))/(2*S^2) := by
  rw [centeredMomentMatrix_det_pair_sum]
  have he (i j : ι) :
      w i*w j*((z i-x).re*(z j-x).im-(z i-x).im*(z j-x).re)^2=
      (m i*m j*((z i-x).re*(z j-x).im-(z i-x).im*(z j-x).re)^2/
        (‖z i-x‖^2*‖z j-x‖^2))/S^2 := by
    have hi : ‖z i-x‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hd i))
    have hj : ‖z j-x‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hd j))
    rw [hw i,hw j]
    field_simp [norm_ne_zero_iff.mpr (hd i),norm_ne_zero_iff.mpr (hd j),hS] <;> ring
  simp_rw [he,← Finset.sum_div]
  field_simp [hS] <;> ring

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainClusterEscape
namespace DerivativeChainPrefixLaws
noncomputable section

theorem root_multiplicity_sum (P : ℂ[X]) :
    (∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℝ))=(P.natDegree:ℝ) := by
  have H := root_multiset_sum P (fun _ : ℂ => (1:ℝ))
  have hc : P.roots.card=P.natDegree := (splits_iff_card_roots.mp (IsAlgClosed.splits P))
  calc
    _ = ∑ w ∈ P.roots.toFinset,(P.rootMultiplicity w:ℝ) :=
      Finset.sum_coe_sort P.roots.toFinset (fun w : ℂ => (P.rootMultiplicity w:ℝ))
    _ = _ := by simpa only [Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,mul_one,hc] using H.symm

theorem root_inverse_square_radial_moment (P : ℂ[X]) (hP : 0<P.degree) (x : ℂ)
    (hx : P.eval x ≠ 0) :
    (∑ w : P.roots.toFinset,DerivativeChain.rootProbability P x w*‖(w:ℂ)-x‖^2)=
      (P.natDegree:ℝ)/inverseSquareSum P.roots x := by
  have hS := inverse_square_sum_positive P hP x hx
  have hd (w : P.roots.toFinset) : (w:ℂ)-x ≠ 0 := norm_pos_iff.mp
    (nonstationary_root_distance_pos P x hx (w:ℂ) (Multiset.mem_toFinset.mp w.property))
  have H := inverse_square_radial_moment (fun w : P.roots.toFinset => (P.rootMultiplicity (w:ℂ):ℝ))
    (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x
    (inverseSquareSum P.roots x) hS.ne' hd (root_probability_nonstationary P x hx)
  rwa [root_multiplicity_sum P] at H

theorem root_probability_nonstationary_covariance (P : ℂ[X]) (hP : 0<P.degree)
    (x : ℂ) (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) :
    0 < inverseSquareSum P.roots x ∧
      (∀ w : P.roots.toFinset,0 ≤ DerivativeChain.rootProbability P x w) ∧
      (∑ w : P.roots.toFinset,DerivativeChain.rootProbability P x w)=1 ∧
      (∑ w : P.roots.toFinset,(DerivativeChain.rootProbability P x w:ℂ)*(w:ℂ))=x ∧
      (∑ w : P.roots.toFinset,DerivativeChain.rootProbability P x w*‖(w:ℂ)-x‖^2)=
        (P.natDegree:ℝ)/inverseSquareSum P.roots x ∧
      (centeredMomentMatrix (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x).det=
        ((P.natDegree:ℝ)^2-
          ‖∑ w : P.roots.toFinset,(P.rootMultiplicity (w:ℂ):ℂ)*((w:ℂ)-x)^2/
            ((‖(w:ℂ)-x‖^2:ℝ):ℂ)‖^2)/(4*(inverseSquareSum P.roots x)^2) ∧
      (centeredMomentMatrix (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x).det=
        (∑ w : P.roots.toFinset,∑ v : P.roots.toFinset,
          (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
            (((w:ℂ)-x).re*((v:ℂ)-x).im-((w:ℂ)-x).im*((v:ℂ)-x).re)^2/
              (‖(w:ℂ)-x‖^2*‖(v:ℂ)-x‖^2))/(2*(inverseSquareSum P.roots x)^2) := by
  have hS := inverse_square_sum_positive P hP x hx
  have hd (w : P.roots.toFinset) : (w:ℂ)-x ≠ 0 := norm_pos_iff.mp
    (nonstationary_root_distance_pos P x hx (w:ℂ) (Multiset.mem_toFinset.mp w.property))
  have hmoment := inverse_square_moment_determinant
    (fun w : P.roots.toFinset => (P.rootMultiplicity (w:ℂ):ℝ)) (DerivativeChain.rootProbability P x)
    (fun w : P.roots.toFinset => (w:ℂ)) x (inverseSquareSum P.roots x) hS hd
    (root_probability_nonstationary P x hx)
  rw [root_multiplicity_sum P] at hmoment
  have hpair := inverse_square_pair_determinant
    (fun w : P.roots.toFinset => (P.rootMultiplicity (w:ℂ):ℝ)) (DerivativeChain.rootProbability P x)
    (fun w : P.roots.toFinset => (w:ℂ)) x (inverseSquareSum P.roots x) hS.ne' hd
    (root_probability_nonstationary P x hx)
  refine ⟨hS,DerivativeChain.rootProbability_nonneg P x,DerivativeChain.sum_rootProbability hP x,?_,
    root_inverse_square_radial_moment P hP x hx,?_,hpair⟩
  · simpa only [Complex.real_smul] using DerivativeChain.rootProbability_mean hP hcrit
  · simpa only [Complex.ofReal_natCast] using hmoment

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem finite_symmetric_pair_half {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι → ι → ℝ) (hsym : ∀ i j,f i j=f j i) (hdiag : ∀ i,f i i=0) :
    (∑ i,∑ j,f i j)/2=∑ i,∑ j,if i < j then f i j else 0 := by
  classical
  have he (i j : ι) : f i j=(if i < j then f i j else 0)+(if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h,not_lt.mpr (le_of_lt h)]
    · subst j; simp [hdiag]
    · simp [h,not_lt.mpr (le_of_lt h)]
  have hlower : (∑ i,∑ j,if j < i then f i j else 0)=∑ i,∑ j,if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · exact hsym j i
    · rfl
  have hsplit : (∑ i,∑ j,f i j)=
      (∑ i,∑ j,if i < j then f i j else 0)+(∑ i,∑ j,if j < i then f i j else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact he i j
  rw [hsplit,hlower]
  ring

theorem cross_ratio_eq_sin_sq (d e : ℂ) (hd : d ≠ 0) (he : e ≠ 0) :
    (d.re*e.im-d.im*e.re)^2/(‖d‖^2*‖e‖^2)=Real.sin (d.arg-e.arg)^2 := by
  rw [Real.sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg hd,Complex.cos_arg he]
  field_simp [norm_ne_zero_iff.mpr hd,norm_ne_zero_iff.mpr he] <;> ring


theorem cross_ratio_eq_menger (x y z : ℂ) (hy : y-x ≠ 0) (hz : z-x ≠ 0) :
    ((y-x).re*(z-x).im-(y-x).im*(z-x).re)^2/(‖y-x‖^2*‖z-x‖^2)=
      (mengerCurvature x y z)^2*‖y-z‖^2/4 := by
  by_cases he : y=z
  · subst z
    have hc : (y-x).re*(y-x).im-(y-x).im*(y-x).re=0 := by ring
    simp only [mengerCurvature,hc,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_div]
  have hn : ‖y-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  simp only [mengerCurvature,div_pow,mul_pow,sq_abs]
  field_simp [norm_ne_zero_iff.mpr hy,norm_ne_zero_iff.mpr hz,hn] <;> ring

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainClusterEscape
namespace DerivativeChainPrefixLaws
noncomputable section

theorem root_probability_angle_determinant (P : ℂ[X]) (hP : 0<P.degree) (x : ℂ)
    (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) :
    (centeredMomentMatrix (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x).det=
      (∑ w : P.roots.toFinset,∑ v : P.roots.toFinset,
        (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
          Real.sin (((w:ℂ)-x).arg-((v:ℂ)-x).arg)^2)/(2*(inverseSquareSum P.roots x)^2) := by
  obtain ⟨hS,hnn,hs,hmean,hRad,hMoment,hPair⟩ := root_probability_nonstationary_covariance P hP x hcrit hx
  rw [hPair]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  have hw : (w:ℂ)-x ≠ 0 := norm_pos_iff.mp
    (nonstationary_root_distance_pos P x hx (w:ℂ) (Multiset.mem_toFinset.mp w.property))
  have hv : (v:ℂ)-x ≠ 0 := norm_pos_iff.mp
    (nonstationary_root_distance_pos P x hx (v:ℂ) (Multiset.mem_toFinset.mp v.property))
  rw [mul_div_assoc,cross_ratio_eq_sin_sq _ _ hw hv]

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainClusterEscape
namespace DerivativeChainPrefixLaws
noncomputable section

theorem root_probability_angle_determinant_unordered (P : ℂ[X]) [LinearOrder P.roots.toFinset]
    (hP : 0<P.degree) (x : ℂ) (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) :
    (centeredMomentMatrix (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x).det=
      (∑ w : P.roots.toFinset,∑ v : P.roots.toFinset,if w < v then
        (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
          Real.sin (((w:ℂ)-x).arg-((v:ℂ)-x).arg)^2 else 0)/(inverseSquareSum P.roots x)^2 := by
  let f : P.roots.toFinset → P.roots.toFinset → ℝ := fun w v =>
    (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
      Real.sin (((w:ℂ)-x).arg-((v:ℂ)-x).arg)^2
  have hsym (w v : P.roots.toFinset) : f w v=f v w := by
    have hs : Real.sin (((w:ℂ)-x).arg-((v:ℂ)-x).arg)^2=
        Real.sin (((v:ℂ)-x).arg-((w:ℂ)-x).arg)^2 := by
      rw [show ((w:ℂ)-x).arg-((v:ℂ)-x).arg=-(((v:ℂ)-x).arg-((w:ℂ)-x).arg) by ring,Real.sin_neg,neg_sq]
    dsimp only [f]
    rw [hs]
    ring
  have hd (w : P.roots.toFinset) : f w w=0 := by simp [f]
  have H := finite_symmetric_pair_half f hsym hd
  rw [root_probability_angle_determinant P hP x hcrit hx]
  change (∑ w,∑ v,f w v)/(2*(inverseSquareSum P.roots x)^2)=_
  rw [← H]
  field_simp [(inverse_square_sum_positive P hP x hx).ne'] <;> ring

theorem root_probability_menger_determinant_unordered (P : ℂ[X]) [LinearOrder P.roots.toFinset]
    (hP : 0<P.degree) (x : ℂ) (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) :
    (centeredMomentMatrix (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x).det=
      (∑ w : P.roots.toFinset,∑ v : P.roots.toFinset,if w < v then
        (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
          (mengerCurvature x (w:ℂ) (v:ℂ))^2*‖(w:ℂ)-(v:ℂ)‖^2 else 0)/(4*(inverseSquareSum P.roots x)^2) := by
  have he (w v : P.roots.toFinset) :
      (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
        Real.sin (((w:ℂ)-x).arg-((v:ℂ)-x).arg)^2=
      ((P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
        (mengerCurvature x (w:ℂ) (v:ℂ))^2*‖(w:ℂ)-(v:ℂ)‖^2)/4 := by
    have hw : (w:ℂ)-x ≠ 0 := norm_pos_iff.mp
      (nonstationary_root_distance_pos P x hx (w:ℂ) (Multiset.mem_toFinset.mp w.property))
    have hv : (v:ℂ)-x ≠ 0 := norm_pos_iff.mp
      (nonstationary_root_distance_pos P x hx (v:ℂ) (Multiset.mem_toFinset.mp v.property))
    rw [← cross_ratio_eq_sin_sq _ _ hw hv,cross_ratio_eq_menger x _ _ hw hv]
    ring
  rw [root_probability_angle_determinant_unordered P hP x hcrit hx]
  have hsum :
      (∑ w : P.roots.toFinset,∑ v : P.roots.toFinset,if w < v then
        (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
          Real.sin (((w:ℂ)-x).arg-((v:ℂ)-x).arg)^2 else 0)=
      (∑ w : P.roots.toFinset,∑ v : P.roots.toFinset,if w < v then
        (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
          (mengerCurvature x (w:ℂ) (v:ℂ))^2*‖(w:ℂ)-(v:ℂ)‖^2 else 0)/4 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp only [he,zero_div]
  rw [hsum]
  field_simp [(inverse_square_sum_positive P hP x hx).ne'] <;> ring

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainClusterEscape
open DerivativeChainPrefixLaws

theorem solution (P : ℂ[X]) [LinearOrder P.roots.toFinset]
    (hP : 0<P.degree) (x : ℂ) (hcrit : P.derivative.eval x=0) (hx : P.eval x ≠ 0) :
    (centeredMomentMatrix (DerivativeChain.rootProbability P x) (fun w : P.roots.toFinset => (w:ℂ)) x).det=
      (∑ w : P.roots.toFinset,∑ v : P.roots.toFinset,if w < v then
        (P.rootMultiplicity (w:ℂ):ℝ)*(P.rootMultiplicity (v:ℂ):ℝ)*
          (mengerCurvature x (w:ℂ) (v:ℂ))^2*‖(w:ℂ)-(v:ℂ)‖^2 else 0)/(4*(inverseSquareSum P.roots x)^2) := by
  exact DerivativeChainPrefixLaws.root_probability_menger_determinant_unordered P hP x hcrit hx
