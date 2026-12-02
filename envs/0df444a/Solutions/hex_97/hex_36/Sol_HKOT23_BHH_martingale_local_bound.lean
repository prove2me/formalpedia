-- Prove2me | solution 1 for HKOT23.BHH.martingale_local_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:08.768326+00:00
-- url     : https://prove2.me/submissions/c631b07a-6cce-4f5c-8d2a-61f5e373ccb9

import Mathlib
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem inner_orthogonal_sum {I E : Type*} [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : I → E) (horth : ∀ i j,i ≠ j → inner ℂ (z i) (z j)=0)
    (s : Finset I) (i : I) (hi : i ∈ s) :
    inner ℂ (∑ j ∈ s,z j) (z i)=inner ℂ (z i) (z i) := by
  rw [sum_inner]
  exact Finset.sum_eq_single i (fun j _ hji => horth j i hji)
    (fun h => (h hi).elim)







end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (z : I → E) (x : E) (hx : x=∑ j,z j)
    (horth : ∀ i j,i ≠ j → inner ℂ (z i) (z j)=0)
    (Q : I → E →L[ℂ] E) (hQ : ∀ i,IsSelfAdjoint (Q i))
    (window : I → Finset I) (eps : ℝ)
    (hmix : ∀ i,‖Q i (z i)‖ ≤ eps*‖z i‖)
    (hloc : ∀ i,inner ℂ x (Q i (z i))=
      inner ℂ (∑ j ∈ window i,z j) (Q i (z i))) (i : I) :
    ‖z i‖^2 ≤ (‖(1-Q i) x‖+eps*‖∑ j ∈ window i,z j‖)*‖z i‖ := by
  have hself : (inner ℂ x (z i)).re=‖z i‖^2 := by
    rw [hx,HKOT23.BHH.inner_orthogonal_sum z horth Finset.univ i (Finset.mem_univ i)]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (z i)).symm
  have hSym : inner ℂ (Q i x) (z i)=inner ℂ x (Q i (z i)) :=
    (hQ i).isSymmetric x (z i)
  have hsub : inner ℂ ((1-Q i) x) (z i)=inner ℂ x (z i)-inner ℂ x (Q i (z i)) := by
    calc
      _ = inner ℂ x (z i)-inner ℂ (Q i x) (z i) := by
        simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_left]
      _ = _ := congrArg (fun w : ℂ => inner ℂ x (z i)-w) hSym
  have he : inner ℂ x (z i)=
      inner ℂ ((1-Q i) x) (z i)+inner ℂ (∑ j ∈ window i,z j) (Q i (z i)) := by
    calc
      _ = (inner ℂ x (z i)-inner ℂ x (Q i (z i)))+inner ℂ x (Q i (z i)) :=
        (sub_add_cancel _ _).symm
      _ = _ := congrArg₂ (fun u v : ℂ => u+v) hsub.symm (hloc i)
  have h1 : (inner ℂ ((1-Q i) x) (z i)).re ≤ ‖(1-Q i) x‖*‖z i‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : (inner ℂ (∑ j ∈ window i,z j) (Q i (z i))).re ≤
      ‖∑ j ∈ window i,z j‖*(eps*‖z i‖) := by
    calc
      _ ≤ ‖inner ℂ (∑ j ∈ window i,z j) (Q i (z i))‖ := Complex.re_le_norm _
      _ ≤ ‖∑ j ∈ window i,z j‖*‖Q i (z i)‖ := norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmix i) (norm_nonneg _)
  have heR := congrArg Complex.re he
  simp only [Complex.add_re] at heR
  nlinarith
