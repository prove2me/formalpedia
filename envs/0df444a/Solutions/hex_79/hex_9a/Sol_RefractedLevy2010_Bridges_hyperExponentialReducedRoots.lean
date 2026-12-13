-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hyperExponentialReducedRoots
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:02:29.65461+00:00
-- url     : https://prove2.me/submissions/3233257d-2887-4bf8-a99f-7b8b52c3fc8d

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set RefractedLevy2010
open scoped BigOperators
noncomputable section

theorem solution {n : ℕ} (c l q : ℝ) (A α : Fin (n+1) → ℝ)
    (hA : ∀ i, 0 < A i) (hl : 0 < l) (hq : 0 < q) (hsum : ∑ i, A i = 1)
    (t : ℝ) (ht : t ≠ 0) (hp : ∀ i, t ≠ -α i) :
    let F (s : ℝ) := c-l*(∑ i,A i/(α i+s))-q/s
    hyperExponent c l A α t-q = t * F t ∧
    HasDerivAt F (l*(∑ i,A i/(α i+t)^2)+q/t^2) t ∧
    0 < l*(∑ i,A i/(α i+t)^2)+q/t^2 := by
  intro F
  have hp' (i : Fin (n+1)) : α i+t ≠ 0 := by intro h; exact hp i (by linarith)
  have hsplit (i : Fin (n+1)) : A i * α i / (α i+t) = A i-t*(A i/(α i+t)) := by
    field_simp [hp' i]
    ring
  have hD : HasDerivAt (fun s : ℝ => ∑ i,A i/(α i+s)) (∑ i,-(A i/(α i+t)^2)) t := by
    apply HasDerivAt.fun_sum
    intro i hi
    simpa only [id_eq,zero_mul,mul_one,zero_sub,neg_div] using
      (hasDerivAt_const t (A i)).fun_div ((hasDerivAt_id t).const_add (α i)) (hp' i)
  have hDq : HasDerivAt (fun s : ℝ => q/s) (-(q/t^2)) t := by
    simpa only [id_eq,zero_mul,mul_one,zero_sub,neg_div] using
      (hasDerivAt_const t q).fun_div (hasDerivAt_id t) ht
  refine ⟨?_,?_,?_⟩
  · unfold hyperExponent F
    simp only [hsplit,Finset.sum_sub_distrib,← Finset.mul_sum,hsum]
    field_simp [ht]
    ring
  · have hh : -(l*(∑ i : Fin (n+1),-(A i/(α i+t)^2)))-(-(q/t^2)) =
        l*(∑ i,A i/(α i+t)^2)+q/t^2 := by rw [Finset.sum_neg_distrib]; ring
    have h := ((hD.const_mul l).const_sub c).sub hDq
    change HasDerivAt F _ t at h
    rw [hh] at h
    exact h
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg hl.le (Finset.sum_nonneg fun i _ => div_nonneg (hA i).le (sq_nonneg _)))
      (div_pos hq (sq_pos_of_ne_zero ht))
