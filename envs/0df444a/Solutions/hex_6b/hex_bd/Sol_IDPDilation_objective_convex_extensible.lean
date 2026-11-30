-- Prove2me | solution 1 for IDPDilation.objective_convex_extensible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:56:00.803589+00:00
-- url     : https://prove2.me/submissions/006e36f7-407d-49e0-a7b9-819615da3f55

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity
namespace IDPDilation.CEAux
open FourBlockIP.FPT
theorem le_sub_of_coe_add_le (a t : ℝ) (x : EReal) (h : (a : EReal) + x ≤ (t : EReal)) :
    x ≤ ((t - a : ℝ) : EReal) := by
  have h2 := add_le_add (le_refl ((-a : ℝ) : EReal)) h
  rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add, ← EReal.coe_add] at h2
  simpa [sub_eq_neg_add] using h2
theorem objective_convex_extensible {p d : ℕ} (C : Matrix (Fin d) (Fin p) ℤ) (M : ℕ)
    (rhat : Fin p → ℤ) (g : (Fin p → ℝ) → ℝ) (hg : ConvexOn ℝ Set.univ g)
    (h : (Fin d → ℤ) → EReal)
    (hh : ConvexExtensibleOnExt h (Set.range (fun v : Fin p → ℤ => fun i => -∑ j, C i j * v j))) :
    ConvexExtensibleOnExt
      (fun v : Fin p → ℤ => (g (castVec (rhat + (M : ℤ) • v)) : EReal) +
        h (fun i => -∑ j, C i j * v j)) Set.univ := by
  obtain ⟨F, hFc, hFeq⟩ := hh
  let L : (Fin p → ℝ) → (Fin d → ℝ) := fun y i => -∑ j, (C i j : ℝ) * y j
  let aff : (Fin p → ℝ) → (Fin p → ℝ) := fun y => castVec rhat + (M : ℝ) • y
  refine ⟨fun y => (g (aff y) : EReal) + F (L y), ?_, ?_⟩
  · intro q1 hq1 q2 hq2 a b ha hb hab
    obtain ⟨y1, t1⟩ := q1
    obtain ⟨y2, t2⟩ := q2
    simp only [Set.mem_setOf_eq] at hq1 hq2 ⊢
    have hF1 := le_sub_of_coe_add_le _ _ _ hq1
    have hF2 := le_sub_of_coe_add_le _ _ _ hq2
    have hmix := hFc (show (L y1, t1 - g (aff y1)) ∈ {q : (Fin d → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)}
      from hF1) (show (L y2, t2 - g (aff y2)) ∈ {q : (Fin d → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)}
      from hF2) ha hb hab
    simp only [Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmix
    have hL : a • L y1 + b • L y2 = L (a • y1 + b • y2) := by
      funext i
      simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, ← neg_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have haff : aff (a • y1 + b • y2) = a • aff y1 + b • aff y2 := by
      funext j
      simp only [aff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : a + b = 1 := hab
      calc castVec rhat j + (M : ℝ) * (a * y1 j + b * y2 j)
          = (a + b) * castVec rhat j + (M : ℝ) * (a * y1 j + b * y2 j) := by rw [this, one_mul]
        _ = a * (castVec rhat j + (M : ℝ) * y1 j) + b * (castVec rhat j + (M : ℝ) * y2 j) := by ring
    have hgc : g (aff (a • y1 + b • y2)) ≤ a * g (aff y1) + b * g (aff y2) := by
      rw [haff]; exact hg.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    rw [hL] at hmix
    calc (g (aff (a • y1 + b • y2)) : EReal) + F (L (a • y1 + b • y2))
        ≤ (g (aff (a • y1 + b • y2)) : EReal) +
            ((a * (t1 - g (aff y1)) + b * (t2 - g (aff y2)) : ℝ) : EReal) :=
          add_le_add le_rfl hmix
      _ = ((g (aff (a • y1 + b • y2)) + (a * (t1 - g (aff y1)) + b * (t2 - g (aff y2))) : ℝ) : EReal) := by
          exact (EReal.coe_add _ _).symm
      _ ≤ ((a * t1 + b * t2 : ℝ) : EReal) := by
          apply EReal.coe_le_coe_iff.mpr
          nlinarith
  · intro v _
    have hv : (fun i => -∑ j, C i j * v j) ∈
        Set.range (fun v : Fin p → ℤ => fun i => -∑ j, C i j * v j) := ⟨v, rfl⟩
    have h1 := hFeq _ hv
    have hcast : L (castVec v) = castVec (fun i => -∑ j, C i j * v j) := by
      funext i; simp [L, castVec]
    have hcast2 : aff (castVec v) = castVec (rhat + (M : ℤ) • v) := by
      funext j; simp [aff, castVec]
    simp only
    rw [hcast, h1, hcast2]
end IDPDilation.CEAux
open FourBlockIP.FPT in
theorem solution {p d : ℕ} (C : Matrix (Fin d) (Fin p) ℤ) (M : ℕ)
    (rhat : Fin p → ℤ) (g : (Fin p → ℝ) → ℝ) (hg : ConvexOn ℝ Set.univ g)
    (h : (Fin d → ℤ) → EReal)
    (hh : ConvexExtensibleOnExt h (Set.range (fun v : Fin p → ℤ => fun i => -∑ j, C i j * v j))) :
    ConvexExtensibleOnExt
      (fun v : Fin p → ℤ => (g (castVec (rhat + (M : ℤ) • v)) : EReal) +
        h (fun i => -∑ j, C i j * v j)) Set.univ :=
  IDPDilation.CEAux.objective_convex_extensible C M rhat g hg h hh
