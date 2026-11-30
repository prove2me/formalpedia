-- Prove2me | solution 1 for HKOT23.BHH.finite_uniform_average_approximation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:12:03.700459+00:00
-- url     : https://prove2.me/submissions/430b43fc-fdab-474f-8f52-3c9cfbf09f9d

import Mathlib
import Theorems.hex_b2.hex_a2.Thm_HKOT23_BHH_finite_probability_integer_frequencies
section
set_option autoImplicit false

namespace HKOT23.BHH

/-- Integer frequencies of total K are realized by a deterministic map
from K equally likely seeds. The sum identity records its exact law. -/
theorem integer_frequencies_sampler {I E : Type*} [Fintype I]
    [AddCommMonoid E] (counts : I → ℕ) (K : ℕ) (hsum : ∑ i, counts i=K) :
    ∃ sample : Fin K → I, ∀ f : I → E,
      (∑ r : Fin K, f (sample r))=∑ i, counts i • f i := by
  classical
  let X := (i : I) × Fin (counts i)
  have hcard : Fintype.card X=Fintype.card (Fin K) := by simp [X,hsum]
  let e : X ≃ Fin K := Fintype.equivOfCardEq hcard
  refine ⟨fun r => (e.symm r).1,?_⟩
  intro f
  calc
    _ = ∑ x : X, f x.1 := e.symm.sum_comp (fun x : X => f x.1)
    _ = _ := by rw [Fintype.sum_sigma]; simp



end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I E : Type*} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (T : I → E) (hT : ∀ i, ‖T i‖ ≤ 1) (K : ℕ) (hK : 0 < K) :
    ∃ sample : Fin K → I,
      ‖(1/(K:ℝ)) • (∑ r : Fin K, T (sample r))-∑ i, w i • T i‖ ≤
        2*(Fintype.card I:ℝ)/(K:ℝ) := by
  classical
  obtain ⟨counts,hcounts,herr⟩ := HKOT23.BHH.finite_probability_integer_frequencies w hw hsum K
  obtain ⟨sample,hsample⟩ := HKOT23.BHH.integer_frequencies_sampler (E := E) counts K hcounts
  have hnorm : ‖(∑ i, (counts i:ℝ) • T i)-(K:ℝ) • ∑ i, w i • T i‖ ≤
      2*(Fintype.card I:ℝ) := by
    have he : (∑ i, (counts i:ℝ) • T i)-(K:ℝ) • ∑ i, w i • T i =
        ∑ i, ((counts i:ℝ)-(K:ℝ)*w i) • T i := by
      rw [Finset.smul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [sub_smul,mul_smul]
    rw [he]
    calc
      _ ≤ ∑ i, ‖((counts i:ℝ)-(K:ℝ)*w i) • T i‖ := norm_sum_le _ _
      _ ≤ ∑ i, |(K:ℝ)*w i-(counts i:ℝ)| := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
        exact mul_le_of_le_one_right (abs_nonneg _) (hT i)
      _ ≤ _ := herr
  have hKR : 0 < (K:ℝ) := by exact_mod_cast hK
  refine ⟨sample,?_⟩
  rw [hsample T]
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ]
  have he : (1/(K:ℝ)) • (∑ i, (counts i:ℝ) • T i)-∑ i, w i • T i =
      (1/(K:ℝ)) • ((∑ i, (counts i:ℝ) • T i)-(K:ℝ) • ∑ i, w i • T i) := by
    rw [smul_sub,smul_smul,one_div_mul_cancel hKR.ne',one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hKR)]
  have h := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 1/(K:ℝ) by positivity)
  simpa only [one_div,mul_comm,div_eq_mul_inv,mul_one,one_mul] using h
