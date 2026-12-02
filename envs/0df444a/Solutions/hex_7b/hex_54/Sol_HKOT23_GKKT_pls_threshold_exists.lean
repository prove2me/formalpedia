-- Prove2me | solution 1 for HKOT23.GKKT.pls_threshold_exists
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:32.441014+00:00
-- url     : https://prove2.me/submissions/7a9fd91e-bdaf-422a-855e-459c66148dab

import Mathlib
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {I : Type*} [Fintype I] (eigenvalues : I → ℝ)
    (htrace : ∑ i, eigenvalues i=1) :
    ∃ x : ℝ, 0 ≤ x ∧ ∑ i, max 0 (eigenvalues i-x)=1 := by
  classical
  let b := ∑ i, |eigenvalues i|
  let f := fun x : ℝ => ∑ i, max 0 (eigenvalues i-x)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hf : Continuous f := by
    exact continuous_finsetSum _ (fun i _ => continuous_const.max (continuous_const.sub continuous_id))
  have hf0 : 1 ≤ f 0 := by
    rw [← htrace]
    exact Finset.sum_le_sum (fun i _ => by simp only [sub_zero]; exact le_max_right _ _)
  have hfb : f b=0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply max_eq_left
    have hi : |eigenvalues i| ≤ b :=
      Finset.single_le_sum (fun j _ => abs_nonneg (eigenvalues j)) (Finset.mem_univ i)
    linarith [le_abs_self (eigenvalues i)]
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc' hb hf.continuousOn
    (show 1 ∈ Set.Icc (f b) (f 0) by rw [hfb]; exact ⟨by norm_num,hf0⟩)
  exact ⟨x,hx.1,hfx⟩
