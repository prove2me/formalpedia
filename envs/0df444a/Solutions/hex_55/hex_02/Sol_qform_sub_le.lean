-- Prove2me | solution 1 for qform_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:49.52756+00:00
-- url     : https://prove2.me/submissions/87cc9615-4073-48f1-8167-a4cad6444610

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {m : ℕ} (A B : Fin m → Fin m → ℂ) (c : Fin m → ℂ) (hc : ‖c‖ ≤ 1) {η : ℝ}
    (hη : ∀ i j, ‖B i j - A i j‖ ≤ η) : |qform B c - qform A c| ≤ m ^ 2 * η := by
  unfold qform
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  have hci : ∀ i, ‖c i‖ ≤ 1 := fun i => (norm_le_pi_norm c i).trans hc
  calc ∑ i, ‖∑ j, conj (c i) * B i j * c j - ∑ j, conj (c i) * A i j * c j‖
      ≤ ∑ i : Fin m, ∑ j : Fin m, η := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have : conj (c i) * B i j * c j - conj (c i) * A i j * c j =
            conj (c i) * (B i j - A i j) * c j := by ring
        rw [this, norm_mul, norm_mul, Complex.norm_conj]
        have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη i j)
        calc ‖c i‖ * ‖B i j - A i j‖ * ‖c j‖ ≤ 1 * η * 1 := by
              gcongr
              · exact hci i
              · exact hη i j
              · exact hci j
          _ = η := by ring
    _ = m ^ 2 * η := by simp; ring
