-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.exists_domTerm_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:14:10.162851+00:00
-- url     : https://prove2.me/submissions/3fdb65cb-4831-4a66-819f-68f590a06291

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
import Theorems.hex_42.hex_de.Thm_GlobalTheory_BK_Cycle_norm_sum_mul_lt
import Theorems.hex_a0.hex_61.Thm_GlobalTheory_BK_Cycle_exists_domTerm_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
theorem _root_.solution {f g : K⟦X⟧} (hf : ∀ n, ‖coeff n f‖ ≤ 1)
    (hg : ∀ n, ‖coeff n g‖ ≤ 1) {j : ℕ} (h : DomTerm 1 (f * g) j 1) : ∃ i, DomTerm 1 f i 1 := by
  apply exists_domTerm_one hf
  by_contra hno
  push Not at hno
  have hlt : ∀ n, ‖coeff n f‖ < 1 := fun n => lt_of_le_of_ne (hf n) (hno n)
  obtain ⟨-, hj, -, -⟩ := h
  rw [one_pow, mul_one] at hj
  have hsm : ‖coeff j (f * g)‖ * 1 < 1 := by
    rw [coeff_mul]
    refine norm_sum_mul_lt _ (fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g) zero_le_one one_pos fun p _ => ?_
    rw [norm_mul, mul_one]
    calc ‖coeff p.1 f‖ * ‖coeff p.2 g‖ ≤ ‖coeff p.1 f‖ * 1 :=
          mul_le_mul_of_nonneg_left (hg p.2) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt p.1
  rw [mul_one, hj] at hsm
  exact lt_irrefl 1 hsm
end GlobalTheory.BK.Cycle
