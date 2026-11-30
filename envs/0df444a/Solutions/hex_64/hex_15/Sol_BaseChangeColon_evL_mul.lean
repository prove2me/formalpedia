-- Prove2me | solution 1 for BaseChangeColon.evL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:53:16.341089+00:00
-- url     : https://prove2.me/submissions/16190279-7d4b-40f2-a424-da7bdccc4c38

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
import Theorems.hex_55.hex_f2.Thm_BaseChangeColon_evL_monomial
import Theorems.hex_5c.hex_46.Thm_BaseChangeColon_classes_add_perm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}
namespace BaseChangeColon
theorem _root_.solution (n : List G → ℝ) (hp : ∀ l l', l.Perm l' → n l = n l') (cls : σ → G)
    (H P : MvPolynomial σ ℝ) (Q : List G) :
    evL (fun μ => n ((μ.toMultiset.map cls).toList ++ Q)) (H * P) =
      evL (fun μ => evL (fun ν => n ((ν.toMultiset.map cls).toList ++
        ((μ.toMultiset.map cls).toList ++ Q))) H) P := by
  refine MvPolynomial.induction_on' P (fun μ b => ?_) (fun p q ih1 ih2 => ?_)
  · simp only [evL_monomial]
    refine MvPolynomial.induction_on' H (fun ν a => ?_) (fun p q ih1 ih2 => ?_)
    · simp only [monomial_mul, evL_monomial]
      rw [hp _ _ (classes_add_perm cls ν μ Q)]
      ring
    · rw [add_mul, map_add, ih1, ih2, map_add]
      ring
  · rw [mul_add, map_add, ih1, ih2, map_add]
end BaseChangeColon
