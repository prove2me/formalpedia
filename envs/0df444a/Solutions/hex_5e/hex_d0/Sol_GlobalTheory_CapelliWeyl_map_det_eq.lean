-- Prove2me | solution 1 for GlobalTheory.CapelliWeyl.map_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:30.889275+00:00
-- url     : https://prove2.me/submissions/b1c09227-d178-4539-9e5c-28e537d6203f

import Mathlib
import Definitions.hex_4b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliMain
import Definitions.hex_c9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPermOfNotInjective
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial MeasureTheory
open GlobalTheory GlobalTheory.CapelliWeyl
namespace GlobalTheory.CapelliWeyl
theorem _root_.solution {C W : Type} [CommRing C] [Ring W] {n : ℕ} (f : C →+* W)
    (M : Matrix (Fin n) (Fin n) C) :
    f M.det = ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤˣ) : ℤ) •
      (List.ofFn fun j : Fin n => f (M (p j) j)).prod := by
  rw [Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Units.smul_def, map_zsmul, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
  rfl
end GlobalTheory.CapelliWeyl
