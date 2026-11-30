-- Prove2me | solution 1 for GlobalTheory.T.specialLinear_classNumber_one_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:12:24.23115+00:00
-- url     : https://prove2.me/submissions/432daae8-b671-4827-a92a-78f42bb9c387

import Mathlib
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpecialLinearClassNumberOneAdelic
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpecialLinearClassNumberOneAdelicStatement
import Theorems.hex_5a.hex_5b.Thm_GlobalTheory_ClassFin_sl_class_number_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : Type) [CommRing R] [Algebra ℚ R] (R₀ : Subring R), AdelicPair R R₀ → ∀ x : Matrix ι ι R, x.det = 1 → ∃ (h : Matrix ι ι ℚ) (k : Matrix ι ι R), h.det = 1 ∧ k.det = 1 ∧ (∀ i j, k i j ∈ R₀) ∧ x = h.map (algebraMap ℚ R) * k := by
  first | exact @GlobalTheory.ClassFin.sl_class_number_one | exact GlobalTheory.ClassFin.sl_class_number_one | (intros; apply GlobalTheory.ClassFin.sl_class_number_one <;> assumption)
end _root_.GlobalTheory.T
