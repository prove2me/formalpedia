-- Prove2me | solution 1 for GlobalTheory.T.finiteAdelicDoubleCosets_of_rational_SL_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:28:39.770879+00:00
-- url     : https://prove2.me/submissions/3d48f4f1-3a9f-415d-919c-51023a2d0579

import Mathlib
import Definitions.hex_3b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteAdelicDoubleCosetsOfRationalSLSubgroup
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_8b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteAdelicDoubleCosetsOfRationalSLSubgroupStatement
import Theorems.hex_d2.hex_50.Thm_GlobalTheory_ClassFin_cf_of_isQGroup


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (R : Type) [CommRing R] [Algebra ℚ R] (R₀ : Subring R), IsQGroup Γ → AdelicPair R R₀ → CF Γ R R₀ := by
  first | exact @GlobalTheory.ClassFin.cf_of_isQGroup | exact GlobalTheory.ClassFin.cf_of_isQGroup | (intros; apply GlobalTheory.ClassFin.cf_of_isQGroup <;> assumption)
end _root_.GlobalTheory.T
