-- Prove2me | solution 1 for GlobalTheory.T.exists_finiteDimensional_ext_irrSub_absIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:09:23.803552+00:00
-- url     : https://prove2.me/submissions/56dd6500-7b18-4c3d-933e-08f312a4bdb4

import Mathlib
import Definitions.hex_e6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteExtAbsIrrSub
import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteExtAbsIrrSubStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_1f.Thm_GlobalTheory_SplitField_exists_finite_ext_absIrrSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K Γ ι : Type} [Field K] [Group Γ] [Finite ι] {a : ℕ} (ρ : ι → (Γ →* GL (Fin a) K)), (∀ j, IsSSRep (mapRep (algebraMap K (AlgebraicClosure K)) (ρ j))) → ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K'), ∀ j W, IsIrrSub (mapRep (algebraMap K K') (ρ j)) W → AbsIrrSub (mapRep (algebraMap K K') (ρ j)) W := by
  first | exact @GlobalTheory.SplitField.exists_finite_ext_absIrrSub | exact GlobalTheory.SplitField.exists_finite_ext_absIrrSub | (intros; apply GlobalTheory.SplitField.exists_finite_ext_absIrrSub <;> assumption)
end _root_.GlobalTheory.T
