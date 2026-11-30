-- Prove2me | solution 1 for GlobalTheory.T.exists_group_hom_range_eq_of_isPre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:48:08.591368+00:00
-- url     : https://prove2.me/submissions/77d2e395-6b1c-4d02-9ffd-dc121b5d6bbf

import Mathlib
import Definitions.hex_59.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGroupHomRangeEqOfAutStable
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGroupHomRangeEqOfAutStableStatement
import Theorems.hex_26.hex_1b.Thm_GlobalTheory_ClassFin_IsPre_exists_group_range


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → ∃ (G : Type) (_ : Group G) (ρ : G →* Matrix ι ι ℂ), Set.range ρ = Γ := by
  first | exact @GlobalTheory.ClassFin.IsPre.exists_group_range | exact GlobalTheory.ClassFin.IsPre.exists_group_range | (intros; apply GlobalTheory.ClassFin.IsPre.exists_group_range <;> assumption)
end _root_.GlobalTheory.T
