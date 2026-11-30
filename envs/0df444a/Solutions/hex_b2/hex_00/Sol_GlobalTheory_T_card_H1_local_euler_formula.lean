-- Prove2me | solution 1 for GlobalTheory.T.card_H1_local_euler_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:46:59.838976+00:00
-- url     : https://prove2.me/submissions/c3490117-6e6b-4c37-ba1f-6b08fe0ed41e

import Mathlib
import Definitions.hex_04.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormula
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Theorems.hex_e2.hex_85.Thm_GlobalTheory_EulerFree_card_H1_eq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.GaloisCohomology.LocalEulerCharK → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] [Finite M] (π : Representation O ↥(GK K) M), (∀ m : M, l • m = 0) → (∀ m, IsLocallyConstant fun g => π g m) → π.invariants = ⊥ → Subsingleton (ReciprocityTheory.Def.H2 π ⊤) → Nat.card (ReciprocityTheory.Def.H1 π ⊤) = Nat.card M ^ Module.finrank ℚ_[l] ↥K.1 := by
  first | exact @GlobalTheory.EulerFree.card_H1_eq_pow | exact GlobalTheory.EulerFree.card_H1_eq_pow | (intros; apply GlobalTheory.EulerFree.card_H1_eq_pow <;> assumption)
end _root_.GlobalTheory.T
