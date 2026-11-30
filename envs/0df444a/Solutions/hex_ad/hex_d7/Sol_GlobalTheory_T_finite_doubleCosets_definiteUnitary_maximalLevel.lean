-- Prove2me | solution 1 for GlobalTheory.T.finite_doubleCosets_definiteUnitary_maximalLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:51.976236+00:00
-- url     : https://prove2.me/submissions/f53531e0-8774-452b-88ca-751307626d7e

import Mathlib
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Theorems.hex_30.hex_04.Thm_GlobalTheory_DefiniteClassFinite_exists_finset_double_cosets_Umax


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ), ∃ T : Finset (Formalism.AUTREP.GAf L n), ∀ g : Formalism.AUTREP.GAf L n, ∃ (γ : ReciprocityTheory.Aut.GQ L n) (t : Formalism.AUTREP.GAf L n) (u : Formalism.AUTREP.GAf L n), t ∈ T ∧ u ∈ ReciprocityTheory.Aut.Umax L n ∧ g = (γ : Formalism.AUTREP.GAf L n) * t * u := by
  first | exact @GlobalTheory.DefiniteClassFinite.exists_finset_double_cosets_Umax | exact GlobalTheory.DefiniteClassFinite.exists_finset_double_cosets_Umax | (intros; apply GlobalTheory.DefiniteClassFinite.exists_finset_double_cosets_Umax <;> assumption)
end _root_.GlobalTheory.T
