-- Prove2me | solution 1 for GlobalTheory.T.charpoly_eq_of_semisimplification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:31:52.299958+00:00
-- url     : https://prove2.me/submissions/2fe89c88-7e2e-4afd-9697-bc65b9bd3998

import Mathlib
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_ee.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplificationStatement
import Theorems.hex_f0.hex_14.Thm_GlobalTheory_SemisimplificationCharpoly_charpoly_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (s : Representation k Γ W) (ρ : Representation k Γ V), GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsSemisimplificationOf s ρ → ∀ g, LinearMap.charpoly (s g) = LinearMap.charpoly (ρ g) := by
  first | exact @GlobalTheory.SemisimplificationCharpoly.charpoly_eq | exact GlobalTheory.SemisimplificationCharpoly.charpoly_eq | (intros; apply GlobalTheory.SemisimplificationCharpoly.charpoly_eq <;> assumption)
end _root_.GlobalTheory.T
