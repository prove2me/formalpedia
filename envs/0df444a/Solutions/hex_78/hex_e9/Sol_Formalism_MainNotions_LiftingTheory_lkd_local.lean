-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lkd_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:30:44.253523+00:00
-- url     : https://prove2.me/submissions/7bac6f3d-03c5-4f17-85c5-7fc95760cd8b

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_6a.hex_b4.Thm_Formalism_MainNotions_LiftingTheory_lkd_pos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_f3.Thm_Formalism_MainNotions_LiftingTheory_zl_v_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) : IsLocalRing ↥(OL LL) := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb hu
  have ha' := lkd_pos P LL a ha
  have hb' := lkd_pos P LL b hb
  have h0 := zl_v_unit P LL hu.unit
  rw [IsUnit.unit_spec, map_add] at h0
  have h1 := AddValuation.map_add (P.v LL) (algebraMap ↥(OL LL) ↥LL.1 a)
    (algebraMap ↥(OL LL) ↥LL.1 b)
  rw [h0] at h1
  exact absurd h1 (not_le.2 (lt_min ha' hb'))
end Formalism.MainNotions.LiftingTheory
