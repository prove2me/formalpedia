-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lext_HExt_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:13.101153+00:00
-- url     : https://prove2.me/submissions/dee4af9c-bfd7-4e1f-b9bb-970565601542

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_7f.hex_ae.Thm_Formalism_MainNotions_LiftingTheory_lext_HExt
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL) (h1 : IsCrys ((D.loc l).PD K) ((HW l).W K s LL h).one.ρ) :
    liftb_HExt ((HW l).W K s LL h) := by
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  exact lext_HExt _ h1
end Formalism.MainNotions.LiftingTheory
