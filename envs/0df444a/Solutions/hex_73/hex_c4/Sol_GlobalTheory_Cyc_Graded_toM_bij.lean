-- Prove2me | solution 1 for GlobalTheory.Cyc.Graded.toM_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:09:34.623893+00:00
-- url     : https://prove2.me/submissions/8b353950-2f9f-41cc-bb82-791ee7154751

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOC
import Theorems.hex_1d.hex_36.Thm_GlobalTheory_Cyc_Graded_inclW_inj
import Theorems.hex_c7.hex_b4.Thm_GlobalTheory_Cyc_Graded_toM_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Graded
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.Cyc.Graded
theorem _root_.solution (i : ℤ) : Function.Bijective (toM AI i) := by
  constructor
  · intro a b h
    have := congrArg Subtype.val h
    rw [toM_val, toM_val] at this
    exact inclW_inj ((Units.mul_right_inj _).1 this)
  · rintro ⟨x, y, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
end GlobalTheory.Cyc.Graded
