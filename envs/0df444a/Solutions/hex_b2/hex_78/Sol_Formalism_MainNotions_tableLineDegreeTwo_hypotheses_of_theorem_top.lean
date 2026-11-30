-- Prove2me | solution 1 for Formalism.MainNotions.tableLineDegreeTwo.hypotheses_of_theorem_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:21:52.092923+00:00
-- url     : https://prove2.me/submissions/45529504-0e88-41ef-85cc-914b63a1dfde

import Mathlib
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_80.hex_a1.Def_Formalism_FrobeniusContraction_HighestWeightResidueAvoids
import Definitions.hex_30.hex_5a.Def_Formalism_FrobeniusContraction_StatementTop
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Theorems.hex_1b.hex_49.Thm_Formalism_MainNotions_DeltaInvariantLattices_gamma_semisimple_of_consequences


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module TensorProduct Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.tableLineDegreeTwo
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.tableLineDegreeTwo
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : Formalism.MainNotions.DeltaInvariantLattices.aux₃ D HW F Cm) :
    adm1 D HW F ∧ adm2 D HW F ∧ adm3 D HW F Cm ∧ ArchimedeanSignatureMatching D HW F Cm ∧ adm5 D HW F ∧ adm6 D HW F ∧ adm7 D HW F ∧ adm8 D HW F ∧ adm9 D HW F ∧ adm10 D HW F ∧
      adm11 D HW F ∧ adm12 D HW F ∧ adm13 D HW F ∧ adm14 D HW F ∧ adm15 D HW F := by
  obtain ⟨h1, hc, h2, _⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro l _ K s LL hg
  · exact (h1 l K s LL hg).1.1
  · exact (h1 l K s LL hg).2.1
  · exact (h1 l K s LL hg).2.2.1
  · exact (h1 l K s LL hg).2.2.2.1
  · exact (h1 l K s LL hg).2.2.2.2.1
  · exact (h1 l K s LL hg).2.2.2.2.2.1
  · exact (h1 l K s LL hg).2.2.2.2.2.2.1
  · exact (h1 l K s LL hg).2.2.2.2.2.2.2.1
  · exact (h1 l K s LL hg).2.2.2.2.2.2.2.2.1
  · exact (h1 l K s LL hg).2.2.2.2.2.2.2.2.2.1
  · exact Formalism.MainNotions.DeltaInvariantLattices.gamma_semisimple_of_consequences _ _ (hc l K s LL hg)
  · exact (h2 l K s LL hg).1
  · exact (h2 l K s LL hg).2.1
  · exact (h2 l K s LL hg).2.2.1
  · exact (h2 l K s LL hg).2.2.2
end Formalism.MainNotions.tableLineDegreeTwo
