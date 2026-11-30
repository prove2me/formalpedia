-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.stmtF_of_items
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:07:40.337001+00:00
-- url     : https://prove2.me/submissions/30bbc543-ce0b-428b-8617-8ec0f549f57a

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (C3 : ℝ) (h1 : PeriodFamilyStatement Fm) (h2a : FamilyMassTheoremAll Fm) (h2 : DeterminantValueFamily Fm)
    (h3a : FamilyTheoremThreeAll Fm C3) (h3 : FlatLineDegreeFamilyStatement Fm C3) (h4 : LiftNormFamilyStatement Fm C3) (h4B : FamilySectionBStatement Fm C3)
    (h5 : DegreeBoundFamilyStatement Fm C3) : KudlaFamilyStatement Fm C3 := by
  rintro ⟨hA3, h17⟩ ⟨hV, hd⟩
  have p2 := h2 h1 hV
  have p3a := h3a hA3
  have p3 := h3 p3a hA3 hd
  have p4 := h4 p2 p3 h17
  have p4B := h4B p4
  exact ⟨h1, h2a h1, p2, p3a, p3, p4, p4B, h5 p2 p3 p4 p4B⟩
end Formalism.MainNotions.StandardLattice
