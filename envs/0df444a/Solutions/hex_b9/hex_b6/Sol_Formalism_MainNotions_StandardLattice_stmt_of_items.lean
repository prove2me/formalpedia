-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.stmt_of_items
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:56:08.563893+00:00
-- url     : https://prove2.me/submissions/9e8ea542-602b-40c7-b828-a69ada4460ff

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
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (Lv : LevelData D) (sc : Scale) (C3 C0 C : ℝ)
    (h1 : IntegralityFromMetric D) (h2a : AbsoluteConstantSecondPart D) (h2 : HodgeTateFromSandwich D) (h3a : TheoremThreeCompactDual D C3) (h3 : TowerRallisLemma D C3)
    (h4 : ThetaChernBoundOfLastLine D Lv C3) (h4B : PartFourSectionBStatement D Lv sc C3 C0) (h5 : GGFromIrreducibility D sc C3 C0 C) :
    Stmt D Lv sc C3 C0 C := by
  rintro ⟨hA3, h17⟩ ⟨hV, hc, hd⟩
  have p2 := h2 h1 hV
  have p3a := h3a hA3 hc
  have p3 := h3 p3a hA3.2.2 hd
  have p4 := h4 p2 p3 h17
  have p4B := h4B p4
  exact ⟨h1, h2a h1, p2, p3a, p3, p4, p4B, h5 p2 p3 p4.1 p4.2.1 p4B⟩
end Formalism.MainNotions.StandardLattice
