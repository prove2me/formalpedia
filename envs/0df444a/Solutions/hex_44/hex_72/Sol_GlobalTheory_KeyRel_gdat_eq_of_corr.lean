-- Prove2me | solution 1 for GlobalTheory.KeyRel.gdat_eq_of_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:37.328186+00:00
-- url     : https://prove2.me/submissions/9e2175fd-12b5-4b27-84dc-0410e44f51f0

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowDoubleCosetEqIffIsometriesStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
import Theorems.hex_13.hex_24.Thm_GlobalTheory_KeyRel_sup_eq_of_corr
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KeyRel
variable {D : D7}
namespace GlobalTheory.KeyRel
theorem _root_.solution {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') (M N : LV D)
    (h1 : ∀ x ∈ Lrep M F, ∃ y ∈ Lrep N F, x - y ∈ Xsp F)
    (h2 : ∀ y ∈ Lrep N F, ∃ x ∈ Lrep M F, x - y ∈ Xsp F)
    (h3 : ∀ x ∈ Lrep M F', ∃ y ∈ Lrep N F', x - y ∈ Xsp F')
    (h4 : ∀ y ∈ Lrep N F', ∃ x ∈ Lrep M F', x - y ∈ Xsp F')
    (h5 : ∀ l ∈ Lrep M F, ∀ l' ∈ Lrep M F', l - l' ∈ NgX M (gS D) F F' →
      ∃ m ∈ Lrep N F, ∃ m' ∈ Lrep N F', l - m ∈ Xsp F ∧ l' - m' ∈ Xsp F' ∧ m - m' ∈ NgX N (gS D) F F')
    (h6 : ∀ m ∈ Lrep N F, ∀ m' ∈ Lrep N F', m - m' ∈ NgX N (gS D) F F' →
      ∃ l ∈ Lrep M F, ∃ l' ∈ Lrep M F', l - m ∈ Xsp F ∧ l' - m' ∈ Xsp F' ∧ l - l' ∈ NgX M (gS D) F F') :
    gdat F F' M = gdat F F' N := by
  unfold gdat
  rw [sup_eq_of_corr F M N h1 h2, sup_eq_of_corr F' M N h3 h4]
  congr 2
  ext p
  constructor
  · rintro ⟨l', hl', l, hl, e1, e2, e3⟩
    obtain ⟨m, hm, m', hm', d1, d2, d3⟩ := h5 l hl l' hl' e3
    refine ⟨m', hm', m, hm, ?_, ?_, d3⟩
    · have : p.1 - m' = (p.1 - l') + (l' - m') := by abel
      rw [this]; exact add_mem e1 d2
    · have : p.2 - m = (p.2 - l) + (l - m) := by abel
      rw [this]; exact add_mem e2 d1
  · rintro ⟨m', hm', m, hm, e1, e2, e3⟩
    obtain ⟨l, hl, l', hl', d1, d2, d3⟩ := h6 m hm m' hm' e3
    refine ⟨l', hl', l, hl, ?_, ?_, d3⟩
    · have : p.1 - l' = (p.1 - m') - (l' - m') := by abel
      rw [this]; exact sub_mem e1 d2
    · have : p.2 - l = (p.2 - m) - (l - m) := by abel
      rw [this]; exact sub_mem e2 d1
end GlobalTheory.KeyRel
