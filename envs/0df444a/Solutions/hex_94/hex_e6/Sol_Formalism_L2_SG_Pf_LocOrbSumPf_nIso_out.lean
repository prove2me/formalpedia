-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbSumPf.nIso_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:19:08.186679+00:00
-- url     : https://prove2.me/submissions/a1195704-949b-4192-82a6-253d00354df9

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocOrbSumPf
theorem _root_.solution (M : Loc.Model F E) {m : ℕ} (X : M.Mat (m + 1)) (c : M.Cls m) :
    M.nIso X (Quotient.out c) = if Quotient.mk (M.isoSetoid m) X = c then M.nAut c else 0 := by
  by_cases h : Quotient.mk (M.isoSetoid m) X = c
  · rw [if_pos h]
    have hn : Nonempty (M.Iso X (Quotient.out c)) :=
      Quotient.exact (s := M.isoSetoid m) (h.trans (Quotient.out_eq (s := M.isoSetoid m) c).symm)
    obtain ⟨φ⟩ := hn
    exact Nat.card_congr (isoComp M φ)
  · rw [if_neg h]
    refine Nat.card_eq_zero.2 (Or.inl ⟨fun φ => h ?_⟩)
    exact (Quotient.sound (s := M.isoSetoid m) (show Nonempty (M.Iso X (Quotient.out c)) from ⟨φ⟩)).trans
      (Quotient.out_eq (s := M.isoSetoid m) c)
end Formalism.L2.SG.Pf.LocOrbSumPf
