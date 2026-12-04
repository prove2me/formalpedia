-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.RealDecompL.liftAtSomeC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:11:44.755694+00:00
-- url     : https://prove2.me/submissions/5deee3ba-8989-4682-9f36-f0c75168d0b5

import Mathlib
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Theorems.hex_be.hex_13.Thm_Formalism_L2_SG_Pf_RowForm_realDecomp_G_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompL
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.RowForm.RealDecompL
theorem _root_.solution (κ : TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
    (hAt : ∀ t : TermDef.Term D u u' (X.Fu u) (Y.what₂ u), t.G ≠ 0 → t.relevant → ∃ w, t.atPt w) :
    LiftAtSomeC X Y u u' κ := by
  intro R ρ s hs
  have hG : s.1.G ≠ 0 := realDecomp_G_ne (s := s.1) (h := s.2.1)
  exact hAt s.1.toTerm hG hs
end Formalism.L2.SG.Pf.RowForm.RealDecompL
