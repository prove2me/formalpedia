-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.soft_height_bound_segment_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:04:08.099671+00:00
-- url     : https://prove2.me/submissions/16aa83c9-23b4-4386-ab87-f16a5de55bf6

import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
import Theorems.hex_0f.hex_14.Thm_Formalism_MainNotions_ColumnSystems_Pf_softHseg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (S : UniformizedDVR X.p O) (hS : S.SqP) (j : Fin (numSeg X.TT)) (i : Fin (BDk C0 CE1 CE2 mu X β j).T.t) :
    SoftOK S.w (hTop O X (l2x C0 CE1 CE2 mu X β j i) ^ l2P C0 CE1 CE2 mu X β j i) (l2P C0 CE1 CE2 mu X β j i)
      (EhatT O X (l2x C0 CE1 CE2 mu X β j i) (l2P C0 CE1 CE2 mu X β j i))
      (fun l => l2P C0 CE1 CE2 mu X β j i * dgH (l2x C0 CE1 CE2 mu X β j i) l) :=
  softHseg S hS C0 CE1 CE2 j _
end Formalism.MainNotions.ColumnSystems.Pf
