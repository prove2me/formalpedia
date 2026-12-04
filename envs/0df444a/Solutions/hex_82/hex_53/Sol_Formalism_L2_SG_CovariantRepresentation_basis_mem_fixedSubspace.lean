-- Prove2me | solution 1 for Formalism.L2.SG.CovariantRepresentation.basis_mem_fixedSubspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:56:02.943315+00:00
-- url     : https://prove2.me/submissions/a85a243d-a6e8-40bf-a8ca-a584b8bf20d0

import Mathlib
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_67.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovariantRepresentation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.KappaOffDiagonal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.CovariantRepresentation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V}
namespace Formalism.L2.SG.CovariantRepresentation
theorem _root_.solution (q : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ') (a : Fin D.R.rS) : X.eX a ∈ fixedSubspaceOfRepresentative X q := by
  unfold fixedSubspaceOfRepresentative FlagG.Xplus FlagG.X
  refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
  refine Submodule.subset_span ⟨a, ?_⟩
  show (X.Fu u).e a = X.eX a
  rw [X.Fu_e u]
end Formalism.L2.SG.CovariantRepresentation
