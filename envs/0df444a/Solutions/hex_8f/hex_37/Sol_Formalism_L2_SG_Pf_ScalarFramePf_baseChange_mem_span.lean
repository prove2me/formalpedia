-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.baseChange_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:11:50.093308+00:00
-- url     : https://prove2.me/submissions/84777323-35e7-4775-a1b1-f293310a126c

import Mathlib
import Definitions.hex_d6.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfC
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution {ι : Type} (v : ι → (VS D).V) {x : (VS D).V}
    (hx : x ∈ Submodule.span D.host.E (Set.range v)) :
    baseChange₂ D p x ∈ Submodule.span (D.s.atP p).Ep (Set.range fun i => baseChange₂ D p (v i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul e x _ hx => rw [baseChange_smul₂]; exact Submodule.smul_mem _ _ hx
end Formalism.L2.SG.Pf.ScalarFramePf
