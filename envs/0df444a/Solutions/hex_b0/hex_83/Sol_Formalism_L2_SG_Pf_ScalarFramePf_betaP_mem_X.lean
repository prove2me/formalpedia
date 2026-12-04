-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.betaP_mem_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:05:13.214144+00:00
-- url     : https://prove2.me/submissions/3c16da10-d6d1-4cd2-94d3-75dcdc96e732

import Mathlib
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_2b.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfB
import Theorems.hex_d4.hex_aa.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_bc
import Theorems.hex_ea.hex_32.Thm_Formalism_L2_SG_Pf_ScalarFramePf_bcP_mem_X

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
variable {D : D7} (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (u v : Fin (D.R.rS + 1) → (VS D).V)
    (c : Fin (D.R.rS + 1) → (D.s.atP p).Ep) (hc : ∀ a, IsUnit (c a))
    (hmap : ∀ a : Fin D.R.rS, β (u a.castSucc) ∈
      Submodule.span D.host.E (Set.range fun b : Fin D.R.rS => v b.castSucc))
    {x : Vp D p} (hx : x ∈ (locH Z p).X (fun a => c a • baseChange₂ D p (u a))) :
    betaP p β x ∈ (locH Z p).X (fun a => c a • baseChange₂ D p (v a)) := by
  show betaP p β x ∈ Submodule.span (D.s.atP p).Ep
    (Set.range fun a : Fin D.R.rS => c a.castSucc • baseChange₂ D p (v a.castSucc))
  replace hx : x ∈ Submodule.span (D.s.atP p).Ep
      (Set.range fun a : Fin D.R.rS => c a.castSucc • baseChange₂ D p (u a.castSucc)) := hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    show betaP p β (c a.castSucc • baseChange₂ D p (u a.castSucc)) ∈ _
    rw [map_smul, betaP_bc]
    exact Submodule.smul_mem _ _ (bcP_mem_X Z p v c hc (hmap a))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul e y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
end Formalism.L2.SG.Pf.ScalarFramePf
