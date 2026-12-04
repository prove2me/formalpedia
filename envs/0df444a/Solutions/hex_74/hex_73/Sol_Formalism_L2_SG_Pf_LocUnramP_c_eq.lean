-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramP.c_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:00:47.800799+00:00
-- url     : https://prove2.me/submissions/25305b38-1d77-4f35-aede-6426520d373f

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
namespace Formalism.L2.SG.Pf.LocUnramP
theorem _root_.solution (θ : D.host.E) (c tr nm : 𝓞 D.host.F) (hc : ((c : D.host.F) : D.host.E) = (θ - D.conjF θ) ^ 2)
    (htr : ((tr : D.host.F) : D.host.E) = θ + D.conjF θ) (hnm : ((nm : D.host.F) : D.host.E) = θ * D.conjF θ) :
    (D.s.atP p).ιF (c : D.host.F) =
      (D.s.atP p).ιF (tr : D.host.F) ^ 2 - 4 * (D.s.atP p).ιF (nm : D.host.F) := by
  have hE : ((c : D.host.F) : D.host.E) =
      ((tr : D.host.F) : D.host.E) ^ 2 - 4 * ((nm : D.host.F) : D.host.E) := by
    rw [hc, htr, hnm]; ring
  have hF : (c : D.host.F) = (tr : D.host.F) ^ 2 - 4 * (nm : D.host.F) := by
    first
    | exact_mod_cast hE
    | exact Subtype.ext (by push_cast; exact hE)
  rw [hF, map_sub, map_pow, map_mul, map_ofNat]
end Formalism.L2.SG.Pf.LocUnramP
