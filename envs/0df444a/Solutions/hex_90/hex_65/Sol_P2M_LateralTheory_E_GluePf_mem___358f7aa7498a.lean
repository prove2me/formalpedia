-- Prove2me | solution 1 for P2M_LateralTheory_E_GluePf_mem___358f7aa7498a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:25:51.062334+00:00
-- url     : https://prove2.me/submissions/f6bfced7-2363-4024-a601-e4b9316f42a6

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf
namespace LateralTheory.E.GluePf
theorem _root_.solution {X : Scheme.{0}} (U : X.Opens) (p : U) : U.ι p ∈ U := by
  have : U.ι p ∈ Set.range U.ι := ⟨p, rfl⟩
  rwa [Scheme.Opens.range_ι] at this
end LateralTheory.E.GluePf
