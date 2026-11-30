-- Prove2me | solution 1 for Formalism.L2.G.Model.dualInclusionLattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:38:13.469842+00:00
-- url     : https://prove2.me/submissions/4028f0a1-7bcd-4c49-baed-9264502821c0

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Theorems.hex_47.hex_c4.Thm_Formalism_MainNotions_G_LatticeSystems_lb_H_le_Re
import Theorems.hex_d8.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_lb_edgeLat_of_basis
import Theorems.hex_22.hex_89.Thm_Formalism_MainNotions_G_LatticeSystems_restEdgeBasis
import Theorems.hex_22.hex_48.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_lb_Hdual_le_Re__bd5b1cbc140e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution : DualHeightInclusion := by
  intro p n' W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w h m r lam0 hd e he
  exact ⟨lb_H_le_Re (mkG h m r lam0 hd) (0 : Fin 1) (lb_edgeLat_of_basis _ _ (restEdgeBasis _ _)) e he,
    lb_Hdual_le_Re' (mkG h m r lam0 hd) (0 : Fin 1) (lb_edgeLat_of_basis _ _ (restEdgeBasis _ _)) e he⟩
end Formalism.L2.G.Model
