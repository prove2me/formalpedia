-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma.GamEq.gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:06:57.727387+00:00
-- url     : https://prove2.me/submissions/47af0255-cecb-4878-bcd6-af2b6c20ac18

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_ed.hex_42.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrincipalCongruenceGamma
import Theorems.hex_1c.hex_43.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PrincipalCongruenceGamma_GamEqAt_gamAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.L2.Pj
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma
namespace GamEq
theorem _root_.solution {T : Core D} (h : GamEq T) : Gam T := fun j hj σ hσ => (h j hj σ hσ).gamAt
end GamEq
end GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma
