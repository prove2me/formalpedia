-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlobApprox.lat_bmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:40.618477+00:00
-- url     : https://prove2.me/submissions/f31314db-2f94-483d-8b82-0dbeab535d03

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {K : Type*} [CommRing K] (I : Subring K)
variable {I}
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution {t c b x : K} (hb : t * b ∈ I) (hx : x ∈ lat I (t * c)) : b * x ∈ lat I c := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨t * b * y, I.mul_mem hb hy, by ring⟩
end Formalism.L2.SG.Pf.TupGlobApprox
