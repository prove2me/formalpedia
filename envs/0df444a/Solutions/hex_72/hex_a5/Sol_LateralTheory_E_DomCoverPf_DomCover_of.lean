-- Prove2me | solution 1 for LateralTheory.E.DomCoverPf.DomCover_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:40:15.180209+00:00
-- url     : https://prove2.me/submissions/6e6fada5-26ef-417d-9564-77a469c22460

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_02.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonDenom
import Definitions.hex_79.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailTer
import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Theorems.hex_6a.hex_35.Thm_LateralTheory_E_DomCoverPf_aicFrac
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
import Theorems.hex_25.hex_93.Thm_UpperTheory_Reformulated_B_Qn19_aicFrac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.DomCoverPf
namespace LateralTheory.E.DomCoverPf
theorem _root_.solution (h2 : IdemCover) : t_E3Cut.DomCover := by
  intro C hC
  obtain ⟨D, g, hi, hs, hr⟩ := h2 C
  refine ⟨D, g, hi, hs, fun r _ => ⟨(hr r).1, ?_⟩⟩
  exact aicFrac C (Localization.AtPrime r) ((algebraMap D (Localization.AtPrime r)).comp g.hom) hC (hr r).2
end LateralTheory.E.DomCoverPf
