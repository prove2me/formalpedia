-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.T2.propLocGK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:18:52.527147+00:00
-- url     : https://prove2.me/submissions/142480ba-abd7-4978-aee2-07ef89194e31

import Definitions.hex_d3.hex_57.Def_Formalism_WachLatticeTwists_CupProductVanishing_Statement
import Definitions.hex_6d.hex_dd.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocContBK
import Definitions.hex_18.hex_2b.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_PropLocGKOf
import Theorems.hex_b6.hex_3e.Thm_Formalism_RepresentationBoundsCohomology_T2_compat
import Theorems.hex_ad.hex_3a.Thm_Formalism_RepresentationBoundsCohomology_JT_propLocContBK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG (KO annih)
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.T2
namespace Formalism.RepresentationBoundsCohomology.T2
theorem _root_.solution (h1 : StatFinGK) (h2 : StatRatGK) (h3 : StatIntGK) : StatPropLocGK := by
  intro p _ K O _ _ _ _ _ _ _ VT VT' _ _ _ _ _ _ _ _ _ _ _ _ _ _ D HfV HfV' ℓ e' ι₁ ι₂ P Q hK hO hF hD hi hiF hc hBK hsat hP hQ
  exact propLocContBK O (GK p K) VT VT' D HfV HfV' (pairF D) ℓ e' ι₁ ι₂ P Q hD.lat hD.perf
    (h1 p K O VT VT' D hK hO hD) hc hBK hsat (h2 p K O VT VT' D hK hO hF hD hiF)
    (compat O (GK p K) VT VT' D hc) (h3 p K O VT VT' D hK hO hF hD hi) hP hQ
end Formalism.RepresentationBoundsCohomology.T2
