-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.extension_case_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:42:23.687195+00:00
-- url     : https://prove2.me/submissions/4f1e3cee-13f1-411a-ab20-2a8b9adfe766

import Definitions.hex_ff.hex_68.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_ExtInputNA
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA
import Definitions.hex_44.hex_bf.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_CompositionCaseA
import Theorems.hex_25.hex_b7.Thm_Formalism_RepresentationBoundsCohomology_JN_x_kills_case_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatExtA := by
  intro ℓ _ A A₀ _ _ _ _ S B Δ _ _ _ IB ι _ pr D _ _ _ _ W M₀ D' _ _ _ _ V Hh _ _ cl Hf M h H hℓ hs hR
    hD hP2 hP5 hL hM hH hcard hΔ hE κ hκ
  obtain ⟨X, Dp, Dt, i1, i2, i3, i4, i5, i6, i7, i8, Wp, Wt, E, ρp, ρt, Jp, Jt, p2p, p2t, p5p, p5t,
    lp, lt, p6, -, -, ⟨d1, d2, d3⟩, hF, hdict⟩ := hE κ hκ
  exact ⟨X, x_kills_case_a ℓ A A₀ S B Δ IB ι pr D Dp Dt W Wp Wt E M h M₀ H ρp ρt X.Dp X.Dt X.Wp X.Wt
    X.S.π Jp Jt hℓ hs hR hD hP2 p2p p2t hP5 p5p p5t hL lp lt p6 hM hH hcard hΔ d1 d2 d3 hF, hdict⟩
end Formalism.RepresentationBoundsCohomology.JN
