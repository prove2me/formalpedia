-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.trace_pull_app_rhs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:36:13.989279+00:00
-- url     : https://prove2.me/submissions/3d3e00d6-1f46-4f17-8985-587cdc2bb9d6

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_67.hex_69.Thm_GlobalTheory_HodgeCoh_pushRestrict_app_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k}
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (hf : f ≫ s = s') (V : X.Opens)
    (hg : f ∣_ V ≫ V.ι ≫ s = (f ⁻¹ᵁ V).ι ≫ s') (j : ℕ) {U : X.Opens}
    (hU' : IsAffineOpen (V.ι ⁻¹ᵁ U))
    (hle : (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ U))
    (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j) :
    (pushRestrict s' f V j ≫ (Scheme.Modules.pushforward V.ι).map (omegaTrace hg j)).app U
        (toOm s' j (f ⁻¹ᵁ U) (b' • formPull hf U j x)) = toOm (V.ι ≫ s) j (V.ι ⁻¹ᵁ U)
          (secTrace (f := f ∣_ V) (V.ι ≫ s) ((f ⁻¹ᵁ V).ι ≫ s') hU'
            (Sec.res ((f ⁻¹ᵁ V).ι ≫ s') hle
              (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U) b')) •
            formPull (f := V.ι) (s' := V.ι ≫ s) rfl U j x) := by
  rw [Scheme.Modules.Hom.comp_app]
  change (omegaTrace hg j).app (V.ι ⁻¹ᵁ U) ((pushRestrict s' f V j).app U
    (toOm s' j (f ⁻¹ᵁ U) (b' • formPull hf U j x))) = _
  rw [pushRestrict_app_smul hf V hg j U hle, omegaTrace_toOm_smul_formPull hg j hU']
end GlobalTheory.HodgeCoh
