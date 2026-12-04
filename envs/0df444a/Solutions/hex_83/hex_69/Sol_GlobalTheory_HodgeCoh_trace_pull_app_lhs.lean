-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.trace_pull_app_lhs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:39:57.908114+00:00
-- url     : https://prove2.me/submissions/1b884769-2193-49f7-a5c8-93b4cbd7dcec

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_63.hex_9c.Thm_GlobalTheory_HodgeCoh_omegaPull_toOmega
import Theorems.hex_a2.hex_ac.Thm_GlobalTheory_HodgeCoh_toOm_apply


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
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (hf : f ≫ s = s') (V : X.Opens) (j : ℕ)
    {U : X.Opens} (hU : IsAffineOpen U) (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j) :
    (omegaTrace hf j ≫ omegaPull (f := V.ι) (s' := V.ι ≫ s) rfl j).app U
        (toOm s' j (f ⁻¹ᵁ U) (b' • formPull hf U j x)) = toOm (V.ι ≫ s) j (V.ι ⁻¹ᵁ U)
          (appSec s (V.ι ≫ s) V.ι U (secTrace s s' hU b') •
            formPull (f := V.ι) (s' := V.ι ≫ s) rfl U j x) := by
  rw [Scheme.Modules.Hom.comp_app]
  change (omegaPull (f := V.ι) (s' := V.ι ≫ s) rfl j).val.app (op U)
    ((omegaTrace hf j).app U (toOm s' j (f ⁻¹ᵁ U) (b' • formPull hf U j x))) = _
  rw [omegaTrace_toOm_smul_formPull hf j hU, toOm_apply, omegaPull_toOmega, formPull_smul]
  rfl
end GlobalTheory.HodgeCoh
