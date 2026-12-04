-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.pushRestrict_app_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:05:29.593549+00:00
-- url     : https://prove2.me/submissions/5665511e-2b4d-469f-8fed-77522dc4566f

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_de.hex_78.Thm_GlobalTheory_HodgeCoh_formRes_formPull_smul
import Theorems.hex_6a.hex_70.Thm_GlobalTheory_HodgeCoh_pushRestrict_app
import Theorems.hex_63.hex_9c.Thm_GlobalTheory_HodgeCoh_omegaPull_toOmega
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} (hf : f ≫ s = s') (V : X.Opens)
    (hg : f ∣_ V ≫ V.ι ≫ s = (f ⁻¹ᵁ V).ι ≫ s') (j : ℕ) (U : X.Opens)
    (hle : (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ U))
    (b' : Sec s' (f ⁻¹ᵁ U)) (x : OmU s U j) :
    (pushRestrict s' f V j).app U (toOm s' j (f ⁻¹ᵁ U) (b' • formPull hf U j x)) =
      toOm ((f ⁻¹ᵁ V).ι ≫ s') j ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U))
        (Sec.res ((f ⁻¹ᵁ V).ι ≫ s') hle
          (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U) b') •
          formPull hg (V.ι ⁻¹ᵁ U) j (formPull (f := V.ι) (s' := V.ι ≫ s) rfl U j x)) := by
  refine (pushRestrict_app s' f V j U hle _).trans ?_
  change (Omega ((f ⁻¹ᵁ V).ι ≫ s') j).presheaf.map (homOfLE hle).op
    ((omegaPull (f := (f ⁻¹ᵁ V).ι) (s' := (f ⁻¹ᵁ V).ι ≫ s') rfl j).val.app (op (f ⁻¹ᵁ U))
      ((toOmega s' j).app (op (f ⁻¹ᵁ U)) (b' • formPull hf U j x))) = _
  rw [omegaPull_toOmega]
  refine (res_toOm ((f ⁻¹ᵁ V).ι ≫ s') j hle (formPull (f := (f ⁻¹ᵁ V).ι)
    (s' := (f ⁻¹ᵁ V).ι ≫ s') rfl (f ⁻¹ᵁ U) j (b' • formPull hf U j x))).trans ?_
  exact congrArg (toOm ((f ⁻¹ᵁ V).ι ≫ s') j ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)))
    (formRes_formPull_smul hf V hg j U hle b' x)
end GlobalTheory.HodgeCoh
