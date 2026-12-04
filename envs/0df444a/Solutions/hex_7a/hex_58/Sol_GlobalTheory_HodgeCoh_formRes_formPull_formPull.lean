-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.formRes_formPull_formPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:46:22.793509+00:00
-- url     : https://prove2.me/submissions/3d95fa6a-c745-480d-9d15-e7b5d9704aa8

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_c9.hex_ee.Thm_GlobalTheory_HodgeCoh_formRes_formPull_congr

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
theorem _root_.solution {k : Type} [CommRing k] {X Y Z W : Scheme.{0}}
    {s : X ⟶ Sp k} {sZ : Z ⟶ Sp k} {sW : W ⟶ Sp k} {t : Y ⟶ Sp k} {a : Y ⟶ Z} {b : Z ⟶ X}
    {c : Y ⟶ W} {d : W ⟶ X} (e : a ≫ b = c ≫ d) (hb : b ≫ s = sZ) (ha : a ≫ sZ = t)
    (hd : d ≫ s = sW) (hc : c ≫ sW = t) (U : X.Opens) (h : c ⁻¹ᵁ (d ⁻¹ᵁ U) ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U))
    (j : ℕ) (x : OmU s U j) :
    formRes t h j (formPull ha (b ⁻¹ᵁ U) j (formPull hb U j x)) =
      formPull hc (d ⁻¹ᵁ U) j (formPull hd U j x) := by
  have h1 : (a ≫ b) ≫ s = t := by rw [Category.assoc, hb, ha]
  have h2 : (c ≫ d) ≫ s = t := by rw [Category.assoc, hd, hc]
  rw [formPull_formPull hb ha h1 U j x, formPull_formPull hd hc h2 U j x]
  exact formRes_formPull_congr e h1 h2 U h j x
end GlobalTheory.HodgeCoh
