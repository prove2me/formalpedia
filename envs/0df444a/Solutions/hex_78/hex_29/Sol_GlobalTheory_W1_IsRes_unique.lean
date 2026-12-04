-- Prove2me | solution 1 for GlobalTheory.W1.IsRes.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:17:12.85427+00:00
-- url     : https://prove2.me/submissions/7ceaabad-e478-4436-aea5-80e459f7ae31

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_84.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FracZeroOfPos
import Theorems.hex_3b.hex_dc.Thm_GlobalTheory_W1_frac_surjective
import Theorems.hex_d4.hex_b5.Thm_GlobalTheory_W1_IsRes_top_form
import Theorems.hex_72.hex_56.Thm_GlobalTheory_W1_IsRes_apply_frac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.W1
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {d : ℕ}
open GlobalTheory.W1.IsRes
variable {B : Type} [CommRing B] [Algebra ℂ B] {s : Fin d → B} {e : B →ₐ[ℂ] MvPowerSeries (Fin d) ℂ}
  {ρ : LC s (Om ℂ B d) →ₗ[ℂ] ℂ}
namespace GlobalTheory.W1.IsRes
theorem _root_.solution {ρ' : LC s (Om ℂ B d) →ₗ[ℂ] ℂ} (hρ : IsRes s e ρ) (hρ' : IsRes s e ρ') : ρ = ρ' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨ω, k, rfl⟩ := frac_surjective s x
  rw [← frac_prod_smul s ω k]
  obtain ⟨h, hh⟩ := hρ.top_form ((∏ l, s l) • ω)
  rw [hh, hρ.apply_frac, hρ'.apply_frac]
end GlobalTheory.W1.IsRes
