-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.MemVan.KilledIn.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:40:26.53153+00:00
-- url     : https://prove2.me/submissions/8509b931-1d13-4741-a00f-1c07bada208e

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Theorems.hex_2c.hex_0d.Thm_GlobalTheory_CompanionTheory_GE_MemVan_killedIn_zero
import Theorems.hex_11.hex_e3.Thm_GlobalTheory_CompanionTheory_GE_MemVan_KilledIn_add
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.MemVan
variable {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}} (φ : Y ⟶ PSpace R N)
variable {φ}
namespace GlobalTheory.CompanionTheory.GE.MemVan
namespace KilledIn
theorem _root_.solution {ι : Type*} (s : Finset ι) {n : ℕ} (g : ι → MvPolynomial (Fin (N + 1)) R)
    (hg : ∀ i ∈ s, KilledIn φ n (g i)) : KilledIn φ n (∑ i ∈ s, g i) := by
  exact Finset.sum_induction g (KilledIn φ n) (fun a b ha hb => ha.add hb) (killedIn_zero φ n) hg
end KilledIn
end GlobalTheory.CompanionTheory.GE.MemVan
