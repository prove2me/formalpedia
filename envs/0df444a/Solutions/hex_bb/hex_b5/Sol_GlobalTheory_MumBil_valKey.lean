-- Prove2me | solution 1 for GlobalTheory.MumBil.valKey
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:21:02.896931+00:00
-- url     : https://prove2.me/submissions/bea07277-2b64-4130-9bea-b46ef164c039

import Mathlib
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumBil
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
namespace GlobalTheory.MumBil
theorem _root_.solution {U : Type} [CommGroup U] {r : ℕ} (F G' : Fin r → U) (H : Fin r → Fin r → U) (m n : Fin r → ℤ)
    (hG : ∀ k, G' k = F k) (hH : ∀ k l, H l k = H k l) :
    (∏ k, F k ^ m k) * ∏ k, ((G' k)⁻¹ * ∏ l, H l k ^ n l) ^ m k = ∏ k, ∏ l, H k l ^ (m k * n l) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hG, mul_zpow, inv_zpow', ← _root_.mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, _root_.one_mul, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun l _ => by rw [hH, ← zpow_mul, mul_comm (n l)]
end GlobalTheory.MumBil
