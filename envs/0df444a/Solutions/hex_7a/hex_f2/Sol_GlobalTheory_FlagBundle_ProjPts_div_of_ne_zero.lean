-- Prove2me | solution 1 for GlobalTheory.FlagBundle.ProjPts.div_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:25:29.323267+00:00
-- url     : https://prove2.me/submissions/159131b5-6e31-47db-8262-2690e8f8a46e

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_0a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModel
import Theorems.hex_ab.hex_e5.Thm_GlobalTheory_Adelic_LinSys_val_ne_zero_iff
import Theorems.hex_1b.hex_c1.Thm_GlobalTheory_ZH_RatModel_Div_div_iff_isUnit
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_ZH_RatModel_val_ne_zero_iff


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
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.ProjPts
open GlobalTheory.ZH.RatModel GlobalTheory.Points
variable {F Ω Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
  {M : RatModel F Ω} {M' : RatModel F Ω'} {φ : Ω →ₐ[F] Ω'} {f : M'.Z ⟶ M.Z}
variable {K : Type} [Field K]
namespace GlobalTheory.FlagBundle.ProjPts
theorem _root_.solution {J : Type} {t : J → Ω} {p : Sp K ⟶ M.Z} {c : J → K} {i k : J} (hi : c i ≠ 0)
    (hk : M.Div t k (p (IsLocalRing.closedPoint K))) (h : ∀ j, c j = c k * M.val p (t j / t k)) :
    M.Div t i (p (IsLocalRing.closedPoint K)) ∧ ∀ j, M.val p (t j / t i) = c j / c i := by
  have hr := range_eq_singleton p (IsLocalRing.closedPoint K)
  have h0 : M.val p (t i / t k) ≠ 0 := right_ne_zero_of_mul (h i ▸ hi)
  have hd : M.Div t i (p (IsLocalRing.closedPoint K)) :=
    (hk.div_iff_isUnit i).2 ((val_ne_zero_iff hr ⟨_, hk.2 i⟩).1 h0)
  refine ⟨hd, fun j => ?_⟩
  have e := val_mul (specializes_of_range_eq hr) (hd.2 j) (hk.2 i)
  rw [div_mul_div_cancel₀ hd.1] at e
  rw [eq_div_iff hi, h j, h i, e]
  ring
end GlobalTheory.FlagBundle.ProjPts
