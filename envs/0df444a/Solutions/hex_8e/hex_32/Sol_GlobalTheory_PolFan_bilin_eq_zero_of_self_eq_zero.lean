-- Prove2me | solution 1 for GlobalTheory.PolFan.bilin_eq_zero_of_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:20:48.306651+00:00
-- url     : https://prove2.me/submissions/d29d2aa6-61f2-4239-83e3-05ebdbb0c911

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
theorem _root_.solution {X : Type} [AddCommGroup X] (β : LinearMap.BilinForm ℤ X)
    (hs : ∀ y z, β y z = β z y) (hn : ∀ y, 0 ≤ β y y) {x : X} (hx : β x x = 0) (y : X) : β x y = 0 := by
  have key : ∀ n : ℤ, 0 ≤ 2 * n * β x y + β y y := by
    intro n
    have h := hn (n • x + y)
    simp only [map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx, hs y x] at h
    linarith
  by_contra hc
  have h1 := key (-(β x y) * (β y y + 1))
  have h2 : 0 < (β x y) ^ 2 := by positivity
  have h3 := hn y
  nlinarith
