-- Prove2me | solution 1 for GlobalTheory.PolFan.Mark.SplitPull.apply_eq_zero_of_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:22:51.415547+00:00
-- url     : https://prove2.me/submissions/c9f3bad0-c1e6-4c77-84f1-7e0790ec3450

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMarkedBalancedIntFormPullbackIffSplitSurjectio
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark GlobalTheory.PolFan.Mark.SplitPull
theorem _root_.solution {X : Type} [AddCommGroup X] {x : LinearMap.BilinForm ℤ X}
    (hs : ∀ y z, x y z = x z y) (hp : ∀ y, 0 ≤ x y y) {d : X} (hd : x d d = 0) (z : X) : x d z = 0 := by
  have key : ∀ n : ℤ, 0 ≤ 2 * n * x d z + x z z := by
    intro n
    have h := hp (n • d + z)
    simp only [map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hd, hs z d] at h
    linarith
  by_contra hc
  have h1 := key (-(x d z) * (x z z + 1))
  have h2 : 0 < (x d z) ^ 2 := by positivity
  have h3 := hp z
  nlinarith
