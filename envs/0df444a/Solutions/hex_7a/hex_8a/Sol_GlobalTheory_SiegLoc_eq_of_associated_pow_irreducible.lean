-- Prove2me | solution 1 for GlobalTheory.SiegLoc.eq_of_associated_pow_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:25:51.552127+00:00
-- url     : https://prove2.me/submissions/8c1298bd-88a3-4261-83fe-cb3e65c1de89

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_8a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfCoordinateSquares
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open GlobalTheory GlobalTheory.SiegLoc
theorem _root_.solution {W : Type} [CommRing W] [IsDomain W] {ϖ : W} (hϖ : Irreducible ϖ) {a b : ℕ}
    (h : Associated (ϖ ^ a) (ϖ ^ b)) : a = b := by
  have key : ∀ a b : ℕ, a ≤ b → Associated (ϖ ^ a) (ϖ ^ b) → a = b := by
    intro a b hab h
    obtain ⟨u, hu⟩ := h
    have hne : ϖ ^ a ≠ 0 := pow_ne_zero _ hϖ.ne_zero
    have hb : ϖ ^ b = ϖ ^ a * ϖ ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [hb] at hu
    have hu2 : (u : W) = ϖ ^ (b - a) := mul_left_cancel₀ hne hu
    have hunit : IsUnit (ϖ ^ (b - a)) := hu2 ▸ u.isUnit
    rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
    · omega
    · exact absurd ((isUnit_pow_iff hpos.ne').mp hunit) hϖ.not_isUnit
  rcases le_total a b with hab | hab
  · exact key a b hab h
  · exact (key b a hab h.symm).symm
