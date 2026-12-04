-- Prove2me | solution 1 for GlobalTheory.FlagZ.flagPt_eq_iff_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:13:07.789595+00:00
-- url     : https://prove2.me/submissions/ef0030f2-b46f-48a7-af67-6dad996b68c5

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Theorems.hex_2b.hex_7b.Thm_GlobalTheory_FlagZ_inv_mul_apply_eq_zero_of_minor
import Theorems.hex_25.hex_d8.Thm_GlobalTheory_FlagZ_flagPt_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ
namespace GlobalTheory.FlagZ
theorem _root_.solution : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)) (A : Type)
    [CommRing A] (g h : ι → GL (Fin N) A),
    flagPt a l g = flagPt a l h ↔ ∀ τ i j, Below a l τ i j → ((g τ)⁻¹ * h τ).1 i j = 0 := by
  intro ι κ _ _ N a l A _ g h
  constructor
  · rintro e _ i j ⟨k, rfl, hj, hi⟩
    obtain ⟨u, hu⟩ := (flagPt_eq_iff a l g h).1 e k
    exact inv_mul_apply_eq_zero_of_minor _ _ _ u hu i j hj hi
  · intro H
    have := flagPt_mul a l g (g⁻¹ * h) fun k i j hj hi => H (a k) i j ⟨k, rfl, hj, hi⟩
    rw [mul_inv_cancel_left] at this
    exact this.symm
end GlobalTheory.FlagZ
