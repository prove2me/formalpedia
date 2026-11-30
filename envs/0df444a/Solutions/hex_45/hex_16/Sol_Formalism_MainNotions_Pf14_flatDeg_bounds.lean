-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.flatDeg_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:15:12.938362+00:00
-- url     : https://prove2.me/submissions/6d6d9580-ce96-4bdd-8ece-399f90b7d859

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {n' m : ℕ} (hm : 2 ≤ m) {TT : Finset (Fin n')} {aT bT : Fin n' → ℤ} {cpp c0 : ℕ} {a : ℝ}
    (ha : 0 ≤ a) {lam0 : Fin n' → Fin (m + 1) → ℤ} (hW : tableLineDegreeFive.WeightHyp TT aT bT cpp c0 a lam0) (s : Fin n')
    (hs : s ∈ TT) : a ≤ (flatDeg lam0 s : ℝ) ∧ (flatDeg lam0 s : ℝ) ≤ 2 * a := by
  obtain ⟨hB, _, hW3⟩ := hW
  obtain ⟨h0, _, hmid⟩ := (hB s).1 hs
  obtain ⟨hA1, hA2, _⟩ := hW3 s hs
  have hv : ((1 : Fin (m + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (by omega : 1 < m + 1)
  have h1 := hmid 1 (by rw [hv]; omega) (by rw [hv]; omega)
  have hl1 := abs_le.mp h1
  have hc1 : ((lam0 s 1 : ℤ) : ℝ) ≤ cpp := by exact_mod_cast hl1.2
  have hc2 : -(cpp : ℝ) ≤ ((lam0 s 1 : ℤ) : ℝ) := by exact_mod_cast hl1.1
  have haT : ((lam0 s 0 : ℤ) : ℝ) = (aT s : ℝ) := by rw [h0]
  have hD : 0 ≤ lam0 s 0 - lam0 s 1 := by
    have : ((0 : ℤ) : ℝ) ≤ ((lam0 s 0 - lam0 s 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hcast : ((flatDeg lam0 s : ℕ) : ℝ) = ((lam0 s 0 : ℤ) : ℝ) - ((lam0 s 1 : ℤ) : ℝ) := by
    have e := Int.toNat_of_nonneg hD
    have e' : (((lam0 s 0 - lam0 s 1).toNat : ℤ) : ℝ) = ((lam0 s 0 - lam0 s 1 : ℤ) : ℝ) := by rw [e]
    push_cast at e'
    exact e'
  rw [hcast]
  constructor <;> linarith
end Formalism.MainNotions.Pf14
