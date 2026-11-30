-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.wtot_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:35:11.742703+00:00
-- url     : https://prove2.me/submissions/85d258c4-ce67-41e0-9935-6845c2efbe58

import Definitions.hex_43.hex_59.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_LatDefs
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_30.hex_45.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_DerivativeKillsDegreeZero
import Theorems.hex_6c.hex_48.Thm_Formalism_InvariantFactorPaths_L4_dEarly_nonneg
import Theorems.hex_38.hex_2b.Thm_Formalism_InvariantFactorPaths_L4_dEarly_le_total
import Theorems.hex_ba.hex_0f.Thm_Formalism_InvariantFactorPaths_L4_wtot_monomial
import Theorems.hex_ed.hex_35.Thm_Formalism_InvariantFactorPaths_L4_isWt_supp
import Theorems.hex_fc.hex_dd.Thm_Formalism_InvariantFactorPaths_L4_wtX_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.GM.DimensionMonotonicity Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K s : ℕ}
variable (LL : Letters (K + 1)) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (c : ℤ)
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (hs : 1 ≤ s) (hv : LL.vec (Fin.last K) = true) (k0 : Fin q) (hk0 : K + 1 ≤ J k0)
    (hc : M k0 = ((c : ℤ) : WithTop ℤ)) (hcd : c < LL.total)
    (G : GlW ℚ_[p] (MvPolynomial (Fin (K + 1) × Fin (s + 1)) ℚ_[p]) (s + 1))
    (hcomp : ∀ μ x m, coeff m (G.comp μ x) = if wtX LL c m = μ then coeff m x else 0) :
    ∀ (μ ν : Fin (s + 1) → ℤ) (x y : MvPolynomial (Fin (K + 1) × Fin (s + 1)) ℚ_[p]), x ≠ 0 → y ≠ 0 →
      x ∈ Wtot p LL J M (Fin.last s) → y ∈ Wtot p LL J M (Fin.last s) → G.IsWt μ x → G.IsWt ν y →
      ∀ i, |ν i - μ i| ≤ ((4 * LL.total : ℕ) : ℤ) := by
  intro μ ν x y hx0 hy0 hxW hyW hxw hyw i
  obtain ⟨mx, hmx⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hx0)
  obtain ⟨my, hmy⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hy0)
  have hwx := isWt_supp LL c G hcomp μ x hxw mx hmx
  have hwy := isWt_supp LL c G hcomp ν y hyw my hmy
  obtain ⟨ox, hox, hmdx⟩ := wtot_monomial LL J M c hs hv k0 hk0 hc x hxW mx hmx
  obtain ⟨oy, hoy, hmdy⟩ := wtot_monomial LL J M c hs hv k0 hk0 hc y hyW my hmy
  have rx := wtX_range LL c hv mx ox hox hmdx i
  have ry := wtX_range LL c hv my oy hoy hmdy i
  rw [hwx] at rx
  rw [hwy] at ry
  have h1 := dEarly_le_total LL
  have h0 := dEarly_nonneg LL
  rw [abs_le]
  push_cast
  constructor <;> linarith [rx.1, rx.2, ry.1, ry.2]
end Formalism.InvariantFactorPaths.L4
