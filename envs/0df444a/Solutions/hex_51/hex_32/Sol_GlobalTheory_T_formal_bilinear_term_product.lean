-- Prove2me | solution 1 for GlobalTheory.T.formal_bilinear_term_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:30:35.946124+00:00
-- url     : https://prove2.me/submissions/900b5cc6-d837-4dde-b7f0-dedc2dc45323

import Mathlib
import Definitions.hex_ff.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProduct
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Theorems.hex_ec.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Conj_BilCalc_bil_calc
import Theorems.hex_fc.hex_e0.Thm_PositivityTheory_HtPt_Ca_bil_calc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (f g : PS R 2 d) (φ ψ : Pt R 1 d), AxOne f → AxOne g → (∀ i, constantCoeff (φ i) = 0) → (∀ i, constantCoeff (ψ i) = 0) → AxOne (f * g) ∧ (∀ m, bil (f * g) m 1 = bil f m 1 + bil g m 1) ∧ (∀ n, bil (f * g) 1 n = bil f 1 n + bil g 1 n) ∧ AxOne (ev (n := 2) ![comp1 φ (pt R d 0), comp1 ψ (pt R d 1)] f) ∧ bil (ev (n := 2) ![comp1 φ (pt R d 0), comp1 ψ (pt R d 1)] f) 1 1 = (lin φ 1).transpose * bil f 1 1 * lin ψ 1 ∧ (∀ m n, bil (ev (n := 2) ![pt R d 1, pt R d 0] f) m n = (bil f n m).transpose) ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → bil (ev (n := 2) ![ptPow R d m 0, ptPow R d n 1] f) m n = bil f 1 1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.BilCalc.bil_calc | exact GlobalTheory.CompanionTheory.Ar.Conj.BilCalc.bil_calc | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.BilCalc.bil_calc <;> assumption)
end _root_.GlobalTheory.T
