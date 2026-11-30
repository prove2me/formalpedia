-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgHe.Frame.degree_sub_lt_of_nextCoeff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:29.407355+00:00
-- url     : https://prove2.me/submissions/38d1284a-3dcf-4ec6-9754-3e00d9833ab9

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_f1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionDiagonalIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHe GlobalTheory.CompanionTheory.RgHe.Frame
open Polynomial
namespace GlobalTheory.CompanionTheory.RgHe.Frame
theorem _root_.solution {p q : ℝ[X]} {m : ℕ} (hp : p.Monic) (hq : q.Monic)
    (hpd : p.natDegree = m + 1) (hqd : q.natDegree = m + 1) (hn : p.nextCoeff = q.nextCoeff) :
    (p - q).degree < (m : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_sub]
  rcases hk.eq_or_lt with rfl | hk'
  · have h1 : p.nextCoeff = p.coeff m := by
      rw [nextCoeff_of_natDegree_pos (by omega), hpd]; rfl
    have h2 : q.nextCoeff = q.coeff m := by
      rw [nextCoeff_of_natDegree_pos (by omega), hqd]; rfl
    rw [← h1, ← h2, hn, sub_self]
  · rcases (Nat.succ_le_of_lt hk').eq_or_lt with rfl | hk''
    · have h1 := hp.coeff_natDegree
      have h2 := hq.coeff_natDegree
      rw [hpd] at h1
      rw [hqd] at h2
      rw [h1, h2, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
        sub_zero]
end GlobalTheory.CompanionTheory.RgHe.Frame
