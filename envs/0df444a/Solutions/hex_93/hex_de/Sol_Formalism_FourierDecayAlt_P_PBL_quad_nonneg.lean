-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.quad_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:21.273603+00:00
-- url     : https://prove2.me/submissions/ad73b7ab-be41-4215-924c-ec332d1dfe7a

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_4e.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBA_psd_iff_qf
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {α : Type} {Y : Finset α} {k : α → α → ℂ} (hk : TB.PSDOn Y k) (c : α → ℂ) :
    0 ≤ (∑ p ∈ Y, ∑ q ∈ Y, c p * conj (c q) * k p q).re := by
  have h := ((PBA.psd_iff_qf Y k).1 hk).2 (fun p => conj (c p))
  unfold PBA.qf at h
  have e : (∑ p ∈ Y, ∑ q ∈ Y, conj (conj (c p)) * k p q * conj (c q)) =
      ∑ p ∈ Y, ∑ q ∈ Y, c p * conj (c q) * k p q := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.conj_conj]; ring
  rw [e] at h
  exact h
end Formalism.FourierDecayAlt.P.PBL
