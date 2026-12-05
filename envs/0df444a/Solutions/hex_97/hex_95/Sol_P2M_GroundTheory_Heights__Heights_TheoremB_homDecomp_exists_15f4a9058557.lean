-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_homDecomp_exists_15f4a9058557
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:38.714191+00:00
-- url     : https://prove2.me/submissions/057c264c-5ca7-44d3-9850-5350547f12d3

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_ce.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PLimitsExist
import Theorems.hex_ad.hex_21.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvAboveTop_full_bbf36404d2ce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
theorem solution {d : IndexData} {F : XPoly d} (hF : F.IsHomogeneous (d.D + 1)) :
    ∃ Q : ℕ → Fin d.f → XPoly d, IsHomDecomp d F Q := by
  obtain ⟨Q, hQh, hQ⟩ :=
    RestTerms.CoinvAboveTop.full ℚ d.f d.N (d.D + 1) F hF (Nat.lt_succ_self _)
  exact ⟨Q, hF, fun k _ τ => hQh k τ, hQ⟩
