-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.compP_mem_intPol
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:53:49.415185+00:00
-- url     : https://prove2.me/submissions/afe146f6-5a2e-4f35-b693-83d7531a6dbf

import Definitions.hex_eb.hex_ba.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementE
import Definitions.hex_3d.hex_85.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_FiltrationBotHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_ResInto
import Definitions.hex_fb.hex_ac.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_MulEarlyLettersModP
import Theorems.hex_64.hex_44.Thm_Formalism_CountingSumsFrames_coeff_compP
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_c1.hex_3b.Thm_Formalism_InvariantFactorPaths_L4_intPol_iff_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply



set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution {p : ℕ} [Fact p.Prime] {σ : Type} (Pr : (σ →₀ ℕ) → Prop) (x : MvPolynomial σ ℚ_[p])
    (hx : x ∈ IntPol p σ) : compP Pr x ∈ IntPol p σ := by
  classical
  rw [intPol_iff_norm] at hx ⊢
  intro m
  rw [coeff_compP]
  split_ifs
  · exact hx m
  · simp
end Formalism.InvariantFactorPaths.L4
