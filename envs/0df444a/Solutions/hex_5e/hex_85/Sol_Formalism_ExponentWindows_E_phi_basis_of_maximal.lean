-- Prove2me | solution 1 for Formalism.ExponentWindows.E.phi_basis_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:28:59.251253+00:00
-- url     : https://prove2.me/submissions/37e4bfd0-992b-4d37-b4fa-80640f849137

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_f3.hex_3a.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_phiBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open PolynomialValuationLemmas
namespace Formalism.ExponentWindows.E
theorem _root_.solution : PhiBasisOfMax := by
  intro O _ _ _ hc B h1 hl h3 k
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hspan : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O := hϖ.maximalIdeal_eq.symm
  haveI : IsAdicComplete (Ideal.span {ϖ}) O := by rw [hspan]; exact hc
  have hd : ϖ ∣ (B.ℓ : O) := by
    have hm : (B.ℓ : O) ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr hl
    rw [← hspan, Ideal.mem_span_singleton] at hm
    exact hm
  exact phiBasis hϖ.not_isUnit B hd h1 h3 k
end Formalism.ExponentWindows.E
