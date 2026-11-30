-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wj_smul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:54:36.190331+00:00
-- url     : https://prove2.me/submissions/60016f68-6e19-4a46-a387-2b805cc92eb5

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_a8.hex_10.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SymmetricFamilySpan
import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {w : O} {j : ℕ} {P : MvPolynomial σ (KK O)} (h : InWj w P j) (e : ℕ) :
    InWj w ((w ^ e) • P) (j + e) := by
  intro m
  obtain ⟨a, ha⟩ := h m
  exact ⟨a, by rw [coeff_smul, ha, Algebra.smul_def, ← map_mul]; congr 1; ring⟩
end Formalism.MainNotions.ColumnSystems.Pf
