-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.mem_span_of_frobenius_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:42:52.110821+00:00
-- url     : https://prove2.me/submissions/a18cd790-1f1c-4c11-81b0-270c9bb49d60

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Theorems.hex_ee.hex_23.Thm_Formalism_RepresentationBoundsCohomology_N2_descent_reduces_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatDescent := by
  intro ℓ _ A _ _ G D _ _ _ _ P s j hjs h
  have key : ∀ d i, i + d = s → P.Kills (algebraMap ℤ_[ℓ] A
      (∏ k ∈ Finset.Ioc i s, ((G.u : ℤ_[ℓ]) ^ k - 1)) * G.X ^ i) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      subst hi
      simpa using h
    | succ d ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have h2 := descent_reduces_level ℓ A G D P
        (∏ k ∈ Finset.Ioc (i + 1) s, ((G.u : ℤ_[ℓ]) ^ k - 1)) i h1
      have h3 : ∏ k ∈ Finset.Ioc i s, ((G.u : ℤ_[ℓ]) ^ k - 1) =
          (∏ k ∈ Finset.Ioc (i + 1) s, ((G.u : ℤ_[ℓ]) ^ k - 1)) * ((G.u : ℤ_[ℓ]) ^ (i + 1) - 1) := by
        rw [← Finset.prod_Ioc_consecutive _ (by omega : i ≤ i + 1) (by omega : i + 1 ≤ s),
          Nat.Ioc_succ_singleton, Finset.prod_singleton, mul_comm]
      rw [h3]
      exact h2
  exact key (s - j) j (by omega)
end Formalism.RepresentationBoundsCohomology.N2
