-- Prove2me | solution 1 for GlobalTheory.StabFin.IntBound.intKQ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:18:27.690285+00:00
-- url     : https://prove2.me/submissions/f0cff571-b3f0-4c2e-be1d-0623dcba6228

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_46.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtP
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorMapEigenvalueNormBound
import Theorems.hex_83.hex_39.Thm_GlobalTheory_StabFin_IntBound_mu_inclK
import Theorems.hex_ba.hex_5b.Thm_GlobalTheory_StabFin_IntBound_mu_inclQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.StabFin GlobalTheory.StabFin.IntBound
variable (p : ℕ) [Fact p.Prime] (Kw : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
namespace GlobalTheory.StabFin.IntBound
theorem _root_.solution : intKQ p Kw r ≤ (ReciprocityTheory.DiscreteGroups.LocalClassField.Obar p).toSubring.comap (mu p Kw r) := by
  rw [intKQ, Subring.closure_le]
  rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · change mu p Kw r (inclK p Kw r a) ∈ ReciprocityTheory.DiscreteGroups.LocalClassField.Obar p
    rw [mu_inclK]
    exact a.2
  · change mu p Kw r (inclQ p Kw r b) ∈ ReciprocityTheory.DiscreteGroups.LocalClassField.Obar p
    rw [mu_inclQ]
    exact b.2
end GlobalTheory.StabFin.IntBound
