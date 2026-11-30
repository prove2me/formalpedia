-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.regulator_bound_for_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:28:51.296449+00:00
-- url     : https://prove2.me/submissions/5b0bcb01-63f8-4c3c-80fc-87c9436175aa

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Definitions.hex_3a.hex_19.Def_Formalism_CoboundaryTransfers_WachBridges
import Definitions.hex_e8.hex_18.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_GrothendieckTopDegree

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
open Polynomial Formalism.CoboundaryTransfers
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatRegL := by
  unfold StatRegL
  intro ℓ _ A _ _ B M D _ _ _ _ W hreg htor y hy hX
  unfold RegLQ at hreg
  unfold NoTors at htor
  have hy' : B.Q ^ M • y ∈ W.N := hy
  have key : ∀ z : D, B.Q • z ∈ W.N → (ℓ : ℤ_[ℓ]) • z ∈ W.N → z ∈ W.N := by
    intro z hQ hXz
    obtain ⟨m', hm', he⟩ := hreg ((ℓ : ℤ_[ℓ]) • z) hXz ⟨B.Q • z, hQ, smul_comm _ _ _⟩
    have h0 : (ℓ : ℤ_[ℓ]) • (z - m') = 0 := by rw [smul_sub, he, sub_self]
    have hz : z - m' = 0 := htor _ h0
    rw [sub_eq_zero] at hz
    rw [hz]
    exact hm'
  suffices h : ∀ j : ℕ, B.Q ^ j • y ∈ W.N → y ∈ W.N from h M hy'
  intro j
  induction j with
  | zero => intro h; simpa using h
  | succ j ih =>
    intro h
    apply ih
    apply key
    · rw [smul_smul, ← pow_succ']
      exact h
    · rw [smul_comm]
      exact W.N.smul_mem _ hX
end Formalism.RepresentationBoundsCohomology.N2
