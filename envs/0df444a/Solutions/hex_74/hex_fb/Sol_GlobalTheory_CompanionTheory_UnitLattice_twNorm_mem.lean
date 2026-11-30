-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitLattice.twNorm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:21:23.097715+00:00
-- url     : https://prove2.me/submissions/91902d65-2e7f-4126-b30e-9ebcea5ef18b

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_4d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFourthProperty
import Theorems.hex_e8.hex_5d.Thm_P2M_PositivityTheory_Rg_Tf_Loc_pow_succ_apply__4aa5921c9ecc
import Theorems.hex_e3.hex_fc.Thm_PositivityTheory_Rg_Tf_Loc_twNorm_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitLattice
open PositivityTheory.Rg.Tf.Loc
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.UnitLattice
theorem _root_.solution {G : Type*} [Group G] (θ : Monoid.End G) (K : Subgroup G)
    (hK : ∀ x ∈ K, θ x ∈ K) {u : G} (hu : u ∈ K) (m : ℕ) : twNorm θ m u ∈ K := by
  have hpow : ∀ i : ℕ, (θ ^ i) u ∈ K := by
    intro i
    induction i with
    | zero => simpa using hu
    | succ i ih => rw [pow_succ_apply']; exact hK _ ih
  induction m with
  | zero => simpa using K.one_mem
  | succ m ih => rw [twNorm_succ]; exact K.mul_mem ih (hpow m)
end GlobalTheory.CompanionTheory.UnitLattice
