-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.gamma_sub_one_pi_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:30:59.994196+00:00
-- url     : https://prove2.me/submissions/4756d857-93cb-4b57-aa7b-0cf97455968a

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints
import Definitions.hex_b1.hex_9c.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_SaturationIntersectionHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : GammaSubOnePiInvariants := by
  intro A _ Δ _ _ N _ _ κ _ b ρ γ π π' hρ hb hγρ hγ hring x hx
  obtain ⟨x', hx'⟩ := hγ x
  have hinv : ∀ d, ρ d (π • x') = π • x' := by
    intro d
    rw [← hx', map_sub, ← hγρ, hx d]
  have hcoord : ∀ d v k, b.repr (ρ d v) k = d • b.repr v k := by
    intro d v k
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    simp only [hρ, hb]
    rw [b.repr_sum_self]
  have hk : ∀ k (d : Δ), d • (π * b.repr x' k) = π * b.repr x' k := by
    intro k d
    have := congrArg (fun v => b.repr v k) (hinv d)
    simp only [hcoord, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  choose a' ha'inv ha' using fun k => hring (b.repr x' k) (hk k)
  refine ⟨∑ k, a' k • b k, ?_, ?_⟩
  · intro d
    rw [map_sum]
    simp only [hρ, hb, ha'inv]
  · rw [hx', smul_sum]
    conv_lhs => rw [← b.sum_repr x', smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul, ha']
end Formalism.RepresentationBoundsCohomology.N1
