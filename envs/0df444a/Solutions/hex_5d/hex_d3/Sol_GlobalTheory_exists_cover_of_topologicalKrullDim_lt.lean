-- Prove2me | solution 1 for GlobalTheory.exists_cover_of_topologicalKrullDim_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:39:59.248375+00:00
-- url     : https://prove2.me/submissions/221b227b-2751-4610-a9c1-479c0f06f82c

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_f9.hex_cc.Thm_GlobalTheory_exists_finite_specializes_of_isClosed
import Theorems.hex_ea.hex_ee.Thm_GlobalTheory_QCoh_topologicalKrullDim_eq_bot_iff
import Theorems.hex_2c.hex_cb.Thm_GlobalTheory_topologicalKrullDim_add_one_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {T : Type*} [TopologicalSpace T] [QuasiSober T] [NoetherianSpace T]
namespace GlobalTheory
theorem _root_.solution (P : Opens T → Prop)
    (hP : ∀ S : Set T, S.Finite → ∃ A, P A ∧ S ⊆ A) (n : ℕ) {Z : Set T} (hZ : IsClosed Z)
    (hn : topologicalKrullDim Z < n) :
    ∃ U : Fin n → Opens T, (∀ i, P (U i)) ∧ ∀ x ∈ Z, ∃ i, x ∈ U i := by
  induction n generalizing Z with
  | zero =>
    have h : IsEmpty Z := topologicalKrullDim_eq_bot_iff.1 (WithBot.lt_coe_bot.1 hn)
    exact ⟨Fin.elim0, fun i => i.elim0, fun x hx => h.elim ⟨x, hx⟩⟩
  | succ n ih =>
    obtain ⟨S, hS, hSZ, hgen⟩ := exists_finite_specializes_of_isClosed hZ
    obtain ⟨A, hA, hSA⟩ := hP S hS
    have hZ' : IsClosed (Z \ A) := hZ.sdiff A.2
    have h₁ : topologicalKrullDim (Z \ A :) + 1 ≤ topologicalKrullDim Z :=
      topologicalKrullDim_add_one_le hZ' hZ fun x hx =>
        have ⟨y, hy, hyx⟩ := hgen x hx.1
        ⟨y, hSZ hy, fun h => h.2 (hSA hy), hyx⟩
    have h₂ : topologicalKrullDim (Z \ A :) < n := by
      by_contra! h
      refine (h₁.trans_lt hn).not_ge ?_
      rw [Nat.cast_succ]
      exact add_le_add_left h 1
    obtain ⟨U, hU, hc⟩ := ih hZ' h₂
    refine ⟨Fin.cons A U, fun i => Fin.cases hA hU i, fun x hx => ?_⟩
    by_cases hxA : x ∈ A
    · exact ⟨0, hxA⟩
    · obtain ⟨i, hi⟩ := hc x ⟨hx, hxA⟩
      exact ⟨i.succ, hi⟩
end GlobalTheory
