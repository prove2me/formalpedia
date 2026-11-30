-- Prove2me | solution 1 for PositivityTheory.RgHe3.ascent_of_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:57.071801+00:00
-- url     : https://prove2.me/submissions/6b81505c-4964-4be5-a601-fcfe9c4f9511

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_a0.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RootDotNonnegativity_AscentOfSquareIdentity
import Theorems.hex_90.hex_f6.Thm_PositivityTheory_RgHe3_AscentPotential_nsq_le_of_eig
import Theorems.hex_f2.hex_cd.Thm_PositivityTheory_RgHe3_AscentPotential_main
import Theorems.hex_e7.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_casimirK_khwVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open AscentPotential
namespace PositivityTheory.RgHe3
theorem _root_.solution : SqId → Ascent := by
  intro hS n ε M _ _ E hE hU N hN μ ν κ S y hyN hy hμ hS1 hS2
  obtain ⟨F, hFd, hFk, hyF⟩ := hy.fin
  obtain ⟨y', hy'N, L, hy'F, hy'0, hhw, hc, hd⟩ :=
    main hS hE hU N F hN hFk μ ν κ hμ ⌈pot ν + (n : ℝ) ^ 2 * (1 + |κ|)⌉₊ y ν hyN hyF hy.ne hy.wt hy.cas
      (by simp [dot]) (Nat.le_ceil _)
  refine ⟨y', hy'N, L, hy'0, ⟨F, hFd, hFk, hy'F⟩, hhw, ?_, ?_⟩
  · have h1 := casimirK_khwVec ε hE hhw
    rw [hc] at h1
    have h2 : ((κ : ℂ) - ((nsq (L + rhoC ε) - nsq (rhoC ε) : ℝ) : ℂ)) • y' = 0 := by
      rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h | h
    · have := sub_eq_zero.1 h
      unfold casValK
      exact_mod_cast this.symm
    · exact absurd h hy'0
  · have hL := nsq_le_of_eig hS hE hU hy'0 hhw.1 hc
    have e : nsq (L - μ) = nsq (ν - μ) + nsq L - nsq ν - 2 * dot (L - ν) μ := by
      unfold nsq dot
      simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [e]
    linarith
end PositivityTheory.RgHe3
