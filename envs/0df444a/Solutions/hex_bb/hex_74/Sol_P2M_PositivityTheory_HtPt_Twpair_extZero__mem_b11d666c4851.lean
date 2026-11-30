-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Twpair_extZero__mem_b11d666c4851
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:02:56.445004+00:00
-- url     : https://prove2.me/submissions/50431e8c-96a8-48c7-b90e-dd5115572203

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
import Theorems.hex_2f.hex_16.Thm_PositivityTheory_HtPt_Twpair_extZero_mem
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
namespace PositivityTheory.HtPt.Twpair
theorem _root_.solution {H : Subgroup T} {A : Subalgebra R (H → R)} (hA : IsHopfOrder A) (t s : T)
    {g : H × H → R} (hg : g ∈ prodSpan A) : extZero₂ H t s g ∈ prodSpan (indOrder H.subtype A) := by
  induction hg using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine Submodule.subset_span ⟨_, extZero_mem hA t ha, _, extZero_mem hA s hb, ?_⟩
    funext z
    by_cases h1 : t⁻¹ * z.1 ∈ H <;> by_cases h2 : s⁻¹ * z.2 ∈ H <;> simp [extZero, extZero₂, h1, h2]
  | zero =>
    have : extZero₂ H t s (0 : H × H → R) = 0 := by
      funext z
      simp [extZero₂]
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    funext z
    simp only [extZero₂, Pi.add_apply]
    split_ifs <;> simp
  | smul r x _ hx =>
    have := Submodule.smul_mem _ r hx
    convert this using 1
    funext z
    simp only [extZero₂, Pi.smul_apply]
    split_ifs <;> simp
end PositivityTheory.HtPt.Twpair
