-- Prove2me | solution 1 for Besicovitch.siblingTriangle_failure_routing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:59:16.680663+00:00
-- url     : https://prove2.me/submissions/0af3d958-fec0-4de4-893d-d88f08d9f8a9

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Theorems.hex_35.hex_90.Thm_Besicovitch_exists_siblingTriangle_split_iff

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    {L M T : ℝ} {leftReach rightReach : SixPointLabel → ℝ}
    (hL : L ≤ 2) (hsameL : 2 * L ≤ T) (hsameM : 2 * M ≤ T)
    (hfail : ∀ x : ℝ, L - 1 ≤ x → x ≤ 1 →
      T < siblingTriangleSplitDiameter L M x leftReach rightReach) :
    (∃ label, T < L - 1 + leftReach label) ∨
      (∃ label, T < L - 1 + rightReach label) ∨
      ∃ leftLabel rightLabel,
        2 * T < L + leftReach leftLabel + rightReach rightLabel := by
  by_contra hrouting
  simp only [not_or, not_exists, not_lt] at hrouting
  rcases hrouting with ⟨hleft, hright, hbalanced⟩
  obtain ⟨x, hx_lower, hx_upper, hdiameter⟩ :=
    (exists_siblingTriangle_split_iff hL).2
      ⟨hsameL, hsameM, hleft, hright, hbalanced⟩
  exact (not_lt_of_ge hdiameter) (hfail x hx_lower hx_upper)
end Besicovitch
