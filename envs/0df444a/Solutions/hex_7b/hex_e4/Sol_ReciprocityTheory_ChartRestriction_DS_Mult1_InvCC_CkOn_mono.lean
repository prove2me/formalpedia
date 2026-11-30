-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:38:08.149413+00:00
-- url     : https://prove2.me/submissions/b23d7209-9065-4a74-ba28-6ee12627004b

import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open Formalism.REAL
open Filter Topology
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
theorem _root_.solution {m m' : ℕ} (h : m' ≤ m) {f : Mat k r → ℂ} (hf : CkOn (m : ℕ∞) (GV k r) f) :
    CkOn (m' : ℕ∞) (GV k r) f := by
  intro g₀ hg₀
  obtain ⟨U, f', hU, hgU, hc, hff⟩ := hf g₀ hg₀
  exact ⟨U, f', hU, hgU, hc.of_le (by exact_mod_cast h), hff⟩
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
