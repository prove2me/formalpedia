-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.eigLo_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:07:15.796735+00:00
-- url     : https://prove2.me/submissions/4a2a7eab-a6ca-4e00-bfe9-c4f53659587d

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
import Theorems.hex_da.hex_e0.Thm_GlobalTheory_HodgeDomain_ratios_nonempty
import Theorems.hex_63.hex_5d.Thm_GlobalTheory_HodgeDomain_ratios_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι n : Type} [Fintype ι] [Fintype n]
variable {h h0 : ι → Matrix n n ℂ}
namespace GlobalTheory.HodgeDomain
theorem _root_.solution [Nonempty ι] [Nonempty n] (hh : ∀ τ, (h τ).PosDef) (hh0 : ∀ τ, (h0 τ).PosDef) :
    0 < eigLo h h0 ∧ eigLo h h0 ≤ eigUp h h0 := by
  obtain ⟨a, b, ha, hab⟩ := ratios_bounds hh hh0
  have hne : (ratios h h0).Nonempty := ratios_nonempty
  have hbb : BddBelow (ratios h h0) := ⟨a, fun t ht => (hab t ht).1⟩
  have hba : BddAbove (ratios h h0) := ⟨b, fun t ht => (hab t ht).2⟩
  unfold eigLo eigUp
  exact ⟨lt_of_lt_of_le ha (le_csInf hne fun t ht => (hab t ht).1), csInf_le_csSup hne hbb hba⟩
end GlobalTheory.HodgeDomain
