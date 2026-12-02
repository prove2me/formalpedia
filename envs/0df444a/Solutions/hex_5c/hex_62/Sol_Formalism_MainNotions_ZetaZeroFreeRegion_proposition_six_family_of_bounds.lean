-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.proposition_six_family_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:23.579529+00:00
-- url     : https://prove2.me/submissions/fbbc525b-9b9f-4471-83e1-0c0fa3af5e90

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_0a.hex_f2.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_sizes_bound_of_log_estimates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.ZetaZeroFreeRegion
theorem _root_.solution (Fm : DFamP) (ε0 : ℝ)
    (h5 : ∀ ε h0 h1, ShortIntervalPrimes.FamilyPrimesAsPropTwoFive (Fm ε h0 h1)) (h6 : ∀ ε h0 h1, ShortIntervalPrimes.Conclusion6Family (Fm ε h0 h1)) :
    ZetaZeroFreeRegion.FamilyPropTwoSix Fm ε0 := by
  intro ε h0 h1 _
  obtain ⟨C5, -, xa, hxa, ha⟩ := h5 ε h0 h1
  obtain ⟨c, hc, xb, -, hb⟩ := h6 ε h0 h1
  refine ⟨c, max (max xa xb) ((Fm ε h0 h1).x1 + 1), hc,
    lt_of_lt_of_le hxa (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx i
  have hxa' : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb' : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (Fm ε h0 h1).x1 < x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  have ex : ((Fm ε h0 h1).L x i).sc.x = x := (Fm ε h0 h1).L_x x i hx1
  have ee : ((Fm ε h0 h1).L x i).sc.eps = ε := (Fm ε h0 h1).L_eps x i
  apply ZetaZeroFreeRegion.sizes_bound_of_log_estimates _ _ c C5
  · rw [ex, ee]
    exact ha x hxa' i
  · rw [ex, ee]
    exact hb x hxb' i
end _root_.Formalism.MainNotions.ZetaZeroFreeRegion
end Formalism.MainNotions.GlobalTheoryTheory
