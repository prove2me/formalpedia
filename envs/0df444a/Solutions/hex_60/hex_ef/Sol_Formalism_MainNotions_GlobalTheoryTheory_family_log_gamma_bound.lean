-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.family_log_gamma_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:48.709034+00:00
-- url     : https://prove2.me/submissions/a3c18ae1-9617-499a-8659-c87061e8eb06

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : StandardLattice.FamilyLogGammaBound Fm := by
  intro x hx i u
  obtain ⟨-, -, -, ⟨-, hG, -⟩, -⟩ := Fm.sizes x hx i
  have hk3 : (3 : ℝ) ≤ (Fm.D x i).R.k := by
    have := (Fm.D x i).R.m_add_three_le_k
    exact_mod_cast (by omega : 3 ≤ (Fm.D x i).R.k)
  have hf1 : (1 : ℝ) ≤ (Fm.D x i).R.f := by
    have : 1 ≤ (Fm.D x i).R.f := by
      have h1 : (Fm.D x i).R.f = 2 * (Fm.D x i).R.ord := rfl
      have h2 := (Fm.D x i).R.ord_pos
      omega
    exact_mod_cast this
  rw [div_le_one (by nlinarith), (Fm.L x i).Gam_eq u]
  nlinarith
end Formalism.MainNotions.GlobalTheoryTheory
