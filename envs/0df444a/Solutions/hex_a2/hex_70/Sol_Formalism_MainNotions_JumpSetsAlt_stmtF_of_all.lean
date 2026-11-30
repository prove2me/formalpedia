-- Prove2me | solution 1 for Formalism.MainNotions.JumpSetsAlt.stmtF_of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:55:18.969721+00:00
-- url     : https://prove2.me/submissions/1f4c88e8-70d0-4540-9021-8064cc665e72

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.JumpSetsAlt
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.UG TensorProduct Finset NumberField IsDedekindDomain
attribute [instance] Prov.instO Prov.domO Prov.dvrO Prov.czO Prov.algZ Prov.topO Prov.instGf Prov.instHk Prov.algHk
  Prov.modHk Prov.towHk
variable {D : D7}
namespace Formalism.MainNotions.JumpSetsAlt
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm)
    (h : ∀ A0 : ℝ, ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      Stmt (Fm.D x i) (Fm.L x i) (XF x hx i) A0 30 2)
    (h0 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), admitted (Fm.D x i) (XF x hx i) →
      ConclusionW (Fm.D x i) (XF x hx i) ∧ Conclusion1 (Fm.D x i) (Fm.L x i) (XF x hx i) ∧ Conclusion2 (Fm.D x i) (XF x hx i)) :
    KudlaFamilyStatement Fm XF := by
  intro hA
  obtain ⟨x0, hx0⟩ := hA
  refine ⟨⟨x0, fun x hx hx1 i => (h0 x hx1 i (hx0 x hx hx1 i)).1⟩,
    ⟨x0, fun x hx hx1 i => (h0 x hx1 i (hx0 x hx hx1 i)).2.1⟩,
    ⟨x0, fun x hx hx1 i => (h0 x hx1 i (hx0 x hx hx1 i)).2.2⟩, fun A0 => ?_⟩
  obtain ⟨x1, hx1'⟩ := h A0
  exact ⟨max x0 x1, fun x hx hx1 i =>
    (hx1' x (le_of_max_le_right hx) hx1 i (hx0 x (le_of_max_le_left hx) hx1 i)).2.2.2⟩
end Formalism.MainNotions.JumpSetsAlt
