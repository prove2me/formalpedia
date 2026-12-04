-- Prove2me | solution 1 for Formalism.L2.SG.NGLocModel.ngAt_toL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:41:20.53672+00:00
-- url     : https://prove2.me/submissions/62630c4b-428d-4c90-95b2-70e1af52a177

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Theorems.hex_8d.hex_d1.Thm_Formalism_L2_SG_NGLocModel_ngAt_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGLocModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.NGLocModel
theorem _root_.solution {Z : LocDat D} {Cl Nu : Type} (Fm : LocFam Z Cl Nu) (C1 : ℕ) (hk : 2 * D.R.rS + 5 ≤ D.R.k)
    (hNG : ∀ p ∈ Fm.P, LocNG.NGAt D.R.k (Fm.FP p) (C1 : ℝ))
    (hD : ∀ p ∈ Fm.P, ∀ d ∈ Fm.Ds p, d ∈ (Fm.R p).RD) (hn : ∀ p ∈ Fm.P, LocNG.nn (Fm.R p) (Fm.d0 p) ≠ ⊤)
    (hH : ∀ p ∈ Fm.P, 0 ≤ (Fm.FP p).Hp) : Fm.toL.NGAt C1 D.R.rS D.R.k := by
  unfold PN.LocalNG.NGAt
  refine ⟨fun p _ => ?_, ?_⟩
  · have h1 := (ngAt_real D.R.k C1 hk (hNG p.1 p.2) (Fm.R p.1) (Fm.d0 p.1) (Fm.Ds p.1) (hD p.1 p.2)
      (hn p.1 p.2) (hH p.1 p.2)).1
    rw [← Finset.sum_coe_sort (Fm.Ds p.1)] at h1
    exact h1
  · intro p
    have h1 := (ngAt_real D.R.k C1 hk (hNG p.1 p.2) (Fm.R p.1) (Fm.d0 p.1) (Fm.Ds p.1) (hD p.1 p.2)
      (hn p.1 p.2) (hH p.1 p.2)).2
    rw [← Finset.sum_coe_sort (Fm.Ds p.1)] at h1
    exact h1
end Formalism.L2.SG.NGLocModel
