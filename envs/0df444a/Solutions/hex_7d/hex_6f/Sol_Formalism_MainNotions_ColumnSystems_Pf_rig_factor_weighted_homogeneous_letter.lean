-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.rig_factor_weighted_homogeneous_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:05:20.465278+00:00
-- url     : https://prove2.me/submissions/b7797e5f-f5bd-4d83-a70b-7023bd31d8e8

import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
import Theorems.hex_14.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_hTop_pol
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
import Theorems.hex_74.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_multideg_eq
import Theorems.hex_18.hex_cf.Thm_Formalism_MainNotions_ColumnSystems_Pf_rigid_product_weighted_homog
import Theorems.hex_74.hex_3f.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_congr
import Theorems.hex_79.hex_39.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_Pol_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (L : LvDat C0 CE1 CE2 mu X β) (a0 : Fin (numSeg X.TT) → ℕ) (j0 : Fin (numSeg X.TT)) (l : X.TT × Bool) :
    IsWeightedHomogeneous (wL X l) (l2sR O L a0 j0)
      ((∑ j, L.jp j * dgH (topEnd X j) l) + multideg (rig L a0 j0) l) := by
  refine wh_congr (rigid_product_weighted_homog L a0 j0 (wL X l) (fun x => dgH x l) fun x => mem_Pol_iff.1 (hTop_pol x) l) ?_
  rw [← multideg_eq]
end Formalism.MainNotions.ColumnSystems.Pf
