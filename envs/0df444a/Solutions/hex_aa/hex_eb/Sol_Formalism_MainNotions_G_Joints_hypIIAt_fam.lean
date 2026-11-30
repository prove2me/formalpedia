-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.hypIIAt_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:06:36.588134+00:00
-- url     : https://prove2.me/submissions/321df113-ebba-445c-a508-13c1d2b653fd

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Theorems.hex_88.hex_f1.Thm_Formalism_MainNotions_G_Joints_hypIIAt_fam_of
import Theorems.hex_4e.hex_db.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_uniform_constant_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hCN : CornerGLContinuity.FamilyWindowLogBound Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, HypIIAt (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK := by

  exact hypIIAt_fam_of Fm hCN (Formalism.MainNotions.G.TopChoiceBounds.family_uniform_constant_holds Fm)
end Formalism.MainNotions.G.Joints
