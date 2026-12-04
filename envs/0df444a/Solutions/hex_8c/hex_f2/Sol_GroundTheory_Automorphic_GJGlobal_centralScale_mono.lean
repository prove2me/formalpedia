-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.centralScale_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:31:52.027878+00:00
-- url     : https://prove2.me/submissions/6186dc00-b21a-43c8-a6d7-9f1f611e22b0

import Mathlib
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {s t : {r : ℝ // 0 < r}} (h : (s : ℝ) ≤ t) :
    centralScale (K := K) n s ≤ centralScale (K := K) n t :=
  Real.rpow_le_rpow s.2.le h (inv_nonneg.2 (by positivity))
end GroundTheory.Automorphic.GJGlobal
