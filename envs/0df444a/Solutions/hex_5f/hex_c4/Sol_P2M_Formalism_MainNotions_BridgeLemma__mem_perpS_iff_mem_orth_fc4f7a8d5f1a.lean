-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__mem_perpS_iff_mem_orth_fc4f7a8d5f1a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:08:25.33408+00:00
-- url     : https://prove2.me/submissions/80ecf9a0-f79a-4072-96dc-f3865e80a67f

import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
import Definitions.hex_a7.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FlagStabilizerMemIsotropic
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (hT : Tu D u ≠ 0) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (y : (VS D).V) : y ∈ perpS (VS D) F0.X ↔ y ∈ orth (hS D) F0.X := by
  rw [Formalism.MainNotions.mem_orth_iff]
  rfl
end Formalism.MainNotions.BridgeLemma₂
