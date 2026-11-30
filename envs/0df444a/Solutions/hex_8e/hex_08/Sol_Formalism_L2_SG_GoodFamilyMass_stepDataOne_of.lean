-- Prove2me | solution 1 for Formalism.L2.SG.GoodFamilyMass.stepDataOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:36:28.401804+00:00
-- url     : https://prove2.me/submissions/641adf00-4055-4698-9729-8c54a9eef78d

import Mathlib
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GoodFamilyMassFormula
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
import Theorems.hex_50.hex_43.Thm_Formalism_L2_SG_GoodFamilyMass_moves_of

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GoodFamilyMass
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
namespace Formalism.L2.SG.GoodFamilyMass
theorem _root_.solution (k r : ℕ) (h : StepOrbitLat k r) : StepDataOne k r := by
  intro F _ _ _ E _ _ _ _ M hOK V _ _ H hrk hk P hR hP d d' t t' ht ht'
  obtain ⟨g, hg, s, hs, he⟩ := h F E M hOK V H hrk hk P hR hP d d' t t' ht ht'
  exact ⟨g, hg, moves_of hP.1 ht ht' hg hs he⟩
end Formalism.L2.SG.GoodFamilyMass
