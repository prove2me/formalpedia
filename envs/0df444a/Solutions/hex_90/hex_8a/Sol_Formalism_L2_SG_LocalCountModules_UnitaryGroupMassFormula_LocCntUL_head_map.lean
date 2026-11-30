-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.head_map
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:36:55.27187+00:00
-- url     : https://prove2.me/submissions/82e3b68b-51aa-45cd-b940-ded9672c9180

import Definitions.hex_ac.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_DetEqEllUB
import Definitions.hex_eb.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_MulVecMemHeadColsU
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {r : ℕ}
theorem _root_.solution {Z : M.Mat (r + 1)} {Y : M.Mat r} (hY : ∀ a b : Fin r, Y.Z a b = Z.Z a.castSucc b.castSucc) :
    (Z.Z.map M.R.subtype).submatrix Fin.castSucc Fin.castSucc = Y.Z.map M.R.subtype  := by
  intros
  aesop (config := { terminal := true })

