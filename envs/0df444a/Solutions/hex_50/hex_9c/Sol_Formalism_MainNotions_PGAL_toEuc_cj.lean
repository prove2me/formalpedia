-- Prove2me | solution 1 for Formalism.MainNotions.PGAL.toEuc_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:35:59.535218+00:00
-- url     : https://prove2.me/submissions/558be195-8b90-4290-b1ef-598cbe0f7349

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.MainNotions.PGAL
theorem _root_.solution {ι κ : Type} [Fintype ι] [DecidableEq ι] (M : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (M.map (starRingEnd ℂ)) (cj v) = cj (Matrix.toEuclideanLin M v) := by
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  unfold cj
  congr 1
  funext i
  exact (RingHom.map_mulVec (starRingEnd ℂ) M v.ofLp i).symm
end Formalism.MainNotions.PGAL
