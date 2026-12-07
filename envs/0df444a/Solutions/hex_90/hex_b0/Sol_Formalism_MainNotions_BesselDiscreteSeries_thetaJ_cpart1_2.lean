-- Prove2me | solution 2 for Formalism.MainNotions.BesselDiscreteSeries.thetaJ_cpart1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:31:01.864015+00:00
-- url     : https://prove2.me/submissions/301b5d23-a590-4a93-9e29-f8c81353fe34

import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
import Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem solution (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ) :
    (1 / 2 : ℂ) • (Y + Formalism.L2.SG.LitS.thetaJ ε Y) = S7.cpart1 ε Y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
