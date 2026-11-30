-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.fh_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:47:43.720653+00:00
-- url     : https://prove2.me/submissions/7d27ec38-2cff-4151-beae-215e49b1231c

import Definitions.hex_47.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelDer
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {k : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (A : Matrix (Fin k) (Fin k) ℂ) :
    A.det = MvPolynomial.eval (fhEnt k A) (Matrix.det (Matrix.mvPolynomialX (Fin k) (Fin k) ℂ)) := by
  have h : (fhEnt k A : Fin k × Fin k → ℂ) = fun p => A p.1 p.2 := rfl
  rw [h, RingHom.map_det, Matrix.mvPolynomialX_mapMatrix_eval]
end ReciprocityTheory.ChartRestriction.DS.HW
