-- Prove2me | solution 1 for Deduction.landau_window_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T09:52:01.303975+00:00
-- url     : https://prove2.me/submissions/61648da9-a534-4489-8e55-ddc7df1b42eb

import Definitions.hex_d9.hex_2f.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauZeroFreeCriterion
import Definitions.hex_c4.hex_da.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LandauCauchy
import Definitions.hex_8c.hex_93.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LandauPoleAsym
import Definitions.hex_f9.hex_dd.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_landauTails
import Definitions.hex_f7.hex_9d.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LandauKernelMax
import Definitions.hex_27.hex_3a.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_landauWindowIneq
import Definitions.hex_28.hex_46.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LandauPoleReLe
import Definitions.hex_b7.hex_e0.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LandauCoeff
import Definitions.hex_29.hex_91.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LandauFinite
import Definitions.hex_df.hex_b9.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LandauNearest
import Definitions.hex_86.hex_45.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LandauDichotomy
import Definitions.hex_24.hex_f5.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_LandauGrowthContra
import Definitions.hex_f3.hex_9e.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_landauWindow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology
noncomputable section
open Deduction
namespace Deduction
theorem _root_.solution {z w : ℂ} {r : ℝ} (hr : r ≤ z.re) (hw : w ∈ Metric.ball z r) :
    0 < w.re := by
  have h1 : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
  have h2 : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm _
  have h3 := (abs_lt.mp (h2.trans_lt h1)).1
  simp only [Complex.sub_re] at h3
  linarith
end Deduction
