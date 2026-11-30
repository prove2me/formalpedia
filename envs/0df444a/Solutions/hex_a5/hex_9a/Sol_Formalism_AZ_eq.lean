-- Prove2me | solution 1 for Formalism.AZ_eq
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T23:21:04.803382+00:00
-- url     : https://prove2.me/submissions/63d67968-7f78-4160-a2f3-b1958e94ba46

import Definitions.hex_54.hex_7b.Def_Formalism_StatementU
import Definitions.hex_f6.hex_6f.Def_Formalism_ZetaNonvanishing_OfRealNeOfRealOfLt
import Definitions.hex_e0.hex_0f.Def_Formalism_ZetaNonvanishing_LandauEq
import Definitions.hex_85.hex_33.Def_Formalism_ZetaNonvanishing_MellinSgen
import Definitions.hex_2f.hex_c5.Def_Formalism_ZetaNonvanishing_MellinElem
import Definitions.hex_b1.hex_3d.Def_Formalism_ZetaNonvanishing_ZetaRealNonvanish
import Definitions.hex_b2.hex_b8.Def_Formalism_ZetaNonvanishing_LogDerivZeroFree
import Definitions.hex_b1.hex_0e.Def_Formalism_ZetaNonvanishing_MellinDeriv
import Definitions.hex_df.hex_13.Def_Formalism_ZetaNonvanishing_ZetaLandau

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
open Formalism
open ArithmeticFunction
namespace Formalism
theorem _root_.solution {s : ℂ} (hZ : riemannZeta₁ s ≠ 0) : AZ s = riemannZeta₁ s * nZ s := by
  unfold AZ nZ
  field_simp
end Formalism
