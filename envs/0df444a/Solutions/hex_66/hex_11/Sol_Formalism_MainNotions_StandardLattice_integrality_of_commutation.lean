-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.integrality_of_commutation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:33:11.026081+00:00
-- url     : https://prove2.me/submissions/84a832cc-b336-468c-bc38-8a6e55e8f267

import Definitions.hex_93.hex_39.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_NonvanishingBesselPeriod
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Theorems.hex_1a.hex_e9.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_lowest_K_type_count_of_weyl
import Theorems.hex_8c.hex_98.Thm_Formalism_MainNotions_J_lowest_K_type_integral_formula
import Theorems.hex_c0.hex_34.Thm_Formalism_MainNotions_StandardLattice_nonvanishing_bessel_period


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hF : Formalism.MainNotions.PlaceDegreeData.DiscreteSeriesLowestKTypeFormula D) (hW : Formalism.MainNotions.DiscreteSeriesWeylDimension.WeylForK)
    (hM : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) : Adm3 D :=
  ⟨Formalism.MainNotions.J.lowest_K_type_integral_formula D hF, nonvanishing_bessel_period D, Formalism.MainNotions.DiscreteSeriesWeylDimension.lowest_K_type_count_of_weyl D hW hM⟩
end Formalism.MainNotions.StandardLattice
