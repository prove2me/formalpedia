-- Prove2me | solution 1 for UpperTheory.V.Keep.infCyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T02:32:32.514961+00:00
-- url     : https://prove2.me/submissions/017a843a-df84-4a11-a632-5c3a390a5d17

import Definitions.hex_a3.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_PtLawsOf
import Definitions.hex_0d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_WeightKernels_TwistRatios_IneInf
import Definitions.hex_b5.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_NormalValuationBounds_InfCyc
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e1.hex_e6.Thm_Formalism_L2_Th1_B_ParE_hsU
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_09.hex_78.Thm_UpperTheory_V_Z_Sym_Ga_ineInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp UpperTheory.V.Z.Win
namespace UpperTheory.V.Keep
theorem _root_.solution :
    UpperTheory.V.Keep.InfCyc := by
  intro F Ω _ _ _ _ _ l _ A hA U hU
  obtain ⟨s, hsU, hsI, hs⟩ := UpperTheory.V.Z.Sym.Ga.ineInf F Ω l A hA U hU
  exact ⟨s, ⟨hsU, hsI⟩, hs⟩
end UpperTheory.V.Keep
