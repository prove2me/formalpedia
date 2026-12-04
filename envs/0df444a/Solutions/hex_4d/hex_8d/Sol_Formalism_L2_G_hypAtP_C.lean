-- Prove2me | solution 1 for Formalism.L2.G.hypAtP_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:49.40674+00:00
-- url     : https://prove2.me/submissions/c4ce7b36-34da-4cb8-b493-b5a9e75271df

import Definitions.hex_8d.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHyp
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Theorems.hex_88.hex_98.Thm_Formalism_L2_G_intSplit_of
import Theorems.hex_1d.hex_72.Thm_Formalism_L2_G_Cmp_isHyperbolicAt_of_integralSplit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.G
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
namespace Formalism.L2.G
theorem _root_.solution (I : LocId L p nV W Qq) (hb : Cmp.NotBad I) (hs : Cmp.SelfDualAtP I) : Cmp.HypAtP I :=
  Cmp.isHyperbolicAt_of_integralSplit I hb (intSplit_of I) hs
end Formalism.L2.G
