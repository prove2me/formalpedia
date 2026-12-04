-- Prove2me | solution 1 for Formalism.L2.G.intSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:12:36.757296+00:00
-- url     : https://prove2.me/submissions/f8946163-0410-4909-8d89-2b3110cb2743

import Definitions.hex_8d.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsHyp
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Theorems.hex_74.hex_91.Thm_Formalism_L2_G_split_integral_completion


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
theorem _root_.solution (I : LocId L p nV W Qq) : Cmp.IntSplit I := fun v t =>
  split_integral_completion F E (I.plc v) (Cmp.splV I v) (fun a => I.spl_alg _ _ a) t
end Formalism.L2.G
