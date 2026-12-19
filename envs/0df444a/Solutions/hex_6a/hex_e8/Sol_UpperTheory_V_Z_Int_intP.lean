-- Prove2me | solution 1 for UpperTheory.V.Z.Int.intP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T03:56:44.731848+00:00
-- url     : https://prove2.me/submissions/4d78c2e2-d085-446d-a978-889e334b9750

import Definitions.hex_01.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeCsd
import Definitions.hex_5e.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeGood
import Definitions.hex_59.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeAllOf
import Definitions.hex_2e.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_IntK
import Definitions.hex_19.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_SlopeAll
import Theorems.hex_42.hex_9a.Thm_UpperTheory_V_Z_Int_slopeAll
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.GalOfCusp UpperTheory.V.Af
open scoped Classical
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Int
namespace UpperTheory.V.Z.Int
theorem _root_.solution (hL : GlobalTheory.GalCut.QuadLift) (hD : GlobalTheory.Cong.DescOffT) : UpperTheory.V.Br.IntP :=
  fun K _ _ _ n hn m hm _ _ π hπ _ w _ _ _ _ B hB => slopeAll hL hD K n (by omega) m hm π hπ.1 hπ.2.1 w B hB
end UpperTheory.V.Z.Int
