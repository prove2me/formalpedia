-- Prove2me | solution 1 for GlobalTheory.BadNumOnto.tieAdmG_of_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:18:35.123879+00:00
-- url     : https://prove2.me/submissions/c216c27c-dcb6-44e6-8a9e-c4ebf7262c78

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_7c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDivSqrtLeFourExp
import Definitions.hex_f0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamily
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_2c.hex_a9.Thm_GlobalTheory_Mem_Pre_g_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.ShareOn Formalism.MainNotions.ArithmeticCylinders
open GlobalTheory GlobalTheory.BadNumOnto
open GlobalTheory.BadShare
namespace GlobalTheory.BadNumOnto
theorem _root_.solution (D : Formalism.BasicNotions.D7) : TieAdmG D :=
  fun k => ⟨D.host.g_prime k, D.nd.g_split k, D.ntypes.g_Mray k, D.ntypes.g_cond k⟩
end GlobalTheory.BadNumOnto
