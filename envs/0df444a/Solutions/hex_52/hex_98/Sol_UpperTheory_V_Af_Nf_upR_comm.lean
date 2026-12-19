-- Prove2me | solution 1 for UpperTheory.V.Af.Nf.upR_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T16:06:18.777573+00:00
-- url     : https://prove2.me/submissions/20c83125-116d-4a33-b01b-56d1fce5e3b8

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_1e.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Newform
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual Polynomial MeasureTheory
open GlobalTheory.CuspRep UpperTheory.V.Sd CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups ModularForm Manifold
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Nf
namespace UpperTheory.V.Af.Nf
theorem _root_.solution (h : GL (Fin 2) ℝ) (u : GL (Fin 2) (Af ℚ)) : upR h * finGL ℚ 2 u = finGL ℚ 2 u * upR h := TR.infGL_comm _ _
end UpperTheory.V.Af.Nf
