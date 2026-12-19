-- Prove2me | solution 1 for UpperTheory.V.Sd.Wc.tc_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T14:06:48.605977+00:00
-- url     : https://prove2.me/submissions/def9ee47-8e21-4a97-ac33-4e05f24e93ec

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_7c.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CmpResplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_e7.hex_87.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_rowE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V.Af
open scoped Matrix NNReal
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open MvPolynomial
variable {I : Type} [Fintype I]
namespace UpperTheory.V.Sd.Wc
theorem _root_.solution (n : I → ℕ) (P : Wt n) : tc n P = eval (rowE I) P.1 := rfl
end UpperTheory.V.Sd.Wc
