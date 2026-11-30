-- Prove2me | solution 1 for GlobalTheory.QSA.FujisakiQ.coords_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:36:47.833078+00:00
-- url     : https://prove2.me/submissions/4fad561d-45da-4527-b63b-82facabca9c6

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_d3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMinkowskiExistsShortRationalVectorStatement
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FujisakiDivisionQuaternionAlgebraModCentre
import Theorems.hex_95.hex_c6.Thm_GlobalTheory_QSA_FujisakiQ_continuous_re
import Theorems.hex_40.hex_c0.Thm_GlobalTheory_QSA_FujisakiQ_continuous_imI
import Theorems.hex_a6.hex_87.Thm_GlobalTheory_QSA_FujisakiQ_continuous_imJ
import Theorems.hex_16.hex_46.Thm_GlobalTheory_QSA_FujisakiQ_continuous_imK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local fun_prop] GlobalTheory.QSA.FujisakiQ.continuous_re
attribute [local fun_prop] GlobalTheory.QSA.FujisakiQ.continuous_imI
attribute [local fun_prop] GlobalTheory.QSA.FujisakiQ.continuous_imJ
attribute [local fun_prop] GlobalTheory.QSA.FujisakiQ.continuous_imK

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.FujisakiQ
variable {F : Type} [Field F] [NumberField F] {a b : F}
namespace GlobalTheory.QSA.FujisakiQ
theorem _root_.solution (x : ℍ[F, a, b]) :
    coords (rat x) = fun i => algebraMap F (AF F) (coords x i) := by
  ext i; fin_cases i <;> rfl
end GlobalTheory.QSA.FujisakiQ
