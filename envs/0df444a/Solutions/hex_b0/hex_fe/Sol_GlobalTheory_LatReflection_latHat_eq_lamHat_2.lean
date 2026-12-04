-- Prove2me | solution 2 for GlobalTheory.LatReflection.latHat_eq_lamHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:19.604436+00:00
-- url     : https://prove2.me/submissions/ec0b51db-8af6-4d0c-9bd6-51be016d9448

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ConjEquivApply
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_bc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDeterminantCongruentElement
import Theorems.hex_c3.hex_49.Thm_GlobalTheory_LatDual_lamHat_eq_hat
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatReflection
namespace GlobalTheory.LatReflection
theorem _root_.solution {D : D7} (V : HSp D) : Formalism.L2.Pj.latHat V = Formalism.L2.NTheta.LamHat V := by
  rw [GlobalTheory.LatDual.lamHat_eq_hat]
  exact (GlobalTheory.Member.latHat_eq_hat_and_gram D V).1
end GlobalTheory.LatReflection
